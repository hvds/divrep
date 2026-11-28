/* The planner: estimates of what parts of the search would cost, and
 * the choices pcoul makes by them (-ja, -ka). See coulplan.h.
 */

#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <ctype.h>

#include "coulint.h"
#include "coulfact.h"
#include "coulmint.h"
#include "rootmod.h"
#include "coultau.h"
#include "coulcost.h"
#include "coulplan.h"
#include "mock.h"
#include "trace.h"

/* -ja1: the gate decides whether to walk a node or recurse over its
 * next allocation by estimated cost rather than by gain, for nodes with
 * no fixed square (and see gq_recurse() for those with one), looking one
 * level ahead. Walking now costs gr_setup plus its Z/aq iterations
 * (Z = zmax - zmin) at the cost per iteration learnt for its level;
 * recursing costs a price per prime p tried, and a price more for each
 * that only apply_single() can reject (see gr_nfail()), each by the
 * size of the node's aq (see gr_rec[]), plus the walks
 * of the children as if every one walks: Z/(aq.p^{x-1}) iterations, or
 * if that is below 1, one iteration with that chance, the sums over
 * primes in closed form. At the leaf recursion that estimate is right
 * (actual/estimated 0.84-1.07 on D(96,8), D(48,10)); higher up it
 * overestimates recursion, so the estimate is scaled by GR_RSCALE (-ja2
 * learns the scale instead, see ja_rsize()).
 * The cost per iteration is learnt per level from 1 in GR_SAMPLE of the
 * walks made, by the cost counted for each (see gr_clock()).
 */
#define GR_MAXL 64
#define GR_SAMPLE 8
#define GR_SETUP 2e-6
#define GR_APPLY 0.12e-6
#define GR_FAIL 1.1e-6
#define GR_RSCALE 0.25
#define GR_DEFIT 400e-9     /* per iteration, until a level has samples */
double gr_t[GR_MAXL], gr_i[GR_MAXL];
uint gr_n[GR_MAXL];
/* Likewise below one fixed square: the cost per root of a walk, learnt
 * per level; the setup of such a walk; and what apply_single() costs
 * there, where the roots are extended, for a call that fails and one
 * that succeeds (the cost table's sqsetup, and see CR_SQFAIL).
 */
#define GQ_SETUP 1.7e-6
#define GQ_PRIME 2.2e-6
#define GQ_APPLY 0.5e-6
#define GQ_RES 0.022e-6     /* per test mod p by reject_square() */
#define GQ_ROOT 0.6e-6      /* per root taken by reject_square() */
#define GQ_RSCALE 1.0
#define GQ_DEFIT 1e-6       /* per root, until a level has samples */
double gq_t[GR_MAXL], gq_i[GR_MAXL];
uint gq_n[GR_MAXL];
/* Those of the costs above that the cost table also has: when costs are
 * counted (see gr_clock()), the table's, so that a walk learns what was
 * counted for it less exactly the setup that was counted; else the
 * defaults. See gr_init().
 */
static double gr_setup = GR_SETUP;
static double gq_setup = GQ_SETUP;
/* The prices of the recursion loops' work by class and by the limbs of
 * the aq of the node a loop extends (see CR_COUNT): the cost table's when
 * costs are counted (see cm_rec_price()), else GR_APPLY per prime tried,
 * GR_FAIL per call of apply_single() that fails and GQ_APPLY per one
 * that succeeds, and below a fixed square GQ_PRIME per call that fails
 * and GQ_APPLY more per one that succeeds. See gr_init().
 */
static double gr_rec[CR_COUNT][CR_MAXL + 1];
/* whether the deep primes among those are priced by path (see
 * gr_rd_mean())
 */
static bool gr_rd = 0;
/* and the setup per inverse-filter entry of a linear walk, and per root
 * residue of one below a fixed square, 0 without a table
 */
static double gr_setupinv = 0, gq_setupres = 0;
/* -ja2: what walk_1_set() costs per prime iterated, per prime passing the
 * check mod aq / q_i, and per call, the table's when costs are counted;
 * and what the tests of those passing it cost, by a rough constant.
 */
#define JA_W1S 0.1e-6
#define JA_W1T 2e-6
static double ja_w1s = JA_W1S, ja_w1c = 0, ja_w1call = 0;

/* The inverse-filter entries a linear walk of the current node sets up,
 * as walk_v() makes them: one for each prime p allocated at
 * v_i, unless p divides aq / q_i. That is so for p = 2, whose exact
 * power is folded into the modulus, and for a prime allocated at another
 * position to a higher power. (Counted so, this matched walk_v() in
 * every walk of the calibration runs.)
 */
static uint gr_ninv(void) {
    const uint *vl = cur_vlevel;
    uint n = 0;
    for (uint vi = 0; vi < k; ++vi) {
        t_allocation *ap = value[vi].alloc;
        for (uint ai = 1; ai < vl[vi]; ++ai) {
            ulong p = ap[ai].p;
            if (p == 2)
                continue;
            bool higher = 0;
            for (uint vj = 0; vj < k && !higher; ++vj) {
                if (vj == vi)
                    continue;
                t_allocation *bp = value[vj].alloc;
                for (uint aj = 1; aj < vl[vj]; ++aj)
                    if (bp[aj].p == p && bp[aj].x > ap[ai].x) {
                        higher = 1;
                        break;
                    }
            }
            if (!higher)
                ++n;
        }
    }
    return n;
}

/* The setup of a linear walk of the current node, with more entries for
 * a child's; not counting them without a cost for them.
 */
static inline double gr_wsetup(uint more) {
    return gr_setupinv ? gr_setup + gr_setupinv * (gr_ninv() + more)
            : gr_setup;
}

/* The setup of a walk below a fixed square of the node at lv, by its
 * root residues; a child of it expects as many.
 */
static inline double gq_wsetup(t_node *lv) {
    return gq_setup + gq_setupres * res_array(lv->level)->count;
}

static inline double gr_now(void) {
    return work_clock();
}

/* The cost of what the run has done, counted rather than timed, so that
 * learning depends neither on the machine's load nor on luck, and two
 * identical runs make identical choices: walk iterations and inverse
 * filter entries tested, primes tried by walk_1_set(), the recursion
 * and the -W sweep, counted per power the sweep tries, as for a loop,
 * by class and size (see cm_rec_price(); those reaching apply_single()
 * below a fixed square at cprimesq more), each
 * at its cost from the cost table; each test's preparation by where
 * its trial division stopped, and the factoring ladder at its expected
 * cost (see cm_prep_price(), cm_pprep_price(), cm_price_prime() and
 * cm_ladder_cost()).
 */
/* the deep primes by path, where the table prices them so (see
 * cm_rd_have())
 */
static double cc_rd_work(void) {
    double cost = 0;
    for (uint rp = 0; rp < RP_COUNT; ++rp) {
        double kp = 0, knee = 0;
        for (uint l = 1; l <= CR_MAXL; ++l)
            if (cc.rd_by[rp][l]) {
                cost += cc.rd_by[rp][l] * cm_rd_price(rp, l);
                kp += cc.rd_kp[rp][l];
                knee += cc.rd_knee[rp][l];
            }
        cost += kp * cm_rd_mbit(rp) + knee * cm_rd_knee(rp);
    }
    return cost;
}

/* the recursion loops' primes tried and calls of apply_single(), by
 * class and size (see CR_COUNT), and the deep primes instead by path
 * where the table prices them so
 */
static double cc_rec_work(void) {
    bool rd = cm_rd_have();
    double cost = rd ? cc_rd_work() : 0;
    for (uint c = rd ? CR_EARLY : 0; c < CR_COUNT; ++c)
        for (uint l = 1; l <= CR_MAXL; ++l)
            if (cc.rec_by[c][l])
                cost += cc.rec_by[c][l] * cm_rec_price(c, l);
    return cost;
}

double cc_work(void) {
    static double c[CM_COUNT];
    static bool init = 0;
    if (!init) {
        for (uint i = 0; i < CM_COUNT; ++i)
            c[i] = cm_const(i);
        init = 1;
    }
    return cc.lin_walks * c[CM_LINSETUP] + cc.lin_setinv * c[CM_LINSETUPINV]
            + (cc.lin_iter + cc.pell_iter) * c[CM_LOOP0]
            + cc.lin_inv * c[CM_LOOPTEST]
            + cc.sq_walks * c[CM_SQSETUP] + cc.sq_setres * c[CM_SQSETUPRES]
            + cc.sq_iter * c[CM_SQLOOP0]
            + cc.sq_inv * c[CM_SQTEST]
            + cc.w1s_prime * c[CM_W1SITER] + cc.w1s_check * c[CM_W1SCHECK]
            + cc.w1s_calls * c[CM_W1SCALL]
            + cc_rec_work()
            + cc.rec_res * GQ_RES + cc.rec_root * GQ_ROOT
            + cc.test + ct_test_charged + ct_ladder_charged + cc.base;
}

/* Local: under CCBREAK, each term of cc_work() as count, unit price and
 * charge, as 000 lines.
 */
void cc_breakdown(void) {
    if (!getenv("CCBREAK"))
        return;
    struct { const char *name; double count, price; } t[] = {
        { "lin_walks", cc.lin_walks, cm_const(CM_LINSETUP) },
        { "lin_setinv", cc.lin_setinv, cm_const(CM_LINSETUPINV) },
        { "lin+pell_iter", cc.lin_iter + cc.pell_iter, cm_const(CM_LOOP0) },
        { "lin_inv", cc.lin_inv, cm_const(CM_LOOPTEST) },
        { "sq_walks", cc.sq_walks, cm_const(CM_SQSETUP) },
        { "sq_setres", cc.sq_setres, cm_const(CM_SQSETUPRES) },
        { "sq_iter", cc.sq_iter, cm_const(CM_SQLOOP0) },
        { "sq_inv", cc.sq_inv, cm_const(CM_SQTEST) },
        { "w1s_prime", cc.w1s_prime, cm_const(CM_W1SITER) },
        { "w1s_check", cc.w1s_check, cm_const(CM_W1SCHECK) },
        { "w1s_calls", cc.w1s_calls, cm_const(CM_W1SCALL) },
        { "rec_res", cc.rec_res, GQ_RES },
        { "rec_root", cc.rec_root, GQ_ROOT },
    };
    for (uint i = 0; i < sizeof(t) / sizeof(t[0]); ++i)
        report("000 cc %-14s %14.0f x %10.4gus = %10.4fs\n", t[i].name,
                t[i].count, t[i].price * 1e6, t[i].count * t[i].price);
    {
        for (uint c = 0; c < CR_COUNT; ++c) {
            char rn[CR_COUNT][16];
            static const char *rest[] = {
                "rec_early", "rec_rej1", "rec_fail", "rec_applied",
                "rec_sqfail", "rec_sqapplied"
            };
            if (c < CR_EARLY)
                snprintf(rn[c], 16, "rec_deep.x%u", c + 2);
            else
                snprintf(rn[c], 16, "%s", rest[c - CR_EARLY]);
            ulong n = 0;
            double ch = 0;
            for (uint l = 1; l <= CR_MAXL; ++l) {
                if (!cc.rec_by[c][l])
                    continue;
                n += cc.rec_by[c][l];
                ch += cc.rec_by[c][l] * cm_rec_price(c, l);
                report("000 cc %-12s L%u %14lu x %10.4gus = %10.4fs\n",
                        rn[c], l, cc.rec_by[c][l], cm_rec_price(c, l) * 1e6,
                        cc.rec_by[c][l] * cm_rec_price(c, l));
            }
            if (n)
                report("000 cc %-14s %14lu x %10.4gus = %10.4fs\n", rn[c], n,
                        ch / n * 1e6, ch);
        }
    }
    /* the deep primes by path, where those are what is counted rather
     * than the rec_deep.x lines
     */
    if (cm_rd_have()) {
        static const char *pn[RP_COUNT] = {
            "rdeep.exit", "rdeep.p2", "rdeep.gen"
        };
        report("000 cc deep primes priced by path, not by x:\n");
        for (uint rp = 0; rp < RP_COUNT; ++rp)
            for (uint l = 1; l <= CR_MAXL; ++l) {
                ulong n = cc.rd_by[rp][l];
                if (!n)
                    continue;
                double kp = (double)cc.rd_kp[rp][l] / n;
                double knee = (double)cc.rd_knee[rp][l] / n;
                double price = cm_rd_price(rp, l) + kp * cm_rd_mbit(rp)
                        + knee * cm_rd_knee(rp);
                report("000 cc %-12s L%u mean kp %.2f, beyond knee %.2f\n",
                        pn[rp], l, kp, knee);
                report("000 cc %-12s L%u %14lu x %10.4gus = %10.4fs\n",
                        pn[rp], l, n, price * 1e6, n * price);
            }
    }
    report("000 cc %-14s %39.4fs\n", "test", cc.test);
    report("000 cc %-14s %39.4fs\n", "test_charged", ct_test_charged);
    {
        extern double ct_split_charge[3][6];
        extern ulong ct_split_count[3][6];
        static const char *kn[3] = { "pprep", "prep", "ptest" };
        for (uint k = 0; k < 3; ++k)
            for (uint l = 0; l < 6; ++l)
                if (ct_split_count[k][l])
                    report("000 cc %-8s L%u %14lu = %10.4fs\n", kn[k], l,
                            ct_split_count[k][l], ct_split_charge[k][l]);
    }
    report("000 cc %-14s %39.4fs\n", "ladder", ct_ladder_charged);
    report("000 cc %-14s %39.4fs\n", "base", cc.base);
}

/* Settle the costs the gates share with the cost table, once it is
 * known whether costs are counted.
 */
void gr_init(void) {
    for (uint c = 0; c < CR_COUNT; ++c)
        for (uint l = 1; l <= CR_MAXL; ++l)
            gr_rec[c][l] = cc.on ? cm_rec_price(c, l)
                    : (c == CR_FAIL) ? GR_FAIL
                    : (c == CR_APPLY) ? GQ_APPLY
                    : (c == CR_SQFAIL) ? GQ_PRIME
                    : (c == CR_SQAPPLY) ? GQ_APPLY + GQ_PRIME : GR_APPLY;
    if (!cc.on)
        return;
    gr_rd = cm_rd_have();
    gr_setup = cm_const(CM_LINSETUP);
    gq_setup = cm_const(CM_SQSETUP);
    gr_setupinv = cm_const(CM_LINSETUPINV);
    gq_setupres = cm_const(CM_SQSETUPRES);
    ja_w1s = cm_const(CM_W1SITER);
    ja_w1c = cm_const(CM_W1SCHECK);
    ja_w1call = cm_const(CM_W1SCALL);
}

/* The clock for learning costs: the counted cost given a cost table,
 * else thread CPU time, with the mocks' own time replaced by what they
 * model.
 */
double gr_clock(void) {
    if (cc.on)
        return cc_work();
    return gr_now() - g_mock_overhead_s + g_mock_spent_s;
}

/* The iterations of a linear walk at the node lv: the range walked
 * over its modulus (the gain gate's r_walk has zmax alone without
 * LARGE_MIN, but the walk covers zmin..zmax either way).
 */
static inline double gr_iters(t_node *lv) {
    return (mpz_get_d(zmax) - mpz_get_d(zmin)) / mpz_get_d(lv->aq);
}

/* The roots a walk at the node lv is expected to visit, with one square
 * fixed: those of its residue classes mod qq = TYPE_MULT(sq0).aq / q up
 * to the root of v_s / q at zmax, where q is what is allocated at the
 * square (as the gain gate's r_walk, less what lies below zmin).
 */
static double gq_roots(t_node *lv) {
    uint sql = cur_vlevel[sq0];
    double g = sqg[sql - 1];
    double q = mpz_get_d(value[sq0].alloc[sql - 1].q);
    double hi = pow(dtov_d(mpz_get_d(zmax), sq0) / q, 1 / g);
    double lo = pow(dtov_d(mpz_get_d(zmin), sq0) / q, 1 / g);
    return (hi - lo) * q * res_array(lv->level)->count
            / (TYPE_MULT(sq0) * mpz_get_d(lv->aq));
}

/* A sampled walk's cost less its setup, at level L (kind 'q' below a
 * fixed square, else 'r'), from the clock read before and after it.
 * With costs counted it cannot be negative, since what was counted for
 * the walk includes the setup taken off: report the first that is
 * (beyond the rounding of the totals) as a bug, and learn it as
 * nothing. Timed, it can be, from noise.
 */
static double gr_less_setup(char kind, uint L, double t0, double t1,
        double setup) {
    double dt = t1 - t0 - setup;
    if (!cc.on || dt >= 0)
        return dt;
    static bool warned = 0;
    if (!warned && dt < -1e-12 * t1) {
        report("000 -ja: %c walk at level %u learnt cost %g, setup %g\n",
                kind, L, dt, setup);
        warned = 1;
    }
    return 0;
}

/* The walks seen, for sampling them. A walk resumed on recovery is not
 * seen again: it was counted when it began, and what is left of it is
 * not a whole walk to learn from.
 */
static uint gr_ctr = 0;
void walk_v_gr(t_node *cur_node, mpz_t start) {
    uint L = cur_node->level;
    /* below a fixed square, only where the gate can use it */
    bool fsq = (cur_node->have_square == 1 && kern_batch());
    if (!auto_level || (cur_node->have_square && !fsq) || L >= GR_MAXL
            || mpz_sgn(start) != 0 || (++gr_ctr % GR_SAMPLE)) {
        walk_v_inner(cur_node, start);
        return;
    }
    if (fsq) {
        double za = gq_roots(cur_node);
        ulong w0 = cc.sq_walks, s0 = cc.sq_setres;
        double t0 = gr_clock();
        walk_v_inner(cur_node, start);
        /* with costs counted, the setup counted; else an estimate */
        double setup = cc.on ? (cc.sq_walks - w0) * gq_setup
                + (cc.sq_setres - s0) * gq_setupres : gq_setup;
        gq_t[L] += gr_less_setup('q', L, t0, gr_clock(), setup);
        gq_i[L] += za;
        ++gq_n[L];
        return;
    }
    double za = gr_iters(cur_node);
    ulong w0 = cc.lin_walks, s0 = cc.lin_setinv;
    double t0 = gr_clock();
    walk_v_inner(cur_node, start);
    double setup = cc.on ? (cc.lin_walks - w0) * gr_setup
            + (cc.lin_setinv - s0) * gr_setupinv : gr_setup;
    gr_t[L] += gr_less_setup('r', L, t0, gr_clock(), setup);
    gr_i[L] += za;
    ++gr_n[L];
}

/* The cost per iteration of a walk at level L, from the nearest level
 * with enough samples: GR_SAMPLE walks, expected to make GR_MINI
 * iterations between them. Walks expected to make almost none cost
 * little beyond their setup, which is taken off, so learnt from those
 * alone the cost per iteration comes out near 0, and the gate would
 * then walk a node of millions (as 30 4 did, under -ka).
 */
#define GR_MINI 100
static double gr_cit_learnt(uint L) {
    for (uint d = 0; d < GR_MAXL; ++d) {
        uint l = L + d;
        if (l < GR_MAXL && gr_n[l] >= GR_SAMPLE && gr_i[l] >= GR_MINI)
            return gr_t[l] > 0 ? gr_t[l] / gr_i[l] : GR_DEFIT;
        l = L - d;
        if (d <= L && gr_n[l] >= GR_SAMPLE && gr_i[l] >= GR_MINI)
            return gr_t[l] > 0 ? gr_t[l] / gr_i[l] : GR_DEFIT;
    }
    return -1;
}

/* as gr_cit_learnt(), GR_DEFIT while nothing is learnt */
static double gr_cit(uint L) {
    double c = gr_cit_learnt(L);
    return (c < 0) ? GR_DEFIT : c;
}

/* Set while kern_sq_open() decides, so that it uses nothing learnt. */
static bool gq_fixed = 0;

/* likewise the cost per root of a walk at level L below a fixed square,
 * its walks expected to visit GR_MINI roots between them
 */
static double gq_cit(uint L) {
    if (gq_fixed)
        return GQ_DEFIT;
    for (uint d = 0; d < GR_MAXL; ++d) {
        uint l = L + d;
        if (l < GR_MAXL && gq_n[l] >= GR_SAMPLE && gq_i[l] >= GR_MINI)
            return gq_t[l] > 0 ? gq_t[l] / gq_i[l] : GQ_DEFIT;
        l = L - d;
        if (d <= L && gq_n[l] >= GR_SAMPLE && gq_i[l] >= GR_MINI)
            return gq_t[l] > 0 ? gq_t[l] / gq_i[l] : GQ_DEFIT;
    }
    return GQ_DEFIT;
}

/* The number of primes up to x: exact below GR_PIMAX, where the
 * asymptotic estimate is poor (and not even increasing).
 */
#define GR_PIMAX 10000
static uint *gr_pi = NULL;
static double gr_li(double x) {
    if (x < 2)
        return 0;
    if (x < GR_PIMAX) {
        if (!gr_pi) {
            gr_pi = calloc(GR_PIMAX, sizeof(uint));
            char *comp = calloc(GR_PIMAX, 1);
            uint c = 0;
            for (uint i = 2; i < GR_PIMAX; ++i) {
                if (!comp[i]) {
                    ++c;
                    for (uint j = i * i; j < GR_PIMAX; j += i)
                        comp[j] = 1;
                }
                gr_pi[i] = c;
            }
            free(comp);
        }
        return gr_pi[(uint)x];
    }
    double l = log(x);
    return x / l * (1 + 1 / l + 2 / (l * l));
}

/* The sum over primes q in [lo, hi] of q^-s, as the integral of
 * t^-s / ln t, by Simpson's rule in ln t.
 */
static double gr_psum(double lo, double hi, double s) {
    if (lo < 2)
        lo = 2;
    if (hi <= lo)
        return 0;
    double a = log(lo), b = log(hi), h = (b - a) / 16, sum = 0;
    for (uint i = 0; i <= 16; ++i) {
        double y = a + i * h;
        double f = exp(y * (1 - s)) / y;
        sum += f * ((i == 0 || i == 16) ? 1 : (i & 1) ? 4 : 2);
    }
    return sum * h / 3;
}

/* The children of the primes in [lo, hi], each costing m0 at lo and m1
 * at hi, as a power of the prime between them.
 */
static double gr_seg(double lo, double hi, double m0, double m1) {
    if (hi <= lo)
        return 0;
    if (m0 <= 0 || m1 <= 0)
        return (gr_li(hi) - gr_li(lo)) * (m0 + m1) / 2;
    double a = log(lo), b = log(hi), h = (b - a) / 16, sum = 0;
    double e = log(m1 / m0) / (b - a);
    for (uint i = 0; i <= 16; ++i) {
        double y = a + i * h;
        /* m0 (q / lo)^e for each prime q, density 1 / log(q) */
        double f = m0 * exp(e * (y - a) + y) / y;
        sum += f * ((i == 0 || i == 16) ? 1 : (i & 1) ? 4 : 2);
    }
    return sum * h / 3;
}

/* What a prime p reaching the second stage of reject_single() for
 * p^{x-1} costs at a node whose aq has l limbs and leaves room zl, where
 * the table prices those primes by path (see cm_rd_have()): its path
 * and the size of its modulus follow from p, x and zl as in
 * reject_single(), taking zl for its rj_mult, and p of lg = log2(p)
 * having lg + 1/2 bits on average.
 */
static double gr_rd_price(double lg, uint x, uint l, double zl) {
    double kp;
    uint rp;
    if (lg < 31 && x <= 3) {
        rp = (x == 2) ? RP_EXIT : RP_X3;
        kp = (rp + 1) * (lg + 0.5);
    } else {
        /* the most powers of p up to x - 1 whose product is below 2^61 */
        uint e = 1;
        while (e + 1 < x && (e + 1) * lg < 61)
            ++e;
        /* m = p^e <= rj_mult rejects nothing, so returns early */
        rp = (e * lg <= log2(zl)) ? RP_EXIT : RP_GEN;
        kp = ((rp == RP_GEN) ? e : 1) * (lg + 0.5);
    }
    return cm_rd_price(rp, l) + kp * cm_rd_mbit(rp)
            + ((kp > RD_KNEE) ? (kp - RD_KNEE) * cm_rd_knee(rp) : 0);
}

/* What trying the primes in [a, b] for p^{x-1} costs at a node whose aq
 * has l limbs and leaves room zl = zmax / aq: a prime p passes the first
 * stage of reject_single() with chance min(1, zl / p) and goes on to the
 * second, the rest being rejected at the first (see CR_COUNT); with zl
 * beyond a ulong, reject_single() is not used. Those reaching the second
 * stage are priced by x, or by path where the table can, at the mean
 * log p of those (see gr_rd_price()): the price is near enough linear in
 * log p, and integrating it per prime instead would cost the planner
 * far more than it could gain, since this is called so often.
 */
static double gr_ploop_z(double zl, uint l, double a, double b, uint x) {
    if (a < 2)
        a = 2;
    if (b < a)
        return 0;
    double np = gr_li(b) - gr_li(a) + 1;
    if (zl >= 0x1p64)
        return np * gr_rec[CR_EARLY][l];
    /* those reaching the second stage, nd, and their sum of ln p, sl:
     * over primes of density 1 / ln p, the integral of ln p is the length
     * of the range, and of ln p times the chance zl / p is zl.ln(b / c)
     */
    double nd = 0, sl = 0;
    if (zl > a) {
        double c = (zl < b) ? zl : b;
        double n1 = gr_li(c) - gr_li(a) + 1;
        nd += n1;
        sl += n1 * ((c > a && gr_li(c) - gr_li(a) >= 1)
                ? (c - a) / (gr_li(c) - gr_li(a)) : log(a));
    }
    if (zl < b) {
        double c = (zl > a) ? zl : a;
        double n2 = zl * gr_psum(c, b, 1);
        nd += n2;
        sl += n2 * ((b > c) ? log(b / c) / log(log(b) / log(c)) : log(c));
    }
    if (nd > np) {
        sl *= np / nd;
        nd = np;
    }
    double pd = (gr_rd && nd > 0) ? gr_rd_price(sl / nd / M_LN2, x, l, zl)
            : gr_rec[cr_xclass(x)][l];
    return nd * pd + (np - nd) * gr_rec[CR_REJ1][l];
}

/* likewise below the node at lv */
static double gr_ploop(t_node *lv, double a, double b, uint x) {
    return gr_ploop_z(mpz_get_d(zmax) / mpz_get_d(lv->aq), cr_limbs(lv->aq),
            a, b, x);
}

/* Of the primes in [lo, hi] for p^{x-1} below lv, those expected to
 * reach apply_single() and be rejected there, rather than in single
 * limbs by reject_single(). That needs r = (zmax - rq) / aq in a limb,
 * and then decides by the least CRT multiple mod q^e, the largest power
 * up to q^{x-1} below 2^61: exactly if that is q^{x-1}, else rejecting
 * unless the multiple is at most r mod q^e, which has chance about
 * (r + 1) / q^e, at most (r + 1).q / 2^61. It does nothing for primes
 * that lead to a child, so lo should be beyond those.
 */
static double gr_nfail_r(double r, double lo, double hi, uint x) {
    if (hi <= lo)
        return 0;
    double n = gr_li(hi) - gr_li(lo);
    if (r < 0 || r >= 0x1p64)
        return n;
    /* exact for q^{x-1} below 2^61 */
    if (x <= 3)
        return 0;
    double qf = pow(0x1p61, 1.0 / (x - 1));
    if (hi <= qf)
        return 0;
    if (lo < qf)
        lo = qf;
    /* above qc none is rejected in single limbs */
    double r1 = r + 1, qc = 0x1p61 / r1, f = 0;
    if (hi > qc) {
        double l = (lo > qc) ? lo : qc;
        f += gr_li(hi) - gr_li(l);
        hi = l;
    }
    if (hi > lo)
        f += r1 / 0x1p61 * gr_psum(lo, hi, -1);
    return f;
}

/* gr_nfail_r() below the node at lv, by zmax now */
static double gr_nfail(t_node *lv, double lo, double hi, uint x) {
    double r = (mpz_get_d(zmax) - mpz_get_d(lv->rq)) / mpz_get_d(lv->aq);
    return gr_nfail_r(r, lo, hi, x);
}

/* Of the primes q in [lo, hi] for q^{x-1} below a node with bound r as
 * in gr_nfail(), those that reject_single() lets through to
 * apply_single(): each whose least CRT multiple is at most r, with
 * chance min(1, (r + 1) / q^{x-1}), and those it cannot decide.
 */
static double gr_nreach(double r, double lo, double hi, uint x) {
    if (hi <= lo)
        return 0;
    double n = gr_li(hi) - gr_li(lo);
    if (r < 0 || r >= 0x1p64)
        return n;
    double s = x - 1, q0 = pow(r + 1, 1 / s);
    double fit = (q0 > lo) ? gr_li((q0 < hi) ? q0 : hi) - gr_li(lo) : 0;
    double m = (q0 > lo) ? q0 : lo;
    if (hi > m)
        fit += (r + 1) * gr_psum(m, hi, s) + gr_nfail_r(r, m, hi, x);
    return (fit < n) ? fit : n;
}

/* What a loop over p^{x-1} for p in [p, cap] below prev_node costs for
 * itself: the primes tried (see gr_ploop()), and a price more for each
 * that only apply_single() rejects, which are among those beyond the
 * last to lead to a child.
 */
static double gr_own(t_node *prev_node, ulong p, ulong cap, uint x) {
    double a = (p < 2) ? 2 : p, b = cap;
    double q1 = pow(gr_iters(prev_node), 1.0 / (x - 1));
    return gr_ploop(prev_node, a, b, x)
            + gr_rec[CR_FAIL][cr_limbs(prev_node->aq)]
                    * gr_nfail(prev_node, (q1 > a) ? q1 : a, b, x);
}

/* The children of a loop over p^{x-1} for p in [a, b] below the node
 * at lv, each walking: how many are expected, and the cost of their
 * walks, apart for those expected to make at least one iteration (near)
 * and the rest (far), each of which walks one iteration with the chance
 * that it exists at all.
 */
typedef struct {
    double n, near, far;
} t_grkids;
static t_grkids gr_kids(t_node *lv, double a, double b, uint x) {
    double za = gr_iters(lv);
    double ci = gr_cit(lv->level + 1);
    double s = x - 1;
    if (a < 2)
        a = 2;
    /* below q1 a child walks at least one iteration */
    double q1 = pow(za, 1 / s);
    double mA = (q1 < b) ? q1 : b, mB = (q1 > a) ? q1 : a;
    double nA = (mA > a) ? gr_li(mA) - gr_li(a) : 0;
    double nB = za * gr_psum(mB, b, s);
    /* a child sets up an entry more than this node */
    double cs = gr_wsetup(1);
    t_grkids r = {
        .n = nA + nB,
        .near = nA * cs + ci * za * gr_psum(a, mA, s),
        .far = (cs + ci) * nB,
    };
    return r;
}

/* The estimated cost of recursing from the node at prev_node over
 * p^{x-1} for p in [p, cap], every child walking.
 */
static double gr_recurse(t_node *prev_node, ulong p, ulong cap, uint x) {
    t_grkids c = gr_kids(prev_node, p, cap, x);
    return gr_own(prev_node, p, cap, x) + c.near + c.far;
}

/* -Whp<c>[:<s>] and -Whq<c> (experimental): the gate's estimates as they
 * would have to be to compare sweeping with recursing (see ja_wsweep()).
 * With the -ja1 estimates, a sweep of the top of a loop is priced exactly
 * as that part of the loop, its children walking, while recursion is
 * scaled by GR_RSCALE, so a sweep could never be chosen. But the scale
 * corrects for children that recurse more cheaply than they walk, so it
 * applies only to the near children: the far ones walk at once. What a
 * child of the loop costs beyond its walk, and a swept entry does not,
 * is the cost of making it a node and choosing what it does: ja_node per
 * child. Under -Whq that is how recursion is priced; -Whp also offers
 * the gate the sweep.
 */
uint ja_wh = 0;         /* 1 for -Whq, 2 for -Whp */
double ja_node = 0;
double ja_wset = 0;     /* the cost of a sweep itself */
ulong ja_nsweep = 0;    /* the sweeps chosen */

static double gr_reprice(
    t_node *prev_node, double a, double b, uint x, double rr
) {
    if (b < a)
        return 0;
    t_grkids c = gr_kids(prev_node, a, b, x);
    return gr_own(prev_node, (ulong)a, (ulong)b, x)
            + c.near * rr + c.far + c.n * ja_node;
}

/* the estimated cost of walking the node at lv now */
static inline double gr_wcost(t_node *lv) {
    return gr_wsetup(0) + gr_cit(lv->level) * gr_iters(lv);
}

/* -ja1: walk the node at prev_node now, rather than recurse over
 * p^{x-1} for p in [p, cap]? Walking is estimated to cost w0; rw and
 * rr correct the estimates of walking and recursing.
 */
static bool gr_walk(
    t_node *prev_node, ulong p, ulong cap, uint x, double w0, double rw,
    double rr
) {
    if (cap < p)
        return 0;
    double W = w0 * rw;
    /* quick answer when the walk costs less than trying the primes */
    if (W < gr_own(prev_node, p, cap, x))
        return 1;
    return W < gr_recurse(prev_node, p, cap, x) * rr;
}

/* The fraction of primes q, not dividing q_j.d, for which d/q_j is a
 * g-th power residue mod q, as reject_square() tests: the mean of
 * 1/gcd(g, q - 1), with q spread evenly over the units mod g. That is
 * 1/2 for g = 2, 3/8 for g = 4, 1/3 for g = 6.
 */
static double gq_resfrac(uint g) {
    static uint last_g = 0;
    static double last_f;
    if (g < 2)
        return 1;
    if (g != last_g) {
        double sum = 0;
        uint units = 0;
        for (uint a = 1; a < g; ++a) {
            if (tiny_gcd(a, g) != 1)
                continue;
            ++units;
            sum += 1.0 / tiny_gcd(g, a - 1);
        }
        last_g = g;
        last_f = sum / units;
    }
    return last_f;
}

/* As reject_square() mod q: given d and q_j mod q, nonzero, the number
 * of g-th roots of d/q_j mod q, 0 if it is not a g-th power residue.
 */
static ulong gq_resroots(ulong dm, ulong qm, uint g, ulong q) {
    ulong h = simple_gcd(g, q - 1);
    if (h < 2)
        return 1;
    ulong a = mulmod_u64(dm, powmod_u64(qm, h - 1, q), q);
    return (powmod_u64(a, (q - 1) / h, q) == 1) ? h : 0;
}

/* A loop below one fixed value v_j = q_j.z^g, at a position v_i or at
 * the square itself (see gq_costable()), over p^{x-1}
 * for p in [p, cap] below the node at prev_node: its own cost, and the
 * children it walks.
 * Primes giving a least v_0 within zmax (all up
 * to the root of zl = zmax / aq, and above it each with chance
 * zl / q^{x-1}) go on to the test mod q of reject_square(), and only the
 * fraction f that pass it (see gq_resfrac()) reach apply_single(), have
 * their roots extended, and are walked. Where zl does not fit in a limb
 * reject_single() is not made (see reject_prep()), so every prime goes
 * on to those tests, and those not within zmax fail in apply_single().
 * At the square no reject_square() is made: every prime goes on to
 * apply_single().
 * For q^2 against a square, once q^2 passes the greatest root endr
 * reject_square() also lets through only those with a root in range,
 * each with chance 2.endr / q^2, at the cost of a root mod q for those
 * passing the test mod q.
 */
typedef struct {
    double own;     /* the loop's own cost */
    double nw;      /* the children it walks */
} t_gqloop;
static t_gqloop gq_loop(
    t_node *prev_node, uint vi, ulong p, ulong cap, uint x
) {
    double zl = mpz_get_d(zmax) / mpz_get_d(prev_node->aq);
    double s = x - 1, a = (p < 2) ? 2 : p, b = cap;
    double np = gr_li(b) - gr_li(a) + 1;
    uint kl = cr_limbs(prev_node->aq);
    double fl = gr_rec[CR_SQFAIL][kl], ap = gr_rec[CR_SQAPPLY][kl];
    uint sql = cur_vlevel[sq0];
    uint g = sqg[sql - 1];
    /* those reaching the test mod q */
    double ql = pow(zl, 1 / s);
    double mA = (ql < b) ? ql : b, mB = (ql > a) ? ql : a;
    double nv = ((mA > a) ? gr_li(mA) - gr_li(a) : 0)
            + zl * gr_psum(mB, b, s);
#ifdef CHECK_OVERFLOW
    double nr = (zl >= 0x1p64) ? np : nv;
#else
    double nr = np;
#endif
    if (nr < nv)
        nr = nv;
    if (vi == sq0) {
        t_gqloop r = {
            .own = gr_ploop(prev_node, a, b, x) + (nr - nv) * fl + nv * ap,
            .nw = nv,
        };
        return r;
    }
    double ct = (g > 1) ? nr * GQ_RES : 0;
    if (x == 3 && g == 2) {
        double endr = sqrt(dtov_d(mpz_get_d(zmax), sq0)
                / mpz_get_d(value[sq0].alloc[sql - 1].q));
        /* the scale that binds first, and where */
        double c = (zl < 2 * endr) ? zl : 2 * endr, qc = sqrt(c);
        double mC = (qc < b) ? qc : b, mD = (qc > a) ? qc : a;
        double ns = (((mC > a) ? gr_li(mC) - gr_li(a) : 0)
                + c * gr_psum(mD, b, s)) / 2;
        /* of those passing the test mod q, beyond se */
        double se = sqrt(endr), mR = (se > a) ? se : a;
        double mE = (ql > mR) ? ql : mR;
        double nroot = (b > mR) ? (((ql > mR) ? gr_li((ql < b) ? ql : b)
                - gr_li(mR) : 0) + zl * gr_psum(mE, b, s)) / 2 : 0;
        /* and those not within zmax: half pass mod q, and take a root */
        nroot += (nr - nv) / 2;
        t_gqloop r = {
            .own = gr_ploop(prev_node, a, b, x) + ct + nroot * GQ_ROOT
                    + ns * ap,
            .nw = ns,
        };
        return r;
    }
    double f = gq_resfrac(g), nw = nv * f;
    t_gqloop r = {
        .own = gr_ploop(prev_node, a, b, x) + ct + (nr - nv) * f * fl
                + nw * ap,
        .nw = nw,
    };
    return r;
}

/* As gr_recurse() below one fixed square: the loop as gq_loop() gives
 * it, and the walks of its children. A prime q has d roots of the fixed
 * power with chance 1/d, so a child expects the node's roots over
 * q^{x-1}, and the walks sum as in gr_recurse().
 * At the square itself a child walks what is left of it: up to the
 * g'-th root of zmax / (q_j.q^{x-1}), g' the power left there, so the
 * node's roots times Z^{1/g' - 1/g} . q^{-(x-1)/g'} with Z = zmax / q_j
 * (see gq_roots()). Taking q^2 where the square is still walked as
 * squares then saves nothing, summed over q, while a higher power or
 * one that raises g' can save much.
 */
static double gq_recurse(
    t_node *prev_node, uint vi, ulong p, ulong cap, uint x
) {
    t_gqloop l = gq_loop(prev_node, vi, p, cap, x);
    double s = x - 1, a = (p < 2) ? 2 : p, b = cap;
    double walks = gq_roots(prev_node);
    if (vi == sq0) {
        uint sql = cur_vlevel[sq0];
        t_allocation *ap = &value[sq0].alloc[sql - 1];
        double g = sqg[sql - 1], g2 = divisors[ap->t / x].gcddm;
        double Z = dtov_d(mpz_get_d(zmax), sq0) / mpz_get_d(ap->q);
        walks *= pow(Z, 1 / g2 - 1 / g) * gr_psum(a, b, s / g2);
    } else
        walks *= gr_psum(a, b, s);
    return l.own + l.nw * gq_wsetup(prev_node)
            + gq_cit(prev_node->level + 1) * walks;
}

/* the estimated cost of walking the node at lv now, likewise */
static inline double gq_wcost(t_node *lv) {
    return gq_wsetup(lv) + gq_cit(lv->level) * gq_roots(lv);
}

/* as gr_walk() below one fixed square */
static bool gq_walk(
    t_node *prev_node, uint vi, ulong p, ulong cap, uint x, double w0,
    double rw, double rr
) {
    if (cap < p)
        return 0;
    double W = w0 * rw;
    if (W < gr_ploop(prev_node, p, cap, x))
        return 1;
    return W < gq_recurse(prev_node, vi, p, cap, x) * rr;
}

/* Under -k, with one square fixed, true if the square should be left
 * open to allocation below np, the node now complete: if the gate would
 * recurse at it over its next power rather than walk np, priced from
 * the cost table and fixed costs alone, nothing learnt, so that a
 * recovered run decides the same. Where it is closed the walks cover
 * it, as for a square whose tau is prime (see dis_pos()), and where
 * open the strategy may allocate there; either way all is covered.
 * Taking q^2 at a square still walked as squares saves nothing summed
 * over q (see gq_recurse()), so f(18,3) walks its squares of tau 9, but
 * at D(66,4)'s bound a square of tau 33 pays to take q^10.
 */
bool kern_sq_open(t_node *np) {
    t_allocation *ap = &value[sq0].alloc[cur_vlevel[sq0] - 1];
    uint t = ap->t;
    if (!(t & 1) || divisors[t].alldiv <= 2 || np->level + 1 >= maxlevel)
        return 0;
    /* the first power a loop there takes, see find_unforced_x() */
    uint x = divisors[t].div[0];
    ulong limp = limit_p(&acts[np->level + 1], sq0, x, t / x);
    if (limp == 1)
        return 0;
    ulong cap = limp ? limp : ~0UL;
    gq_fixed = 1;
    bool walk = gq_walk(np, sq0, 2, cap, x, gq_wcost(np), 1, GQ_RSCALE);
    gq_fixed = 0;
    return !walk;
}

/* The estimated cost of the whole search of a batch that -k applies to,
 * for choices that must be made before it starts (see kern_state()). It
 * follows the search in the abstract: at each node the position the
 * default strategy would take; walk or recurse as the -ja1 gate would,
 * by the loop with every child walking; and the primes of each loop
 * summed, those below KE_SMALL one by one, each dividing or not, the
 * rest in bins. Costs are as for gq_recurse(), with a fixed cost per
 * root, and all is taken from zmax as given, so that a recovered run
 * chooses the same.
 * The positions are those -k applies to, the square, and while there is
 * room those of the rest with the highest tau, which the strategy may
 * take and -W sweeps (see ke_more()): allocations at the square, while
 * its tau is composite (see dis_pos()), make its walk shorter, or of a
 * higher power once its tau is prime. At a partner of the square (see
 * t_sqdpair) each loop is bounded as limit_p() bounds it (see
 * sqd_limit()). The same search, with the choices of best_sqdiff(),
 * estimates the batch under STRATEGY_SQDIFF (see ke_sqdiff()).
 */
#define KE_MAXPOS 8
#define KE_MAXSLOT 8
#define KE_SMALL 400
#define KE_BIN 1.5
#define KE_PELL 3e-6        /* the pass, per prime at each position */
#define KE_SWEEP 3e-6       /* a sweep, per prime reaching apply_single() */
#define KE_SQWALK 0.9e-6    /* walk_sqdiff(), per call */
#define KE_SQSPLIT 0.1e-6   /* walk_sqdiff(), per split of M tried */
#define KE_SQPELL 1e-4      /* the Pell walk at a partner with odd tau, a
                             * guess: not measured */
#define KE_PLAN_MIN 0.01    /* -ka leaves alone a batch cheaper to walk */
typedef struct {
    uint vi;        /* the position */
    bool sq;        /* the square */
    bool kern;      /* a position -k applies to */
    bool sqd;       /* a partner of the square (see t_sqdpair) */
    double Z;       /* v_i at zmax over what is allocated, and where -k
                     * applies over its bound */
    long d;         /* offset of the square less that of this position */
    uint ns;        /* powers still to allocate, as exponents in order */
    uint ns0;       /* ns at the root */
    double pmin;    /* the least prime the search can allocate there */
    uint e[KE_MAXSLOT];
    uint laste;     /* the last allocated, 0 if none */
    double lastp;
} t_kepos;
typedef struct {
    double roots, zl;
    uint np;
    t_kepos pos[KE_MAXPOS];
    uint nused;
    uint used[KE_MAXPOS * KE_MAXSLOT];
} t_kenode;
static double ke_root, ke_endr;
static double ke_setup;     /* of a walk in the batch, see ke_root_node() */
static bool ke_high;
/* The cost per root to estimate with is a fixed guess by the kind of root,
 * unless ke_priced is set: then it is taken from the cost table for the
 * tau left at each position (see ke_price()), which kern_plan() arranges
 * if it can. Its choices are logged, so they need not come out the same
 * in a recovered run.
 */
static bool ke_priced = 0;
#define KE_NPRICE 64
/* the prices found for the batch, each with the tau at every position */
static struct {
    uint t[MAXK_KERN];
    double price;
} ke_prices[KE_NPRICE];
static uint ke_nprice;
/* the tau left at each position by the batch */
static uint ke_t0[MAXK_KERN];
/* What is estimated for: the bound of -k, the cap on primes to each power
 * (0 for none), and whether a sweep runs above the caps.
 */
static ulong ke_b, *ke_cap;
static bool ke_sweep;
/* Set while estimating under STRATEGY_SQDIFF (see ke_sqdiff()), with the
 * splits walk_sqdiff() would try at each partner as the batch leaves it
 * (see sqd_splits_d()).
 */
static bool ke_sqd = 0;
static double ke_sqsplits[MAXK_KERN];
static bool ke_swept;   /* set by ke_batch() if the sweep had anything to do */
/* What an estimate is made of, collected by ke_batch() if ke_parts is
 * set (see kern_show()): the costs of the pass and of the sweep, and
 * over the sweep and the search that follows, the nodes reached and the
 * roots walked. ke_wt is how many of the node in hand are expected.
 */
typedef struct {
    double pass, sweep, nodes, roots;
} t_keparts;
static t_keparts *ke_parts = NULL;
static double ke_wt;

/* true if n is prime, for n < GR_PIMAX */
static inline bool gr_isprime(ulong n) {
    gr_li(3);
    return n >= 2 && n < GR_PIMAX && gr_pi[n] != gr_pi[n - 1];
}

/* The start for costing a loop over the primes after p below the node
 * at lp: one less than the first prime the loop will try. Primes known
 * at lp are skipped by the loop at no cost (see known_prime()), so they
 * are skipped here too, and two loops that try the same primes then
 * cost the same however their p was found.
 */
static ulong cost_start(t_node *lp, ulong p) {
    while (1) {
        ulong q = p + 1;
        while (q < GR_PIMAX && !gr_isprime(q))
            ++q;
        if (q >= GR_PIMAX)
            q = next_prime(p);
        if (!known_prime(lp, q))
            return q - 1;
        p = q;
    }
}

/* The start for sampling run primes from about q0 in a loop over the
 * primes after p up to cap below the node at lp: one less than q0, or
 * if fewer than run primes not known at lp lie in [q0, cap], far enough
 * below cap that they do (or p, if none is). The last point of a sample
 * is at cap itself, which is rarely prime: taken from q0, its sample
 * would be empty, and the point priced as if its children cost nothing.
 */
static ulong sample_start(
    t_node *lp, ulong p, double q0, ulong cap, uint run
) {
    ulong q = (ulong)q0;
    ulong start = (q > p) ? q - 1 : p, back = 64;
    while (start > p) {
        uint m = 0;
        for (q = next_prime(start); q <= cap && m < run; q = next_prime(q))
            if (!known_prime(lp, q))
                ++m;
        if (m == run)
            break;
        start = (start - p > back) ? start - back : p;
        back *= 2;
    }
    return start;
}

static double ke_slimit(t_kepos *kp);

/* The range (lo, hi] and exponent of the next allocation at a position.
 * At the square, and where -k applies, the powers left are those listed,
 * each power repeated taken in ascending order of the primes; elsewhere
 * an odd power may yet take the place of some of them, so the limit is
 * as for the search (see ke_slimit()).
 * Under -k the square is not swept, so has no caps (see w_sweeps()).
 */
static uint ke_limit(t_kepos *kp, double *lo, double *hi) {
    uint e = kp->e[0];
    double L;
    if (kp->sq || kp->kern) {
        uint same = 1;
        double other = 1;
        for (uint i = 1; i < kp->ns; ++i)
            if (kp->e[i] == e)
                ++same;
            else
                other *= pow(kp->pmin, kp->e[i]);
        L = pow(kp->Z / other, 1.0 / (e * same));
        ulong cap = kp->sq ? 0 : ke_cap[xi(e + 1)];
        if (cap && L > cap)
            L = cap;
    } else
        L = ke_slimit(kp);
    *hi = L;
    *lo = (kp->laste == e) ? kp->lastp : kp->pmin - 1;
    return e;
}

/* tau left at a position: at one not the square, with the odd power */
static inline uint ke_tau(t_kepos *kp) {
    uint t = kp->sq ? 1 : 2;
    for (uint i = 0; i < kp->ns; ++i)
        t *= kp->e[i] + 1;
    return t;
}

/* the power walked at the square at a node, by the tau left there */
static inline uint ke_sqg(t_kepos *kp) {
    return divisors[ke_tau(kp)].gcddm;
}

/* The least that can supply tau u at v_i below the current batch, as
 * mintau_at() finds it there for limit_p() and prep_midp(); cached for
 * the batch, reset by ke_root_node().
 */
#define KE_NMINT 64
static struct {
    uint vi, u;
    double v;
} ke_mints[KE_NMINT];
static uint ke_nmint;
static double ke_mint(uint vi, uint u) {
    static bool init = 0;
    static mpz_t m;
    if (u <= 1)
        return 1;
    for (uint i = 0; i < ke_nmint; ++i)
        if (ke_mints[i].vi == vi && ke_mints[i].u == u)
            return ke_mints[i].v;
    if (!init) {
        mpz_init(m);
        init = 1;
    }
    mintau_at(&nodes[cur_batch_level], m, u, vi);
    double v = mpz_get_d(m);
    if (ke_nmint < KE_NMINT) {
        ke_mints[ke_nmint].vi = vi;
        ke_mints[ke_nmint].u = u;
        ke_mints[ke_nmint++].v = v;
    }
    return v;
}

/* The limit of the next loop at a position as loop_limit() takes it: the
 * root of what is left there once the least that can supply the rest of
 * its tau is taken out (see limit_p()), within the caps and, at a partner
 * of the square, the bound of its factors (see sqd_limit()). What has
 * been allocated there below the batch is not allowed for.
 */
static double ke_slimit(t_kepos *kp) {
    uint e = kp->e[0];
    double L = pow(kp->Z / ke_mint(kp->vi, ke_tau(kp) / (e + 1)), 1.0 / e);
    ulong cap = kp->sq ? 0 : ke_cap[xi(e + 1)];
    if (cap && L > cap)
        L = cap;
    if (kp->sqd) {
        double S = sqd_limit_d(kp->vi, e + 1, zmax_given);
        if (L > S)
            L = S;
    }
    return L;
}

/* The cost of walk_sqdiff() at a partner left with tau 2: each prime
 * allocated there since the batch doubles the splits of M it tries.
 */
static inline double ke_sqleaf(t_kepos *kp) {
    return KE_SQWALK + KE_SQSPLIT * ldexp(ke_sqsplits[kp->vi], kp->ns0);
}

static double ke_cost(t_kenode *node, double budget);

/* The cost per root of a walk at a node. From the cost table, it is that
 * of a walk of the batch as it stands but with the tau the node has left
 * at each of its positions: what the node has allocated besides is not
 * allowed for.
 */
static double ke_price(t_kenode *node) {
    if (!ke_priced)
        return ke_root;
    /* needs k <= MAXK_KERN */
    uint t[k];
    memcpy(t, ke_t0, k * sizeof(uint));
    for (uint j = 0; j < node->np; ++j)
        t[node->pos[j].vi] = ke_tau(&node->pos[j]);
    for (uint i = 0; i < ke_nprice; ++i)
        if (memcmp(ke_prices[i].t, t, k * sizeof(uint)) == 0)
            return ke_prices[i].price;
    double price = walk_v_price(t);
    if (price <= 0)
        price = ke_root;
    if (ke_nprice < KE_NPRICE) {
        memcpy(ke_prices[ke_nprice].t, t, k * sizeof(uint));
        ke_prices[ke_nprice++].price = price;
    }
    return price;
}

/* The square at a node, NULL if it is not one of the positions: if
 * nothing can be allocated there.
 */
static inline t_kepos *ke_sqpos(t_kenode *node) {
    for (uint j = 0; j < node->np; ++j)
        if (node->pos[j].sq)
            return &node->pos[j];
    return NULL;
}

/* the greatest root of the walk at a node if of squares, else 0 */
static inline double ke_endr_at(t_kenode *node) {
    t_kepos *sp = ke_sqpos(node);
    if (!sp)
        return ke_endr;
    return (ke_sqg(sp) == 2) ? sqrt(sp->Z) : 0;
}

/* the cost of walking a node */
static inline double ke_walk(t_kenode *node) {
    return ke_setup + ke_price(node) * node->roots;
}

/* the limbs of the aq of a node of the abstract search, from its bound
 * zl = zmax / aq (see cr_limbs())
 */
static inline uint ke_limbs(double zl) {
    double b = log2(zmax_given / zl);
    uint l = (b > 64) ? (uint)ceil(b / 64) : 1;
    return (l > CR_MAXL) ? CR_MAXL : l;
}

/* The cost of the loop over the next allocation at position j, each child
 * walked, or with deep set costed in full; HUGE_VAL once past budget.
 */
static double ke_loop(t_kenode *node, uint j, bool deep, double budget) {
    t_kepos *kp = &node->pos[j];
    double lo, hi, cost = 0;
    uint e = ke_limit(kp, &lo, &hi);
    if (hi <= lo)
        return 0;
    uint kl = ke_limbs(node->zl);
    /* each prime at the mean price over the loop (see gr_ploop_z()) */
    double pp = gr_ploop_z(node->zl, kl, lo, hi, e + 1)
            / (gr_li(hi) - gr_li(lo) + 1);
    double fl = gr_rec[CR_SQFAIL][kl], ap = gr_rec[CR_SQAPPLY][kl];
    ulong qm = 0;
    mpz_t *q = kern_q(sq0);
    double endr = ke_endr_at(node);
    bool sq = (e == 2 && endr > 0 && !kp->sq);
    t_kepos *sp = ke_sqpos(node);
    uint g = sp ? ke_sqg(sp) : divisors[kern_tau(sq0)].gcddm;
    /* The test mod p of reject_square(), and the fraction passing it; not
     * made at the square itself. The residues are those of the square as
     * the batch left it, not as the node has it.
     */
    double ct = (g > 1 && !kp->sq) ? GQ_RES : 0;
    double fg = kp->sq ? 1 : gq_resfrac(g);
    double a = lo;
    while (a < hi) {
        /* m: the roots mod p of each passing, as a multiple of those
         * mod 1
         */
        double p, c, f, b, m;
        if (a < KE_SMALL) {
            /* the next prime above a, on its own */
            ulong pi = (ulong)a + 1;
            while (!gr_isprime(pi))
                ++pi;
            b = pi;
            a = b;
            if (b > hi)
                break;
            bool skip = 0;
            for (uint i = 0; i < node->nused; ++i)
                if (node->used[i] == pi)
                    skip = 1;
            if (skip || mpz_fdiv_ui(nodes[cur_batch_level].aq, pi) == 0)
                continue;
            p = pi;
            c = 1;
            if (kp->sq) {
                m = 1;
                f = 1;
            } else {
                qm = mpz_fdiv_ui(*q, pi);
                /* as reject_square() */
                if (TYPE_MULT(kp->vi) != 1)
                    qm = mulmod_u64(qm, TYPE_MULT(kp->vi) % pi, pi);
                ulong dm = (kp->d < 0) ? pi - (ulong)(-kp->d) % pi
                        : (ulong)kp->d % pi;
                m = gq_resroots(dm, qm, g, pi);
                f = (m > 0) ? 1 : 0;
            }
        } else {
            b = a * KE_BIN;
            if (b > hi)
                b = hi;
            c = gr_li(b) - gr_li(a);
            p = sqrt(a * b);
            f = fg;
            m = 1 / fg;
            a = b;
            if (c <= 0)
                continue;
        }
        double pe = pow(p, e);
        /* those giving a least v_0 within the bound */
        double s = (node->zl < pe) ? node->zl / pe : 1;
        /* Those that reject_single() lets through: it is not made if the
         * bound does not fit in a limb (see reject_prep()), and
         * the rest then reach apply_single(), which fails where no v_0
         * fits (as gr_nreach()).
         */
#ifdef CHECK_OVERFLOW
        double sr = (node->zl >= 0x1p64) ? 1 : s;
#else
        double sr = 1;
#endif
        /* those that divide with a root in range, see reject_square() */
        double r = 1;
        if (sq) {
            cost += c * (pp + sr * ct);
            if (f == 0)
                continue;
            if (pe > endr) {
                cost += c * sr * f * GQ_ROOT;
                if (2 * endr < pe)
                    r = 2 * endr / pe;
            }
            cost += c * (sr - s) * f * r * fl;
        } else {
            cost += c * (pp + sr * ct + (sr - s) * f * fl);
            if (f == 0)
                continue;
        }
        t_kenode ch = *node;
        ch.zl = node->zl / pe;
        t_kepos *cp = &ch.pos[j];
        /* at the square, the walk is of what is left of it */
        double was = cp->sq ? pow(cp->Z, 1.0 / ke_sqg(cp)) : 0;
        cp->Z /= pe;
        --cp->ns;
        memmove(cp->e, cp->e + 1, cp->ns * sizeof(cp->e[0]));
        /* At the square every child's walk is a share of the node's, so
         * those children that fit, chance s, carry all of it: the walks
         * sum to the node's roots times sum q^{-(x-1)/g'} (as in
         * gq_recurse()), the setups only for those that fit.
         */
        ch.roots = cp->sq
                ? node->roots * pow(cp->Z, 1.0 / ke_sqg(cp)) / was / s
                : node->roots * m / pe / r;
        cp->laste = e;
        cp->lastp = p;
        if (c == 1 && p < KE_SMALL)
            ch.used[ch.nused++] = (uint)p;
        double cc;
        if (ke_sqd && cp->sqd && cp->ns == 0)
            cc = ke_sqleaf(cp);     /* walk_sqdiff() takes it */
        else if (deep) {
            double wt = ke_wt;
            ke_wt *= c * s * f * r;
            cc = ke_cost(&ch, (budget - cost) / (c * s * f * r));
            ke_wt = wt;
        } else
            cc = ke_walk(&ch);
        cost += c * s * f * r * (ap + cc);
        if (cost > budget)
            return HUGE_VAL;
    }
    return cost;
}

/* a node is walked, at cost w: note its roots, and return w */
static inline double ke_walked(t_kenode *node, double w) {
    if (ke_parts)
        ke_parts->roots += ke_wt * node->roots;
    return w;
}

/* The position the default strategy would take at a node, KE_MAXPOS if
 * none: not the square once its tau is prime (see dis_pos()), nor if
 * nosq, where it is closed (see kern_sq_open()).
 */
static uint ke_best(t_kenode *node, bool nosq) {
    uint best = KE_MAXPOS;
    for (uint j = 0; j < node->np; ++j) {
        t_kepos *kp = &node->pos[j];
        if (kp->ns < (kp->sq ? 2 : 1) || (kp->sq && nosq))
            continue;
        if (best == KE_MAXPOS) {
            best = j;
            continue;
        }
        t_kepos *bp = &node->pos[best];
        /* As the default strategy: by the highest prime of tau if so,
         * then the highest tau, then the most allocated.
         */
        if (ke_high && kp->e[0] != bp->e[0]) {
            if (kp->e[0] > bp->e[0])
                best = j;
            continue;
        }
        uint tj = ke_tau(kp), tb = ke_tau(bp);
        if (tj > tb || (tj == tb && kp->Z < bp->Z))
            best = j;
    }
    return best;
}

/* The position to allocate at next: as the default strategy would (see
 * ke_best()), or under STRATEGY_SQDIFF as best_sqdiff() would, at the
 * partner with the lowest limit unless the default would take another
 * position with a lower limit still.
 */
static uint ke_choose(t_kenode *node, bool nosq) {
    uint best = ke_best(node, nosq);
    if (!ke_sqd)
        return best;
    uint pj = KE_MAXPOS;
    double pl = 0;
    for (uint j = 0; j < node->np; ++j) {
        t_kepos *kp = &node->pos[j];
        if (!kp->sqd || kp->ns == 0)
            continue;
        double l = ke_slimit(kp);
        if (pj == KE_MAXPOS || l < pl) {
            pj = j;
            pl = l;
        }
    }
    if (pj == KE_MAXPOS)
        return best;
    if (best < KE_MAXPOS && best != pj && ke_slimit(&node->pos[best]) < pl)
        return best;
    return pj;
}

/* True if the square, the position of kp at a node, is open there: as
 * kern_sq_open() decides it in the search, by the gate's estimates with
 * the same fixed costs (see gq_loop() and gq_recurse()), so that the
 * estimate takes the square where and only where the search will.
 */
static bool ke_sqopen(t_kenode *node, t_kepos *kp) {
    double lo, hi;
    uint e = ke_limit(kp, &lo, &hi);
    if (hi <= lo)
        return 0;
    double zl = node->zl;
    uint kl = ke_limbs(zl);
    double W = ke_setup + GQ_DEFIT * node->roots;
    double pl = gr_ploop_z(zl, kl, lo, hi, e + 1);
    if (W < pl)
        return 0;
    double np = gr_li(hi) - gr_li(lo) + 1;
    double ql = pow(zl, 1.0 / e);
    double mA = (ql < hi) ? ql : hi, mB = (ql > lo) ? ql : lo;
    double nv = ((mA > lo) ? gr_li(mA) - gr_li(lo) : 0)
            + zl * gr_psum(mB, hi, e);
#ifdef CHECK_OVERFLOW
    double nr = (zl >= 0x1p64) ? np : nv;
#else
    double nr = np;
#endif
    if (nr < nv)
        nr = nv;
    double g = ke_sqg(kp), g2 = divisors[ke_tau(kp) / (e + 1)].gcddm;
    double walks = node->roots * pow(kp->Z, 1 / g2 - 1 / g)
            * gr_psum(lo, hi, e / g2);
    double rec = pl + (nr - nv) * gr_rec[CR_SQFAIL][kl]
            + nv * gr_rec[CR_SQAPPLY][kl]
            + nv * ke_setup + GQ_DEFIT * walks;
    return !(W < rec * GQ_RSCALE);
}

/* The cost of the subtree at a node; HUGE_VAL once past budget. As in
 * the search, the square is open to the strategy only where ke_sqopen()
 * says. Under STRATEGY_SQDIFF, a partner left with tau 2 is taken by
 * walk_sqdiff().
 */
static double ke_cost(t_kenode *node, double budget) {
    if (ke_sqd)
        for (uint j = 0; j < node->np; ++j)
            if (node->pos[j].sqd && node->pos[j].ns == 0)
                return ke_sqleaf(&node->pos[j]);
    double w = ke_walk(node);
    if (ke_parts)
        ke_parts->nodes += ke_wt;
    bool nosq = 1;
    for (uint j = 0; j < node->np; ++j)
        if (node->pos[j].sq && node->pos[j].ns >= 2) {
            nosq = !ke_sqopen(node, &node->pos[j]);
            break;
        }
    uint best = ke_choose(node, nosq);
    if (best == KE_MAXPOS)
        return ke_walked(node, w);
    double lo, hi;
    uint e = ke_limit(&node->pos[best], &lo, &hi);
    double np = gr_li(hi) - gr_li(lo);
    if (hi <= lo || w < np * gr_ploop_z(node->zl, ke_limbs(node->zl), lo,
            hi, e + 1) / (np + 1))
        return ke_walked(node, w);
    if (w < ke_loop(node, best, 0, HUGE_VAL))
        return ke_walked(node, w);
    return ke_loop(node, best, 1, budget);
}

/* Positions to add to those of at for the estimate of the current
 * batch: of the rest bar the square and those of excl, those with even
 * tau above 2 that the search may allocate at, by descending tau, while
 * there is room (see ke_root_node()). A position with odd tau is a
 * second square, which no batch estimated has; where the batch is under
 * -k, if kern is set, highpow does not apply (see dis_pos()). Needs
 * MAXK_KERN <= 64.
 */
static ulong ke_more(ulong at, ulong excl, bool kern) {
    uint hmin = (highpow && !kern) ? 1 : 2;
    uint npos = popcount_u64(at)
            + ((divisors[kern_tau(sq0)].alldiv > 2) ? 1 : 0);
    while (npos < KE_MAXPOS) {
        uint bj = k, bt = 2;
        for (uint vj = 0; vj < k; ++vj) {
            uint t = kern_tau(vj);
            if (vj == sq0 || (((at | excl) >> vj) & 1) || (t & 1) || t <= bt
                    || divisors[t].high <= hmin)
                continue;
            bj = vj;
            bt = t;
        }
        if (bj == k)
            break;
        at |= 1UL << bj;
        ++npos;
    }
    return at;
}

/* Set up the root of the estimate for the current batch: the node as
 * the batch leaves it, with the positions of at, those -k applies to
 * (in kat) each with the odd power known to exceed b (1 if not known),
 * and the square if anything can be allocated there. Sets ke_endr,
 * ke_root and ke_high to match.
 * The least prime at a position is the least the loops there start from,
 * above the primes forced there (see maxforce[]), and not known.
 */
static double ke_pmin_at(t_node *lv, uint vi) {
    ulong p = maxforce[vi] + 1;
    while (!gr_isprime(p) || mpz_fdiv_ui(lv->aq, p) == 0)
        ++p;
    return p;
}

static void ke_root_node(t_kenode *root, ulong at, ulong kat, double b) {
    t_node *lv = &nodes[cur_batch_level];
    /* every walk of the batch expects its root residues */
    ke_setup = gq_wsetup(lv);
    double z = zmax_given;
    uint ts = kern_tau(sq0);
    double zs = dtov_d(z, sq0) / mpz_get_d(*kern_q(sq0));
    ke_endr = (divisors[ts].gcddm == 2) ? sqrt(zs) : 0;
    ke_root = (divisors[ts].alldiv == 2) ? 0.7e-6 : 1.5e-6;
    ke_high = (nf.count > 2);
    root->roots = pow(zs, 1.0 / divisors[ts].gcddm)
            * mpz_get_d(*kern_q(sq0)) * res_array(lv->level)->count
            / (TYPE_MULT(sq0) * mpz_get_d(lv->aq));
    root->zl = z / mpz_get_d(lv->aq);
    root->np = 0;
    ke_nmint = 0;
    root->nused = 0;
    for (uint vi = 0; vi < k && root->np < KE_MAXPOS; ++vi) {
        /* needs MAXK_KERN <= 64 */
        if (!((at >> vi) & 1))
            continue;
        t_kepos *kp = &root->pos[root->np++];
        kp->vi = vi;
        kp->kern = (kat >> vi) & 1;
        kp->Z = dtov_d(z, vi) / mpz_get_d(*kern_q(vi)) / (kp->kern ? b : 1);
        kp->d = TYPE_RES(vi, sq0);
        kp->sq = 0;
        kp->sqd = sqd_is_partner(lv, vi);
        kp->pmin = ke_pmin_at(lv, vi);
        kp->laste = 0;
        kp->lastp = 0;
        kp->ns = 0;
        /* the powers of the highest prime of tau come first */
        uint u = kern_tau(vi) / 2;
        while (u > 1 && kp->ns < KE_MAXSLOT) {
            uint h = divisors[u].high;
            kp->e[kp->ns++] = h - 1;
            u /= h;
        }
        kp->ns0 = kp->ns;
    }
    if (divisors[ts].alldiv > 2 && root->np < KE_MAXPOS) {
        t_kepos *kp = &root->pos[root->np++];
        kp->vi = sq0;
        kp->sq = 1;
        kp->kern = 0;
        kp->sqd = 0;
        kp->pmin = ke_pmin_at(lv, sq0);
        kp->Z = zs;
        kp->d = 0;
        kp->laste = 0;
        kp->lastp = 0;
        kp->ns = 0;
        for (uint u = ts; u > 1 && kp->ns < KE_MAXSLOT; ) {
            uint h = divisors[u].high;
            kp->e[kp->ns++] = h - 1;
            u /= h;
        }
        kp->ns0 = kp->ns;
    }
}

/* The least that can supply tau u, taken at the least prime pmin (as
 * ke_limit()).
 */
static double ke_rest(uint u, double pmin) {
    double rest = 1;
    for (; u > 1; u /= divisors[u].high)
        rest *= pow(pmin, divisors[u].high - 1);
    return rest;
}

/* The primes of the pass of -k at the position of kp, with b its bound:
 * for each even x | t_i, those as far as p^{x-1} fits, and no further
 * than b for x = 2, or for x > 2 than the bound that matches it (see
 * kern_xbounds()), the rest of t_i taken at the least prime.
 */
static double ke_npass(t_kepos *kp, double b) {
    uint t = kern_tau(kp->vi);
    double zq = kp->Z * b, np = 0;
    double need = b * ke_rest(t / 2, kp->pmin);
    t_divisors *dp = &divisors[t >> 1];
    for (uint di = 0; di < dp->alldiv; ++di) {
        uint x = 2 * dp->div[di];
        double rest = ke_rest(t / x, kp->pmin);
        double L = pow(zq / rest, 1.0 / (x - 1));
        if (kp->sqd) {
            double S = sqd_limit_d(kp->vi, x, zmax_given);
            if (L > S)
                L = S;
        }
        double P = (x == 2) ? b : pow(need / rest, 1.0 / (x - 1));
        np += gr_li((L < P) ? L : P);
    }
    return np;
}

/* The estimated cost of the current batch under -k with the positions of
 * at, including its pass and any sweep, for the bounds of ke_b, ke_cap[]
 * and ke_sweep; HUGE_VAL once past budget.
 */
static double ke_batch(ulong at, double budget) {
    t_kenode root;
    /* positions -k passes over are neither allocated at nor swept */
    ulong all, passed;
    kern_sets(0, &all, &passed);
    ke_root_node(&root, ke_more(at, (all | passed) & ~at, 1), at, ke_b);
    ke_swept = 0;
    double cost = 0;
    /* Each prime of a sweep is tried by reject_single(), as for a loop,
     * and those it lets through (see gr_nreach()) are tested mod p by
     * reject_square(). As elsewhere for -k, r is taken from zmax as
     * given.
     */
    uint g = divisors[kern_tau(sq0)].gcddm;
    double ct = (g > 1) ? GQ_RES : 0, fg = gq_resfrac(g);
    double r = HUGE_VAL;
#ifdef CHECK_OVERFLOW
    {
        t_node *lv = &nodes[cur_batch_level];
        r = (zmax_given - mpz_get_d(lv->rq)) / mpz_get_d(lv->aq);
    }
#endif
    for (uint j = 0; j < root.np; ++j) {
        t_kepos *kp = &root.pos[j];
        if (kp->sq)
            continue;   /* neither passed nor swept */
        /* the pass, and the sweep of each power in turn */
        if (kp->kern) {
            double pass = KE_PELL * ke_npass(kp, ke_b);
            cost += pass;
            if (ke_parts)
                ke_parts->pass += pass;
        }
        for (uint i = 0; ke_sweep && i < kp->ns; ++i) {
            uint e = kp->e[i];
            ulong cap = ke_cap[xi(e + 1)];
            if ((i && kp->e[i - 1] == e) || !cap)
                continue;
            double other = 1;
            for (uint l = 0; l < kp->ns; ++l)
                if (l != i)
                    other *= pow(kp->pmin, kp->e[l]);
            /* as prep_midp() finds its top, away from -k */
            double L = kp->kern ? pow(kp->Z / other, 1.0 / e)
                    : pow(kp->Z / ke_mint(kp->vi, ke_tau(kp) / (e + 1)),
                        1.0 / e);
            double W = cap;
            if (kp->sqd) {
                double S = sqd_limit_d(kp->vi, e + 1, zmax_given);
                if (L > S)
                    L = S;
            }
            if (L <= W)
                continue;
            ke_swept = 1;
            double np = gr_li(L) - gr_li(W);
            double pp = gr_ploop_z(root.zl, ke_limbs(root.zl), W, L, e + 1)
                    / (np + 1);
            double nr = gr_nreach(r, W, L, e + 1);
            /* its walks have this power allocated */
            t_kenode sw = root;
            t_kepos *sp = &sw.pos[j];
            --sp->ns;
            memmove(&sp->e[i], &sp->e[i + 1], (sp->ns - i) * sizeof(sp->e[0]));
            double sr = root.roots * pow(W, 1.0 - e) / (e - 1) / log(W);
            cost += ke_price(&sw) * sr;
            if (ke_parts)
                ke_parts->roots += sr;
            if (e == 2 && ke_endr > 0) {
                double re = sqrt(2 * ke_endr);
                if (re < W)
                    re = W;
                cost += np * pp + nr * (ct + GQ_ROOT / 2)
                        + (gr_rec[CR_SQAPPLY][ke_limbs(root.zl)] + ke_setup)
                            * ((gr_li(re) - gr_li(W)) / 2
                            + ke_endr / re / log(re));
            } else {
                /* the rest are passed over at the cost of trying them */
                double sw = (KE_SWEEP > pp) ? KE_SWEEP - pp : 0;
                cost += np * pp + nr * (ct + fg * sw);
            }
        }
    }
    if (cost > budget)
        return HUGE_VAL;
    if (ke_parts)
        ke_parts->sweep = cost - ke_parts->pass;
    ke_wt = 1;
    return cost + ke_cost(&root, budget - cost);
}

/* the estimated cost of walking the whole of the current batch */
static double ke_plain(void) {
    uint ts = kern_tau(sq0);
    double q = mpz_get_d(*kern_q(sq0));
    t_node *lv = &nodes[cur_batch_level];
    t_kenode whole = { .np = 0 };
    ke_setup = gq_wsetup(lv);
    ke_root = (divisors[ts].alldiv == 2) ? 0.7e-6 : 1.5e-6;
    return ke_setup + ke_price(&whole)
            * pow(dtov_d(zmax_given, sq0) / q, 1.0 / divisors[ts].gcddm) * q
            * res_array(lv->level)->count
            / (TYPE_MULT(sq0) * mpz_get_d(lv->aq));
}

/* The estimated cost of the current batch, complete at np, under
 * STRATEGY_SQDIFF (see best_sqdiff()); 0 if no position is a partner of
 * its square. A partner with odd tau left is a Pell case, and one with
 * tau 2 left goes straight to walk_sqdiff(). Else the search is
 * estimated as for -k (see ke_batch()), with no bound on odd powers, no
 * pass and no sweep, and at most the cost of walking the batch whole:
 * over the partners, and the positions with the highest tau of the rest
 * that the default strategy may take, while there is room; at each node
 * allocating where best_sqdiff() would (see ke_choose()), until a
 * partner is left with tau 2 (see ke_sqleaf()). As for -k, all is taken
 * from zmax as given, not from the current state of the search.
 */
static double ke_sqdiff(t_node *np) {
    ulong at = 0;
    uint npos = (divisors[kern_tau(sq0)].alldiv > 2) ? 1 : 0;
    double leaf = 0;
    for (uint vj = 0; vj < k; ++vj) {
        if (!sqd_is_partner(np, vj))
            continue;
        uint t = kern_tau(vj);
        if (t & 1)
            return KE_SQPELL;
        ke_sqsplits[vj] = sqd_splits_d(vj);
        if (t == 2) {
            if (leaf == 0)
                leaf = KE_SQWALK + KE_SQSPLIT * ke_sqsplits[vj];
            continue;
        }
        if (npos < KE_MAXPOS) {
            at |= 1UL << vj;
            ++npos;
        }
    }
    if (leaf > 0)
        return leaf;
    if (!at)
        return 0;

    ulong *cap = ke_cap;
    t_keparts *parts = ke_parts;
    ke_cap = maxp;
    ke_parts = NULL;
    ke_sqd = 1;
    t_kenode root;
    ke_root_node(&root, ke_more(at, 0, 0), 0, 1);
    double whole = ke_walk(&root);
    ke_wt = 1;
    double cost = ke_cost(&root, whole);
    if (cost > whole)
        cost = whole;
    ke_sqd = 0;
    ke_cap = cap;
    ke_parts = parts;
    return cost;
}

/* True if a batch, complete at np, that STRATEGY_SQDIFF can take should be
 * left to it: that is, unless -k at the positions in at is estimated to
 * cost less.
 */
bool ke_prefer_sqdiff(t_node *np, ulong at) {
    ke_b = kern_b;
    ke_cap = maxp;
    ke_sweep = need_midp;
    double cs = (zmax_given > 0) ? ke_sqdiff(np) : 0;
    double ck = (cs > 0) ? ke_batch(at, cs) : HUGE_VAL;
    return !(ck < cs);
}

/* The caps below the current batch under -ka with a bound W of -W chosen
 * for it, into cap: W for each power it applies to, as prep_mp() would
 * for "-W<W>" but never above a cap given, and the caps given for the
 * rest. Only made where -W is not given, so maxp[] holds those caps.
 */
static void kern_w_cap(ulong W, ulong *cap) {
    memcpy(cap, maxp, xsize() * sizeof(ulong));
    t_divisors *dp = &divisors[target_lcm];
    for (uint di = 0; di < dp->alldiv; ++di) {
        uint dm = dp->div[di] - 1;
        if (highpow ? dm == 0 : ispow2_u64(dm + 1))
            break;
        if (!cap[di] || W < cap[di])
            cap[di] = W;
    }
}

/* Estimate for the bounds of -W that ks chose for the current batch, or
 * else those the options gave.
 */
static inline void ke_bounds(t_kern *ks) {
    ke_cap = ks->wcap ? ks->wcap : maxp;
    ke_sweep = ks->wcap ? 1 : need_midp;
}

/* a choice recovered from the log for the batch of this id, see ja_save():
 * with any bounds of -W chosen per power by -Wa, see kern_save()
 */
static struct {
    bool valid;
    int id;
    ulong b, w;
    uint keep;
    /* as logged: read before xi() can map them, see kern_restore() */
    uint nwx;
    ulong *wxw;
    uint *wxe;
} kern_logged = { 0, 0, 0, 0, 0, 0, NULL, NULL };

/* The bounds tried for -k and for -W under -ka, the latter in an order
 * that gets a good estimate early to cut the others short: no sweep is
 * the slowest to estimate where it is not the cheapest.
 */
static const ulong kern_bgrid[] = {
    1000UL, 2000UL, 5000UL, 10000UL, 20000UL, 50000UL,
    100000UL, 200000UL, 500000UL, 1000000UL, 2000000UL, 5000000UL,
    10000000UL, 20000000UL, 50000000UL, 100000000UL, 200000000UL,
    500000000UL, 1000000000UL, 2000000000UL, 5000000000UL,
    10000000000UL, 20000000000UL, 50000000000UL
};
static const ulong kern_wgrid[] = {
    100000UL, 30000UL, 10000UL, 300000UL, 1000000UL, 3000UL, 1000UL, 0UL
};
#define KERN_NB (sizeof(kern_bgrid) / sizeof(kern_bgrid[0]))
#define KERN_NW (sizeof(kern_wgrid) / sizeof(kern_wgrid[0]))

/* Have kern_plan() estimate with costs per root from the cost table, if
 * we are at the batch and they can be had; and return the cost of walking
 * the batch whole.
 */
static double kern_price(t_kern *ks) {
    bool at_batch = 1;
    for (uint vi = 0; vi < k; ++vi) {
        uint vil = cur_vlevel[vi];
        if (vil > 1 && value[vi].alloc[vil - 1].level > cur_batch_level)
            at_batch = 0;
    }
    ke_priced = 0;
    ke_nprice = 0;
    if (at_batch && walk_v_price_prep(&nodes[cur_batch_level])) {
        /* needs k <= MAXK_KERN */
        for (uint vi = 0; vi < k; ++vi)
            ke_t0[vi] = kern_tau(vi);
        double c = walk_v_price(ke_t0);
        if (c > 0) {
            ks->price = c;
            ke_priced = 1;
        }
    }
    return ke_plain();
}

/* -Wa: the sampling of loops for an estimate (see wa_loop()), coarse for
 * the search over bounds and fine to settle a near tie.
 */
typedef struct {
    uint exact, pts, run;
} t_wasample;
static const t_wasample wa_coarse = { 2, 4, 1 };
static const t_wasample wa_fine = { 8, 6, 2 };
static t_wasample wa_sample = { 2, 4, 1 };
#define WA_TIE 0.1      /* estimates this close are settled finely */
#define WA_WMIN 30      /* the least bound of -W tried */
#define WA_MAXTRY 40    /* the most bounds tried, enough for 3.10^19 */

/* -Wa: the caps for the bounds wx of -W for each power p^{x-1} at xi(x)
 * (0 for none), into cap: as kern_w_cap() does for a single bound.
 */
static void wa_caps(ulong *wx, ulong *cap) {
    memcpy(cap, maxp, xsize() * sizeof(ulong));
    for (uint i = 0; i < xsize(); ++i)
        if (wx[i] && (!cap[i] || wx[i] < cap[i]))
            cap[i] = wx[i];
}

/* -Wa: the estimate for the current batch at np with the bounds wx of -W
 * for each power, at the sampling given. cap is scratch space.
 */
static double wa_try(t_node *np, ulong *wx, ulong *cap, t_wasample sm) {
    wa_sample = sm;
    for (uint i = 0; i < xsize(); ++i)
        if (wx[i]) {
            wa_caps(wx, cap);
            return sweep_estimate(np, cap);
        }
    return sweep_estimate(np, NULL);
}

/* -Wa: choose the bound of -W for the power at xi() index i, with the
 * bounds for the other powers as wx has them, its own there 0 for none
 * and e the estimate with that; its greatest p in reach is top. Sets
 * wx[i] to the bound chosen, and returns the estimate with it.
 * The bounds tried are 1 and 3 times a power of 10, from the greatest
 * below top (at or above which it sweeps nothing) down to WA_WMIN, so
 * that they scale with zmax. All of them are tried: the estimates need
 * not have a single minimum (on D(12,11) one at 3.10^8 lies above the
 * best at 10^6, with 3.10^7 between them worse than both), so a search
 * that stops once the estimates rise can settle for a bound several
 * times worse than the best. If the best and a bound either side are
 * within WA_TIE, the two are estimated again with fine sampling.
 */
static double wa_power(
    t_node *np, uint i, ulong top, double e, ulong *wx, ulong *cap
) {
    /* the greatest 10^a or 3.10^a below top */
    ulong w = 1;
    while (w <= top / 10)
        w *= 10;
    if (3 * w < top)
        w *= 3;
    /* the bounds tried in order, after none, and their estimates */
    ulong ws[WA_MAXTRY + 1];
    double es[WA_MAXTRY + 1];
    uint n = 0, bi = 0;
    ws[n] = 0;
    es[n++] = e;
    while (w >= WA_WMIN && n <= WA_MAXTRY) {
        wx[i] = w;
        ws[n] = w;
        es[n] = wa_try(np, wx, cap, wa_coarse);
        if (es[n] < es[bi])
            bi = n;
        ++n;
        /* 3.10^a, then 10^a */
        w = (w % 3 == 0) ? w / 3 : w * 3 / 10;
    }
    /* a near tie with a bound either side is settled finely */
    uint ni = bi;
    if (bi > 0)
        ni = bi - 1;
    if (bi + 1 < n && (ni == bi || es[bi + 1] < es[ni]))
        ni = bi + 1;
    if (bi && ni != bi && es[ni] < es[bi] * (1 + WA_TIE)) {
        wx[i] = ws[bi];
        double fb = wa_try(np, wx, cap, wa_fine);
        wx[i] = ws[ni];
        double fn = wa_try(np, wx, cap, wa_fine);
        if (fn < fb)
            bi = ni;
    }
    wx[i] = ws[bi];
    return es[bi];
}

/* -Wa: choose the bounds of -W for each power for the current batch,
 * into ks with its estimate. Each power in reach of a sweep at all is
 * chosen for in turn (see wa_power()), that with the least reach first,
 * holding the others as chosen so far. A batch estimated to cost less
 * than KE_PLAN_MIN unswept is not worth choosing for, and is not swept.
 * cap is scratch space for the caps.
 */
static ulong wa_nplan = 0, wa_nswept = 0;
static double wa_time = 0;
static ulong *wa_wx = NULL;     /* the bounds chosen for the batch */
static void wa_plan(t_kern *ks, ulong *cap) {
    static ulong *top = NULL;
    static uint *order = NULL;
    uint nx = xsize();
    /* wa_wx may already exist, from a recovered choice (see kern_plan()) */
    if (!wa_wx)
        wa_wx = malloc(nx * sizeof(ulong));
    if (!top) {
        top = malloc(nx * sizeof(ulong));
        order = malloc(nx * sizeof(uint));
    }
    t_node *np = &nodes[cur_batch_level];
    double t0 = gr_now();
    t_cc save = cc;
    memset(wa_wx, 0, nx * sizeof(ulong));
    double best = wa_try(np, wa_wx, cap, wa_coarse);
    uint n = 0;
    if (best >= KE_PLAN_MIN) {
        /* the reach of each power: what a bound of 1 would sweep */
        for (uint i = 0; i < nx; ++i)
            wa_wx[i] = 1;
        wa_caps(wa_wx, cap);
        sweep_limits(np, cap, top);
        memset(wa_wx, 0, nx * sizeof(ulong));
        /* those in reach, by increasing reach */
        for (uint i = 0; i < nx; ++i) {
            if (top[i] <= WA_WMIN)
                continue;
            uint j = n++;
            while (j > 0 && top[order[j - 1]] > top[i]) {
                order[j] = order[j - 1];
                --j;
            }
            order[j] = i;
        }
    }
    bool swept = 0;
    if (n)
        ++wa_nplan;
    for (uint j = 0; j < n; ++j) {
        uint i = order[j];
        best = wa_power(np, i, top[i], best, wa_wx, cap);
        if (wa_wx[i])
            swept = 1;
    }
    if (swept) {
        ++wa_nswept;
        ks->wx = wa_wx;
    }
    wa_sample = wa_coarse;
    ks->est = best;
    cc = save;
    wa_time += gr_now() - t0;
}

/* -Wf: choose the bounds of -W for each power for the current batch,
 * into ks, by formula rather than estimates. For each power p^{x-1} in
 * reach of a sweep at all, the bound is A (zmax / aq)^{1/x}, swept if
 * that is below its reach, where A = c x_0^WF_EXP for the least such
 * x_0 and the constant c of -Wf, times 2^{m - WF_M0} if m = wf_resid(x_0)
 * is greater than WF_M0. A batch with a square fixed is not swept, nor
 * one with m < 0 or m > WF_MMAX. cap is scratch space for the caps.
 * The formula was fitted to the best bounds for D(4p,k) and D(8p,k), each
 * with a single dominant power: on such batches it lands within 3.5% of
 * the best cost found with one A for the whole run.
 */
#define WF_EXP -0.35

/* If, at every position, the tau left is a power of 2 once p^{x-1} is
 * taken out where it fits, the mean log2 of those powers of 2; else -1.
 * A sweep pays only if they are all powers of 2, and small: across 37
 * batches of 13 targets, it gained 2-13x where the mean was at most 2.2
 * and about 1.2x around 3.1, and lost up to 10x where they were not all
 * powers of 2. From 3.2 to 4.8 the gain ran from +8% to -55%.
 */
static double wf_resid(uint x) {
    uint sum = 0;
    for (uint vi = 0; vi < k; ++vi) {
        uint t = value[vi].alloc[cur_vlevel[vi] - 1].t;
        if (t % x == 0)
            t /= x;
        if (!ispow2_u64(t))
            return -1;
        sum += __builtin_ctz(t);
    }
    return (double)sum / k;
}
#define WF_MMAX 3.5     /* no sweep where wf_resid() is above this */
/* Where wf_resid() is m > WF_M0, A grows by 2^{m - WF_M0}: fitted to
 * scans of c for 15 batches of 6 targets, it is within 5% of the best
 * cost on average, 35% at worst, where a fixed c was within 21% and 76%.
 * Below WF_M0 a smaller A risks much more than a larger one: for D(44,7)
 * a third less than the best can cost more than no sweep at all.
 */
#define WF_M0 1.4

static void wf_plan(t_kern *ks, ulong *cap) {
    static ulong *top = NULL;
    uint nx = xsize();
    /* wa_wx may already exist, from a recovered choice (see kern_plan()) */
    if (!wa_wx)
        wa_wx = malloc(nx * sizeof(ulong));
    if (!top)
        top = malloc(nx * sizeof(ulong));
    t_node *np = &nodes[cur_batch_level];
    if (np->have_square)
        return;
    double t0 = gr_now();
    /* the reach of each power: what a bound of 1 would sweep */
    for (uint i = 0; i < nx; ++i)
        wa_wx[i] = 1;
    wa_caps(wa_wx, cap);
    sweep_limits(np, cap, top);
    memset(wa_wx, 0, nx * sizeof(ulong));
    uint x0 = 0;
    for (uint i = 0; i < nx; ++i) {
        uint x = divisors[target_lcm].div[i];
        if (top[i] > WA_WMIN && (!x0 || x < x0))
            x0 = x;
    }
    double m = x0 ? wf_resid(x0) : -1;
    if (x0)
        ++wa_nplan;
    if (m >= 0 && m <= WF_MMAX) {
        double a = sweep_form * pow(x0, WF_EXP);
        if (m > WF_M0)
            a *= pow(2, m - WF_M0);
        double room = mpz_get_d(zmax) / mpz_get_d(np->aq);
        bool swept = 0;
        for (uint i = 0; i < nx; ++i) {
            if (top[i] <= WA_WMIN)
                continue;
            double w = a * pow(room, 1.0 / divisors[target_lcm].div[i]);
            if (w < top[i]) {
                wa_wx[i] = (ulong)w;
                swept = 1;
            }
        }
        if (swept) {
            ++wa_nswept;
            ks->wx = wa_wx;
        }
    }
    wa_time += gr_now() - t0;
}

/* -Wa or -Wf: report what it chose, and the time it took to choose */
void wa_report(void) {
    report("000 %s: chose for %lu batches, %lu swept (%.2fs), counted %.3fs\n",
            sweep_form > 0 ? "-Wf" : "-Wa", wa_nplan, wa_nswept, wa_time,
            cc.on ? cc_work() : 0.0);
}

/* Under -ka, choose for the current batch (one that fixes exactly one
 * square) whether -k is to apply, and with what bound; and the bound of
 * -W and the count of -K, unless the options gave those. Each choice of
 * the three is estimated by ke_batch(), and the cheapest taken; a batch
 * that STRATEGY_SQDIFF can take is left to it unless the cheapest is
 * estimated to cost less than that. A choice recovered from the log for
 * this batch is taken as it is: the batch must go on as it began, even
 * if the estimates would now differ. A batch that would take less than
 * KE_PLAN_MIN to walk whole is not worth choosing for, and -k does not
 * apply to it.
 * Under -Wa or -Wf, the bound of -W is then chosen for a batch that -k
 * does not apply to (see wa_plan(), wf_plan()), which may be any batch.
 * Sets what is chosen in ks, with the caps below the batch for a bound of
 * -W chosen (see sweep_batch()), and kern_b and kern_keep to match.
 */
void kern_plan(t_kern *ks) {
    static ulong *cap = NULL, *wcap = NULL;
    ks->planned = 0;
    ks->b = 0;
    ks->w = 0;
    ks->keep = kern_keep;
    ks->est = 0;
    ks->price = 0;
    ks->wcap = NULL;
    ks->wx = NULL;
    ks->shown = kern_auto && ks->on;
    if (!ks->on && !sweep_chosen())
        return;
    ks->planned = 1;
    if (!cap)
        cap = malloc(xsize() * sizeof(ulong));
    if (kern_logged.valid && kern_logged.id == ks->id) {
        ks->b = kern_logged.b;
        ks->w = kern_logged.w;
        ks->keep = kern_logged.keep;
        if (kern_logged.nwx) {
            if (!wa_wx)
                wa_wx = malloc(xsize() * sizeof(ulong));
            memset(wa_wx, 0, xsize() * sizeof(ulong));
            for (uint j = 0; j < kern_logged.nwx; ++j)
                wa_wx[xi(kern_logged.wxe[j] + 1)] = kern_logged.wxw[j];
            ks->wx = wa_wx;
        }
    } else if (kern_auto && ks->on && zmax_given > 0
            && kern_price(ks) >= KE_PLAN_MIN) {
        /* -k must cost less than walking the batch whole, which the
         * search without it can always do.
         */
        double budget = ke_plain();
        t_node *lp = &nodes[cur_batch_level];
        if (kern_sqdiff(lp)) {
            /* it stays with STRATEGY_SQDIFF where that cannot be estimated */
            double cs = ke_sqdiff(lp);
            if (cs < budget)
                budget = cs;
        }
        ulong at, passed;
        kern_sets(0, &at, &passed);
        uint kmin = 0, kmax = popcount_u64(passed);
        if (kern_keep_given)
            kmin = kmax = kern_keep;
        for (uint keep = kmin; keep <= kmax && budget > 0; ++keep) {
            kern_sets(keep, &at, &passed);
            /* nothing for -k to do */
            if (!at)
                continue;
            for (uint wi = 0; wi < KERN_NW; ++wi) {
                ulong w = need_midp ? 0 : kern_wgrid[wi];
                if (w) {
                    kern_w_cap(w, cap);
                    ke_cap = cap;
                    ke_sweep = 1;
                } else {
                    ke_cap = maxp;
                    ke_sweep = need_midp;
                }
                for (uint bi = 0; bi < KERN_NB; ++bi) {
                    ke_b = kern_bgrid[bi];
                    /* more primes in the pass than the best costs in all */
                    if (KE_PELL * gr_li(ke_b) > budget)
                        break;
                    double c = ke_batch(at, budget);
                    if (c < budget) {
                        budget = c;
                        ks->b = ke_b;
                        /* a bound above every limit is no sweep at all */
                        ks->w = ke_swept ? w : 0;
                        ks->keep = keep;
                        ks->est = c;
                    }
                }
                if (need_midp)
                    break;
            }
        }
    }
    ke_priced = 0;
    if (!ks->b) {
        ks->on = 0;
        /* a batch at level 0 (no forced primes) has no level above it
         * for a sweep, see prep_presquare()
         */
        if (sweep_chosen() && cur_batch_level > 0
                && !(kern_logged.valid && kern_logged.id == ks->id)) {
            if (sweep_form > 0)
                wf_plan(ks, cap);
            else
                wa_plan(ks, cap);
        }
    }
    if (ks->w) {
        ks->shown = 1;
        if (!wcap)
            wcap = malloc(xsize() * sizeof(ulong));
        kern_w_cap(ks->w, wcap);
        ks->wcap = wcap;
    } else if (ks->wx) {
        ks->shown = 1;
        if (!wcap)
            wcap = malloc(xsize() * sizeof(ulong));
        wa_caps(ks->wx, wcap);
        ks->wcap = wcap;
    }
}

/* Append to buf what -ka chose for the current batch, as tags for its
 * 203 line: at most 3 * (5 + MAX_DEC_ULONG) + 40 characters, which
 * DIAG_TAGS allows for.
 */
void kern_tags(char *buf) {
    if (!kern_planned())
        return;
    t_kern *ks = kern_cur();
    if (kern_auto)
        buf += sprintf(buf, " [k=%lu]", ks->b);
    if (ks->w)
        buf += sprintf(buf, " [W=%lu]", ks->w);
    if (ks->wx) {
        /* as for -Wx, at most xsize() entries, which DIAG_TAGS allows for */
        char sep = '=';
        buf += sprintf(buf, " [Wx");
        for (uint i = 0; i < xsize(); ++i)
            if (ks->wx[i]) {
                buf += sprintf(buf, "%c%lu^%u", sep, ks->wx[i],
                        divisors[target_lcm].div[i] - 1);
                sep = ',';
            }
        buf += sprintf(buf, "]");
    }
    if (ks->b && ks->keep)
        buf += sprintf(buf, " [K=%u]", ks->keep);
    if ((ks->b || sweep_choose) && ks->est > 0)
        buf += sprintf(buf, " [est=%.2f]", ks->est);
    if (ks->price > 0)
        sprintf(buf, " [rootus=%.2f]", ks->price * 1e6);
}

/* Under -ap, show on a 205 line what the current batch is estimated to
 * cost, if it fixes exactly one square: under -k, with the bounds given
 * or those -ka chose, the total and what it is made of (see t_keparts);
 * under STRATEGY_SQDIFF, where that can take the batch; and walked whole,
 * which the search without -k can always do, and may improve on by far.
 * kern_show_total() then gives the sum over the batches estimated under
 * -k, or else under STRATEGY_SQDIFF, and the number of batches left out.
 */
static double kern_shown = 0;
static uint kern_nshown = 0, kern_nleft = 0;
void kern_show(void) {
    static int last = -1;
    t_node *lp = &nodes[cur_batch_level];
    if (lp->have_square != 1 || !(zmax_given > 0))
        return;
    t_kern *ks = kern_state(lp);
    double whole = kern_price(ks);
    double cs = kern_sqdiff(lp) ? ke_sqdiff(lp) : 0;
    double est = cs;
    report("205 b%u:", batch_alloc - 1);
    if (ks->b && ks->on && ks->at) {
        t_keparts parts = { 0, 0, 0, 0 };
        ke_b = ks->b;
        ke_bounds(ks);
        ke_parts = &parts;
        est = ke_batch(ks->at, HUGE_VAL);
        ke_parts = NULL;
        report(" -k %.2fs = pass %.2f + sweep %.2f + rest %.2f"
                " (%.3g nodes, %.3g roots);", est, parts.pass, parts.sweep,
                est - parts.pass - parts.sweep, parts.nodes, parts.roots);
    }
    if (cs > 0)
        report(" sqdiff %.2fs;", cs);
    report(" whole %.2fs\n", whole);
    ke_priced = 0;
    if (last != batch_alloc) {
        last = batch_alloc;
        if (est > 0) {
            kern_shown += est;
            ++kern_nshown;
        } else
            ++kern_nleft;
    }
}

void kern_show_total(void) {
    if (kern_nshown || kern_nleft)
        report("205 total %.2fs (batches estimated %u, not estimated %u)\n",
                kern_shown, kern_nshown, kern_nleft);
}

/* What -ka or -Wa chose for the current batch, as a field of the 316 log
 * line (see ja_save()): " k<id>:<bound of -k>,<bound of -W>,<count of -K>",
 * the first 0 if -k is not to apply; then for each power p^e that -Wa
 * chose a bound W of -W for, "/<W>^<e>". A recovered run takes it from
 * there rather than choosing again.
 */
void kern_save(FILE *fp) {
    t_kern *ks = kern_cur();
    if (!kern_planned())
        return;
    fprintf(fp, " k%d:%lu,%lu,%u", ks->id, ks->b, ks->w, ks->keep);
    if (ks->wx)
        for (uint i = 0; i < xsize(); ++i)
            if (ks->wx[i])
                fprintf(fp, "/%lu^%u", ks->wx[i],
                        divisors[target_lcm].div[i] - 1);
}

/* Restore what kern_save() wrote, if it is next in s; returns what
 * follows it, or NULL if it cannot be parsed.
 */
char *kern_restore(char *s) {
    if (s[0] != ' ' || s[1] != 'k')
        return s;
    int off = 0;
    if (sscanf(s + 2, "%d:%lu,%lu,%u%n", &kern_logged.id, &kern_logged.b,
            &kern_logged.w, &kern_logged.keep, &off) != 4 || off == 0)
        return NULL;
    kern_logged.valid = 1;
    s += 2 + off;
    kern_logged.nwx = 0;
    while (s[0] == '/') {
        ulong w;
        uint e;
        off = 0;
        if (sscanf(s + 1, "%lu^%u%n", &w, &e, &off) != 2 || off == 0
                || target_lcm % (e + 1))
            return NULL;
        uint j = kern_logged.nwx++;
        kern_logged.wxw = realloc(kern_logged.wxw,
                kern_logged.nwx * sizeof(ulong));
        kern_logged.wxe = realloc(kern_logged.wxe,
                kern_logged.nwx * sizeof(uint));
        kern_logged.wxw[j] = w;
        kern_logged.wxe[j] = e;
        s += 1 + off;
    }
    return s;
}

/* -Wa: the bound of -W for each batch that -k does not apply to is
 * chosen by estimated cost (see kern_plan()), with sweep_estimate()
 * estimating each choice from what follows.
 * The search below a node is estimated as -ja would make it, to a depth
 * of sweep_choose levels: at each node, the position best_v() chooses
 * there, and for each x the choice of gate_walk(); a loop costs its own
 * part (as gr_own() or gq_loop()) and its children, those of the first
 * few primes each applied and costed, then a few points spread
 * geometrically over the rest, each of a few primes, and summed as a
 * power of the prime between them (see gr_seg()), as wa_sample has
 * it. A node at the depth,
 * or one beyond what the estimate models (a special strategy, a flip,
 * more than one square fixed), is priced as a walk.
 * Under -ja1 to depth 4 (counted cost, against the best of fixed -W in
 * 300..30000): D(12,7) -x155385466971 5.53 against 5.80; D(12,8) -f5
 * -x15724736975643 33.87 against 36.55; D(20,6) -x1e18, 1e19, 1e20
 * 0.92, 2.11, 5.52 against 1.04, 2.22, 7.51; D(28,7) -x1e27, 1e28, 1e29
 * 1.07, 2.21, 4.61 against 1.14, 2.28, 5.42; D(20,5) -x1.5e15 0.327
 * against 0.324; but D(28,5) -x1e26 60.37 against 58.44. Choosing took
 * 0.04-0.38s of CPU time.
 */
#define WA_MAXPTS 8     /* the most points wa_sample may have */
static double wa_node(t_node *pl, uint d);

/* The cost of walking the node at pl. A linear walk's cost per
 * iteration is as learnt by level; until anything is learnt, it is
 * priced from the cost table for the node as it is, where that can be
 * had, rather than taken as GR_DEFIT: the first batches are planned
 * before any walk is sampled, and may be the largest (D(28,5) -x1e26,
 * batch 5: 0.4us by default, 3-12us actual).
 */
static double wa_walk(t_node *pl) {
    if (pl->have_square > 1)
        return gr_setup;
    if (pl->have_square)
        return gq_wcost(pl);
    if (gr_cit_learnt(pl->level) < 0 && walk_v_price_prep(pl)) {
        double c = walk_v_iprice();
        if (c >= 0)
            return gr_wsetup(0) + c * gr_iters(pl);
    }
    return gr_wcost(pl);
}

/* the child for prime q applied at cl, costed to depth d; 0 if rejected */
static double wa_one(
    t_node *pl, t_node *cl, uint vi, ulong q, uint x, uint d
) {
    double c = 0;
    if (apply_single(pl, cl, vi, q, x)) {
        c = wa_node(cl, d);
        --cur_vlevel[vi];
    }
    return c;
}

/* The loop over p^{x-1} at v_i for the primes after p up to cap below
 * the node at pl, its children costed to depth d.
 */
static double wa_loop(
    t_node *pl, uint vi, uint x, ulong p, ulong cap, uint d
) {
    t_node *cl = &nodes[pl->level + 1];
    double total = pl->have_square ? gq_loop(pl, vi, p, cap, x).own
            : gr_own(pl, p, cap, x);
    /* the children's costs fall steeply with q: the first carry most */
    for (uint m = 0; m < wa_sample.exact; ) {
        p = next_prime(p);
        if (p > cap)
            return total;
        if (known_prime(pl, p))
            continue;
        total += wa_one(pl, cl, vi, p, x, d);
        ++m;
    }
    if (gr_li(cap) - gr_li(p) <= wa_sample.pts * wa_sample.run) {
        for (ulong q = next_prime(p); q <= cap; q = next_prime(q))
            if (!known_prime(pl, q))
                total += wa_one(pl, cl, vi, q, x, d);
        return total;
    }
    uint pts = wa_sample.pts;
    double a = p + 1, b = cap, qs[WA_MAXPTS], ms[WA_MAXPTS];
    for (uint j = 0; j < pts; ++j) {
        double q0 = a * pow(b / a, (double)j / (pts - 1));
        ulong q = sample_start(pl, p, q0, cap, wa_sample.run);
        double sum = 0;
        uint m = 0;
        while (m < wa_sample.run) {
            q = next_prime(q);
            if (q > cap)
                break;
            if (known_prime(pl, q))
                continue;
            sum += wa_one(pl, cl, vi, q, x, d);
            ++m;
        }
        qs[j] = q0;
        ms[j] = m ? sum / m : 0;
    }
    for (uint j = 0; j + 1 < pts; ++j)
        total += gr_seg(qs[j], qs[j + 1], ms[j], ms[j + 1]);
    return total;
}

/* the search below the node at pl, as -ja would make it, to depth d */
static double wa_node(t_node *pl, uint d) {
    if (d == 0 || pl->level + 2 >= maxlevel)
        return wa_walk(pl);
    t_act *ca = &acts[pl->level + 1];
    t_act save = *ca;
    double total = 0;
    uint vi = best_v(ca);
    if (vi >= BV_SPECIAL) {
        total = wa_walk(pl);
        goto done;
    }
    t_allocation *ap = &value[vi].alloc[cur_vlevel[vi] - 1];
    uint ti = ap->t;
    t_divisors *dp = &divisors[ti];
    ca->vi = vi;
    ca->ti = ti;
    for (uint di = 0; di < dp->highdiv; ++di) {
        uint x = dp->div[di];
        uint nextt = ti / x;
        ca->di = di;
        if (done_in_reverse(vi, x, nextt))
            continue;
        ulong p = start_p(vi, x);
        ulong limp = limit_p(ca, vi, x, nextt);
        switch (classify_x(pl, vi, x, p, limp)) {
          case XR_SKIP:
            continue;
          case XR_WALK:
          case XR_FLIP:
            /* the loops of earlier x stand */
            total += wa_walk(pl);
            goto done;
          case XR_WALK1: {
            /* as ja_cost() */
            p = cost_start(pl, p);
            double m = TYPE_MULT(vi) * mpz_get_d(pl->aq) / mpz_get_d(ap->q);
            total += ja_w1call + (gr_li(limp) - gr_li(p) + 1)
                    * (ja_w1s + (ja_w1c + JA_W1T) / (m < 1 ? 1 : m));
            continue;
          }
          case XR_RANGE:
            break;
        }
        if (gate_walk(pl, ca, p, limp)) {
            total += wa_walk(pl);
            goto done;
        }
        ulong cap = (limp_cap && limp_cap < limp) ? limp_cap : limp;
        p = cost_start(pl, p);
        if (cap > p)
            total += wa_loop(pl, vi, x, p, cap, d - 1);
    }
  done:
    *ca = save;
    return total;
}

/* -Wa: the estimated cost of the search below the batch complete at np */
double wa_subtree(t_node *np) {
    return wa_node(np, sweep_choose);
}

/* -Wa: the estimated cost of a sweep's entry for p^{x-1} at v_i, p in
 * (lo, hi], below the batch complete at np: a loop whose children all
 * walk.
 */
double wa_entry(t_node *np, uint vi, uint x, ulong lo, ulong hi) {
    if (np->have_square)
        return gq_recurse(np, vi, lo, hi, x);
    return wa_loop(np, vi, x, lo, hi, 0);
}

/* -ja2 learns the actual cost of what it chose against the estimate, in
 * nine parts: walking the node, walk_1_set(), recursing, recursing
 * where a square is left, where the children can flip, where t = 2 is
 * left, and where a higher power of 2 is left; and below one fixed
 * square, walking and recursing. A walk is timed
 * whole, and a position chosen one x at a time, each x being of a single
 * part. The estimates are then corrected by the ratios found.
 * Walking and walk_1_set() are off by small factors, learnt per level.
 * Recursing is estimated as if every child walks, which is about right
 * for the smallest nodes and far too high for the rest, by a factor
 * that depends on the size of the node and hardly on its level: on
 * D(96,4) -j4 -x1e16 actual/estimated was 0.6 for nodes that would cost
 * 0.1-1ms to walk, 0.06 at 0.1-1s and 0.004 at 1000s, and nodes of all
 * those sizes share a level. So the parts for recursing are learnt by
 * the node's estimated cost to walk, in bands of a factor of 8 from
 * 2^JA_BLOW seconds.
 * Each ratio starts from JA_PRIOR seconds of evidence at a prior ratio:
 * 1 per level; and by size, 1 up to band JA_BFULL, then JA_BDECAY of
 * the ratio in use for the band below, so that what is learnt of small
 * nodes carries up to the large ones. The first of those are chosen
 * with no evidence, yet cost the most; and recursing where walking was
 * cheaper costs little, since each child chooses again and may walk,
 * while walking where recursing was cheaper can cost far more (D(64,3)
 * -j4 -x1e15: 29s walking at level 1, 0.1s recursing).
 * Below one fixed square the trees are shallow, and the estimate of
 * recursing is close for all but the few largest nodes (D(18,5) -k1e6
 * -x1e22: actual/estimated 0.82-1.01 for nodes costing up to 1s to
 * walk, 0.03-0.3 at the root of a batch). There the prior does not
 * decay, since an optimistic one opens loops of a million primes to
 * save a walk of a fraction of a second.
 * A loop allocating p^{z-1} where t = 2z^2 is left (see can_flip()) is
 * estimated like any other: a flip below it costs little, and most of
 * its children go on elsewhere. But it is learnt apart, since its ratio
 * can differ by far from the others' (D(162,3) -x1e14: 10x theirs at
 * nodes costing 0.1-1s to walk). Its bands with no evidence start from
 * the ratio in use for recursing in the same band.
 * Likewise a loop that leaves t = 2 at its position, or a higher power
 * of 2: the estimate is furthest out where children can still recurse
 * at the position, and those can at most walk_1_set() or walk there.
 * Learnt apart, they took 5% less counted cost and CPU time over 28
 * runs (D(144,3) -x1e15 16%, D(100,4) -x1e18 10-21%, D(162,3) -x1e14
 * 12%); nothing was slower beyond noise.
 * The -ja1 gate learns nothing, and scales its estimate of recursing
 * by GR_RSCALE throughout (GQ_RSCALE below one fixed square).
 */
#define JA_PRIOR 1e-3
#define JA_WALK 0
#define JA_W1 1
#define JA_QWALK 2      /* walking below one fixed square */
#define JA_LPARTS 3     /* the parts learnt by level come first */
#define JA_RECURSE 3
#define JA_SQUARE 4
#define JA_QREC 5       /* recursing below one fixed square */
#define JA_PQSQ 6       /* recursing where the children can flip */
#define JA_TWO 7        /* recursing to leave t = 2 */
#define JA_POW2 8       /* recursing to leave a higher power of 2 */
#define JA_PARTS 9
static const char ja_tag[JA_PARTS - JA_LPARTS + 1] = "rsfpab";
#define JA_NB 24
#define JA_BLOW (-36)
#define JA_BFULL 7
#define JA_BDECAY 0.4
#define JA_QDECAY 1.0   /* likewise, for recursing below one fixed square */
static double ja_A[GR_MAXL][JA_LPARTS], ja_E[GR_MAXL][JA_LPARTS];
static double ja_SA[JA_NB][JA_PARTS - JA_LPARTS];
static double ja_SE[JA_NB][JA_PARTS - JA_LPARTS];
/* the ratios in use by size, and whether they need recalculating */
static double ja_SR[JA_NB][JA_PARTS - JA_LPARTS];
static bool ja_stale = 1;
/* the ratios in use at the node being costed, for walk_1_set() and by
 * part for recursing
 */
static double ja_r1 = 1, ja_rx[JA_PARTS - JA_LPARTS];
/* The raw estimate and part for each x, of the last position costed and
 * of the best so far.
 */
static uint ja_nd = 0;
static double *ja_cx, *ja_bx;
static unsigned char *ja_cp, *ja_bp;

/* the ratio for walking or walk_1_set() at level L */
static inline double ja_ratio(uint L, uint part) {
    if (L >= GR_MAXL)
        return 1;
    return (ja_A[L][part] + JA_PRIOR) / (ja_E[L][part] + JA_PRIOR);
}

/* the band of a node estimated to cost w to walk */
static inline uint ja_band(double w) {
    int b = (ilogb(w) - JA_BLOW) / 3;
    return (b < 0) ? 0 : (b >= JA_NB) ? JA_NB - 1 : b;
}

/* The ratio for recursing (a part from JA_RECURSE) from a node
 * estimated to cost w to walk.
 */
static double ja_rsize(uint part, double w) {
    if (ja_stale) {
        /* JA_RECURSE first, since the parts from JA_PQSQ start from it */
        for (uint s = 0; s < JA_PARTS - JA_LPARTS; ++s)
            for (uint b = 0; b < JA_NB; ++b) {
                double r0 = (s >= JA_PQSQ - JA_LPARTS)
                        ? ja_SR[b][JA_RECURSE - JA_LPARTS]
                        : (b <= JA_BFULL) ? 1 : ja_SR[b - 1][s]
                        * ((s == JA_QREC - JA_LPARTS) ? JA_QDECAY : JA_BDECAY);
                ja_SR[b][s] = (ja_SA[b][s] + JA_PRIOR * r0)
                        / (ja_SE[b][s] + JA_PRIOR);
            }
        ja_stale = 0;
    }
    return ja_SR[ja_band(w)][part - JA_LPARTS];
}

/* the part for recursing over p^{x-1} at a position with t left */
static inline uint ja_rpart(uint t, uint x) {
    if (t == 2 * x * x && can_flip(x))
        return JA_PQSQ;
    if (t / x == 2)
        return JA_TWO;
    if (ispow2_u64(t / x))
        return JA_POW2;
    return (((t / x) & 1) && !(t & 1)) ? JA_SQUARE : JA_RECURSE;
}

/* Learn from a choice at level L, at a node estimated to cost w to
 * walk, of a part estimated to cost est that cost dt.
 */
static inline void ja_learn(
    uint L, uint part, double w, double est, double dt
) {
    if (est <= 0)
        return;
    if (part >= JA_LPARTS) {
        uint b = ja_band(w);
        ja_SA[b][part - JA_LPARTS] += dt;
        ja_SE[b][part - JA_LPARTS] += est;
        ja_stale = 1;
    } else if (L < GR_MAXL) {
        ja_A[L][part] += dt;
        ja_E[L][part] += est;
    }
}

/* The 316 log line: what -ja has learnt, written before each 305 or 315
 * line, so that a run recovered from that line carries on from it
 * rather than learning afresh:
 *   316 <counted> <walks> [<level>:<t>,<i>,<n>,<A>,<E>,<A>,<E>,<A>,<E>]
 *       ... [q<level>:<t>,<i>,<n>] ... [r<e>:<A>,<E>] ... [s<e>:<A>,<E>]
 *       ... [f<e>:<A>,<E>] ... [p<e>:<A>,<E>] ... [a<e>:<A>,<E>]
 *       ... [b<e>:<A>,<E>] ... [k<id>:<B>,<W>,<K>[/<W>^<e>...]]
 * with the cost counted so far (see cc_work()) and the walks seen by
 * the sampler; then for each level with anything learnt, the cost,
 * iterations and number of the walks sampled for the gate (gr_t[],
 * gr_i[], gr_n[]), and the actual and estimated cost of the walks, of
 * the walk_1_set() calls, and of the walks below one fixed square that
 * -ja2 chose (ja_A[], ja_E[]); then for each level the cost, roots and
 * number of the walks sampled below one fixed square (gq_t[], gq_i[],
 * gq_n[]); then for each band of node size with anything learnt, of
 * nodes costing from 2^e seconds to walk, the actual and estimated
 * cost of recursing (r), of recursing where a square is left (s), of
 * recursing below one fixed square (f), of recursing where the children
 * can flip (p), and of recursing to leave t = 2 (a) or a higher power
 * of 2 (b) (ja_SA[], ja_SE[]); then under -ka, what was chosen for the
 * current batch (see kern_save()).
 * Costs are in seconds, with digits enough to restore each exactly.
 * What was being measured as the line was written is not recorded: the
 * recovered run learns nothing from the walk it resumes, nor from the
 * positions already chosen on the path to it.
 */
void ja_save(FILE *fp) {
    fprintf(fp, "316 %.17g %u", cc.on ? cc_work() : 0.0, gr_ctr);
    for (uint L = 0; L < GR_MAXL; ++L) {
        bool any = (gr_n[L] != 0);
        for (uint part = 0; part < JA_LPARTS; ++part)
            if (ja_A[L][part] != 0 || ja_E[L][part] != 0)
                any = 1;
        if (!any)
            continue;
        fprintf(fp, " %u:%.17g,%.17g,%u", L, gr_t[L], gr_i[L], gr_n[L]);
        for (uint part = 0; part < JA_LPARTS; ++part)
            fprintf(fp, ",%.17g,%.17g", ja_A[L][part], ja_E[L][part]);
    }
    for (uint L = 0; L < GR_MAXL; ++L)
        if (gq_n[L])
            fprintf(fp, " q%u:%.17g,%.17g,%u", L, gq_t[L], gq_i[L], gq_n[L]);
    for (uint s = 0; s < JA_PARTS - JA_LPARTS; ++s)
        for (uint b = 0; b < JA_NB; ++b)
            if (ja_SA[b][s] != 0 || ja_SE[b][s] != 0)
                fprintf(fp, " %c%d:%.17g,%.17g", ja_tag[s],
                        JA_BLOW + 3 * (int)b, ja_SA[b][s], ja_SE[b][s]);
    kern_save(fp);
    fprintf(fp, "\n");
}

/* restore what a 316 line records, given what follows its code */
void ja_restore(char *s) {
    char *line = s;
    double counted;
    int off = 0;
    if (sscanf(s, "%lf %u%n", &counted, &gr_ctr, &off) != 2 || off == 0)
        fail("518 could not parse learnt costs: '%s'", line);
    cc.base = counted;
    s += off;
    while (s[0] == ' ' && isdigit(s[1])) {
        uint L;
        off = 0;
        if (sscanf(s, " %u:%n", &L, &off) != 1 || off == 0 || L >= GR_MAXL)
            fail("518 could not parse learnt costs: '%s'", line);
        s += off;
        off = 0;
        if (sscanf(s, "%lf,%lf,%u%n", &gr_t[L], &gr_i[L], &gr_n[L], &off)
                != 3 || off == 0)
            fail("518 could not parse learnt costs: '%s'", line);
        s += off;
        /* a line written before JA_QWALK has fewer parts */
        for (uint part = 0; part < JA_LPARTS && s[0] == ','; ++part) {
            off = 0;
            if (sscanf(s, ",%lf,%lf%n", &ja_A[L][part], &ja_E[L][part], &off)
                    != 2 || off == 0)
                fail("518 could not parse learnt costs: '%s'", line);
            s += off;
        }
    }
    while (s[0] == ' ' && s[1] == 'q') {
        uint L;
        off = 0;
        if (sscanf(s + 2, "%u:%n", &L, &off) != 1 || off == 0 || L >= GR_MAXL)
            fail("518 could not parse learnt costs: '%s'", line);
        s += 2 + off;
        off = 0;
        if (sscanf(s, "%lf,%lf,%u%n", &gq_t[L], &gq_i[L], &gq_n[L], &off)
                != 3 || off == 0)
            fail("518 could not parse learnt costs: '%s'", line);
        s += off;
    }
    while (s[0] == ' ' && s[1] && strchr(ja_tag, s[1])) {
        uint part = strchr(ja_tag, s[1]) - ja_tag;
        int e, b;
        double A, E;
        off = 0;
        if (sscanf(s + 2, "%d:%lf,%lf%n", &e, &A, &E, &off) != 3 || off == 0)
            fail("518 could not parse learnt costs: '%s'", line);
        b = (e - JA_BLOW) / 3;
        if (e < JA_BLOW || (e - JA_BLOW) % 3 != 0 || b >= JA_NB)
            fail("518 could not parse learnt costs: '%s'", line);
        ja_SA[b][part] = A;
        ja_SE[b][part] = E;
        s += 2 + off;
    }
    ja_stale = 1;
    s = kern_restore(s);
    if (!s || (s[0] != 0 && s[0] != '\n' && s[0] != '\r'))
        fail("518 could not parse learnt costs: '%s'", line);
}

/* the walk chosen at lp is done: learn from its cost */
void ja_learnt(t_act *lp) {
    ja_learn(lp->level - 1, lp->ja_wp, lp->ja_ew, lp->ja_ew,
            gr_clock() - lp->ja_t0);
    lp->ja_t0 = 0;
}

/* the current x of the position chosen at lp is done: learn from it */
void ja_learnx(t_act *lp) {
    uint di = lp->di;
    if (di < ja_nd) {
        double dt = gr_clock() - lp->ja_xt0;
        ja_learn(lp->level - 1, lp->ja_xp[di], lp->ja_w, lp->ja_ex[di], dt);
#ifdef VERBOSE
        /* K <id> <part> <vi> <t> <x> <estimate> <actual>, in us */
        if (VB(VB_STRAT) && lp->ja_ex[di] > 0)
            fprintf(gs_file(), "K %lu %u %u %u %u %.4g %.4g\n", lp->ja_id,
                    lp->ja_xp[di], lp->vi, lp->ti,
                    divisors[lp->ti].div[di], lp->ja_ex[di] * 1e6, dt * 1e6);
#endif
    }
}

#ifdef VERBOSE
/* -dJ: the position the first choice by cost must make, -1 to walk */
int ja_force = -2;
/* -dJs<tol>: among positions estimated within tol of the best, choose by
 * shape (see ja_skey()), to measure what that would gain
 */
double ja_stol = 0;
/* -dJb: -dJs may choose positions outside the model too */
bool ja_sblind = 0;
static double *ja_tv = NULL;

/* The shape of the tau left at v_i, for -dJs: first the larger odd
 * part, then the fewer factors of 2.
 */
static double ja_skey(uint vi) {
    uint t = value[vi].alloc[cur_vlevel[vi] - 1].t;
    uint v2 = __builtin_ctz(t);
    return (double)(t >> v2) * 1e3 - v2;
}
static ulong ja_ids = 0;

/* Q <id> <actual>: the choice made at lp is done, what it cost in all */
void ja_vb_close(t_act *lp) {
    fprintf(gs_file(), "Q %lu %.4g\n", lp->ja_id,
            (gr_clock() - lp->ja_tc) * 1e6);
    lp->ja_vb = 0;
}
#endif

/* The act at lp is done, as unwinding passes it: learn from what was
 * chosen there by cost.
 */
void ja_unwind(t_act *lp) {
#ifdef VERBOSE
    if (lp->ja_vb)
        ja_vb_close(lp);
#endif
    if (lp->ja_t0 > 0)
        ja_learnt(lp);
    if (lp->ja_on) {
        ja_learnx(lp);
        lp->ja_on = 0;
    }
}

/* True if a loop of allocations at v_i can be costed below one fixed
 * square: at any position but the square, and at the square itself
 * under -k, where it is open (see kern_sq_open()).
 * This was first only at a position -k applies to, since elsewhere a
 * child could go on to walk_1_set() over every prime at the square once
 * its tau was an odd prime, which the gate never sees: D(6,4) -X -x1e13
 * ran for over 20s that way, not 0.1s. Under -ja nothing is allocated at
 * such a square now (see dis_pos()), and that run takes 0.05s. A child
 * may still allocate at a square with composite tau, which the gate also
 * does not see, but there each power leaves the square a smaller root to
 * walk, and p^{t-1} has a small range. A child left with a second square
 * (a Pell equation), or that flips, is costed as a plain walk, which
 * overestimates it, so there the gate errs towards walking, as the gain
 * did. With the gain, D(36,5) b36 to 1e20 walked whole in 54s, where one
 * loop of q^2 at its position of tau 36, each child walked, takes 6.7s.
 */
static inline bool gq_costable(uint vi) {
    return vi != sq0 || kern_batch();
}

/* -ja2: the corrected estimate c of recursing over every prime in
 * [p, cap] below lv, but never less than the cost of trying each of
 * them (see gr_own()). The ratio learnt for large nodes can be tiny
 * (below 1e-20 on D(1176,3)), and scaled by it alone the loop's own cost
 * vanished, so that the choice between positions rested on noise: a q^2
 * loop over 1e9 primes was costed at under 1us and chosen, taking over
 * 1000s.
 */
static inline double ja_floored(
    double c, t_node *lv, ulong p, ulong cap, uint x
) {
    double fl = gr_own(lv, p, cap, x);
    return (c < fl) ? fl : c;
}

#define JA_MIN_WALK 100e-6  /* least cost of walking, to choose by cost */
/* -ja2: the estimated cost of choosing position vi at the node at
 * prev_node, recursing over every x of t_i with every resulting case
 * walked, as for the -ja1 gate, corrected by the ratios learnt. Returns
 * HUGE_VAL if some x would walk the node (so walking it now is cheaper),
 * or stops early once past bound; sets *blind if some x is outside the
 * model (where the loop above may flip), when the result is meaningless.
 */
static double ja_cost(
    t_node *prev_node, t_act *cur_act, uint vi, double bound,
    bool *blind
) {
    t_allocation *ap = &value[vi].alloc[cur_vlevel[vi] - 1];
    uint ti = ap->t;
    t_divisors *dp = &divisors[ti];
    double total = 0;
    *blind = 0;
    /* all, since the level's x index can pass the last x of this t */
    memset(ja_cx, 0, ja_nd * sizeof(double));
    for (uint di = 0; di < dp->highdiv; ++di) {
        uint x = dp->div[di];
        uint nextt = ti / x;
        if (done_in_reverse(vi, x, nextt))
            continue;
        ulong p = start_p(vi, x);
        ulong limp = limit_p(cur_act, vi, x, nextt);
        e_xr xr = classify_x(prev_node, vi, x, p, limp);
        /* the range as the loop will try it */
        if (xr == XR_WALK1 || xr == XR_RANGE)
            p = cost_start(prev_node, p);
        switch (xr) {
          case XR_WALK:
            return HUGE_VAL;
          case XR_SKIP:
            continue;
          case XR_FLIP:
            *blind = 1;
            return 0;
          case XR_WALK1: {
            /* not at a position that -k applies to, so not costed */
            if (prev_node->have_square) {
                *blind = 1;
                return 0;
            }
            /* About 1 in m of the primes pass the check mod
             * m = TYPE_MULT(i).aq / q_i to reach the tests.
             */
            double m = TYPE_MULT(vi) * mpz_get_d(prev_node->aq)
                    / mpz_get_d(ap->q);
            double c1 = ja_w1call + (gr_li(limp) - gr_li(p) + 1)
                    * (ja_w1s + (ja_w1c + JA_W1T) / (m < 1 ? 1 : m));
            ja_cx[di] = c1;
            ja_cp[di] = JA_W1;
            total += c1 * ja_r1;
            break;
          }
          case XR_RANGE: {
            ulong cap = (limp_cap && limp_cap < limp) ? limp_cap : limp;
            if (prev_node->have_square) {
                if (!gq_costable(vi)) {
                    *blind = 1;
                    return 0;
                }
                if (cap > p) {
                    double cr = gq_recurse(prev_node, vi, p, cap, x);
                    ja_cx[di] = cr;
                    ja_cp[di] = JA_QREC;
                    total += cr * ja_rx[JA_QREC - JA_LPARTS];
                }
                break;
            }
            /* Leaving a square, the children are costed as if they did
             * not, which overestimates them, and likewise where they can
             * flip; learning corrects each by a ratio of its own, as it
             * does by what the loop leaves at the position (see
             * ja_rpart()).
             */
            uint part = ja_rpart(ti, x);
            if (cap > p) {
                double cr = gr_recurse(prev_node, p, cap, x);
                double r = ja_rx[part - JA_LPARTS];
                ja_cx[di] = cr;
                ja_cp[di] = part;
                total += ja_floored(cr * r, prev_node, p, cap, x);
            }
            break;
          }
        }
        if (total >= bound)
            return total;
    }
    return total;
}

#ifdef VERBOSE
/* -dJe<us>: at nodes estimated to cost at least <us> to walk, a second
 * estimate of each position costed, in an E record, to see whether
 * looking a level deeper orders the positions as they really cost.
 * Each loop is costed from sampled children, each applied for real then
 * costed as the cheaper of walking it and the best of its positions by
 * the one-level estimate, all uncorrected by learning. The search is
 * unchanged: what the samples count is not kept.
 */
double ja_e2min = 0;
#define JA_E2PTS 8      /* points sampled in a loop */
#define JA_E2RUN 4      /* consecutive primes sampled at each */
static double *ja_e2x = NULL;
static unsigned char *ja_e2p = NULL;

/* the child just applied at cl: the cheaper of walking it and the best
 * of its positions
 */
static double ja_e2child(t_node *cl) {
    t_act *nl = &acts[cl->level + 1];
    if (cl->have_square)
        return gq_wcost(cl);
    double best = gr_wcost(cl);
    for (uint vi = 0; vi < k; ++vi) {
        /* only where a strategy could choose it */
        if (dis_at(cl, vi))
            continue;
        bool blind;
        double T = ja_cost(cl, nl, vi, best, &blind);
        if (!blind && T < best)
            best = T;
    }
    return best;
}

/* the child for prime q of a loop over p^{x-1} at v_i below pl, applied
 * at cl and costed, or 0 if it is rejected
 */
static double ja_e2one(t_node *pl, t_node *cl, uint vi, ulong q, uint x) {
    t_cc save = cc;
    double c = 0;
    if (apply_single(pl, cl, vi, q, x)) {
        c = ja_e2child(cl);
        --cur_vlevel[vi];
    }
    cc = save;
    return c;
}

/* the loop over p^{x-1} at v_i for the primes after p up to cap, below
 * pl; *n counts the children costed
 */
static double ja_e2loop(
    t_node *pl, t_act *ca, uint vi, uint x, ulong p, ulong cap, uint *n
) {
    t_node *cl = &nodes[ca->level];
    double total = gr_ploop(pl, p, cap, x);
    if (gr_li(cap) - gr_li(p) <= JA_E2PTS * JA_E2RUN) {
        for (ulong q = next_prime(p); q <= cap; q = next_prime(q)) {
            if (known_prime(pl, q))
                continue;
            total += ja_e2one(pl, cl, vi, q, x);
            ++*n;
        }
        return total;
    }
    double a = p + 1, b = cap, qs[JA_E2PTS], ms[JA_E2PTS];
    for (uint j = 0; j < JA_E2PTS; ++j) {
        double q0 = a * pow(b / a, (double)j / (JA_E2PTS - 1));
        ulong q = sample_start(pl, p, q0, cap, JA_E2RUN);
        double sum = 0;
        uint m = 0;
        while (m < JA_E2RUN) {
            q = next_prime(q);
            if (q > cap)
                break;
            if (known_prime(pl, q))
                continue;
            sum += ja_e2one(pl, cl, vi, q, x);
            ++m;
            ++*n;
        }
        qs[j] = q0;
        ms[j] = m ? sum / m : 0;
    }
    for (uint j = 0; j + 1 < JA_E2PTS; ++j)
        total += gr_seg(qs[j], qs[j + 1], ms[j], ms[j + 1]);
    return total;
}

/* The second estimate of choosing v_i at the node at pl, cl being the
 * level that would allocate there, given its one-level estimates by x
 * in ja_cx[] (as ja_cost() leaves them, and restored on return). Returns
 * HUGE_VAL if some x would walk the node, -1 if it is outside the model;
 * *n counts the children costed.
 */
static double ja_cost2(t_node *pl, t_act *cl, uint vi, uint *n) {
    t_allocation *ap = &value[vi].alloc[cur_vlevel[vi] - 1];
    uint ti = ap->t;
    t_divisors *dp = &divisors[ti];
    double total = 0;
    if (!ja_e2x) {
        ja_e2x = malloc(ja_nd * sizeof(double));
        ja_e2p = malloc(ja_nd);
    }
    memcpy(ja_e2x, ja_cx, ja_nd * sizeof(double));
    memcpy(ja_e2p, ja_cp, ja_nd);
    double r1 = ja_r1, rx[JA_PARTS - JA_LPARTS];
    memcpy(rx, ja_rx, sizeof(rx));
    ja_r1 = 1;
    for (uint s = 0; s < JA_PARTS - JA_LPARTS; ++s)
        ja_rx[s] = 1;
    *n = 0;
    for (uint di = 0; di < dp->highdiv; ++di) {
        uint x = dp->div[di];
        uint nextt = ti / x;
        if (done_in_reverse(vi, x, nextt))
            continue;
        ulong p = start_p(vi, x);
        ulong limp = limit_p(cl, vi, x, nextt);
        e_xr xr = classify_x(pl, vi, x, p, limp);
        if (xr == XR_SKIP)
            continue;
        if (xr == XR_WALK) {
            total = HUGE_VAL;
            break;
        }
        if (xr == XR_FLIP || pl->have_square) {
            total = -1;
            break;
        }
        if (xr == XR_WALK1) {
            total += ja_e2x[di];
            continue;
        }
        ulong cap = (limp_cap && limp_cap < limp) ? limp_cap : limp;
        p = cost_start(pl, p);
        if (cap > p)
            total += ja_e2loop(pl, cl, vi, x, p, cap, n);
    }
    ja_r1 = r1;
    memcpy(ja_rx, rx, sizeof(rx));
    memcpy(ja_cx, ja_e2x, ja_nd * sizeof(double));
    memcpy(ja_cp, ja_e2p, ja_nd);
    return total;
}

/* -dJe: the E record of v_i, at the node at pl */
static void ja_e2rec(
    t_node *pl, t_act *cl, ulong id, uint vi, uint ti, bool blind
) {
    uint n = 0;
    double T2 = blind ? -1 : ja_cost2(pl, cl, vi, &n);
    /* E <id> <vi> <t> <estimate> <children>, in us */
    fprintf(gs_file(), "E %lu %u %u %.4g %u\n", id, vi, ti,
            T2 < 0 ? -1.0 : T2 * 1e6, n);
}
#endif

/* keep the estimates by x of the last position costed as the best */
static inline void ja_swap(void) {
    double *x = ja_cx;
    ja_cx = ja_bx;
    ja_bx = x;
    unsigned char *p = ja_cp;
    ja_cp = ja_bp;
    ja_bp = p;
}

/* true if positions vi and vj are alike below lp, so cost the same */
static inline bool ja_alike(t_node *lp, uint vi, uint vj) {
    t_allocation *ai = &value[vi].alloc[cur_vlevel[vi] - 1];
    t_allocation *aj = &value[vj].alloc[cur_vlevel[vj] - 1];
    return ai->t == aj->t && ai->p == aj->p && ai->x == aj->x
            && mpz_cmp(ai->q, aj->q) == 0 && prev_x(vi) == prev_x(vj)
            && cost_start(lp, maxforce[vi]) == cost_start(lp, maxforce[vj]);
}

/* -ja2: given the strategy's choice sv of position at the node at
 * prev_node, return the position to choose by estimated cost, or
 * BV_WALK to walk the node now. Walking costs W whichever position is
 * chosen, and recursing over some x then walking is never cheaper, so
 * the choice is between walking and recursing over every x of some
 * position: W is a bound any position must beat. On equal cost, the
 * least position is chosen. Positions the model cannot cost stay
 * unchosen, unless the strategy chose one, when its choice stands.
 * Where walking would cost less than JA_MIN_WALK the strategy's choice
 * stands too, and nothing is learnt: weighing a position costs about
 * 1us (an integer root and a sum over primes for each x), and below
 * there the choice saves less than that.
 * With just -dv8 (and -ja1), it reports the choice without making it.
 */
uint ja_choose(t_node *prev_node, t_act *cur_act, uint sv) {
    uint L = prev_node->level;
    if (!ja_nd) {
        ja_nd = divisors[n].alldiv;
        ja_cx = malloc(ja_nd * sizeof(double));
        ja_bx = malloc(ja_nd * sizeof(double));
        ja_cp = malloc(ja_nd);
        ja_bp = malloc(ja_nd);
    }
    bool fsq = (prev_node->have_square != 0);
    double W0 = fsq ? gq_wcost(prev_node) : gr_wcost(prev_node);
    double W = W0 * ja_ratio(L, fsq ? JA_QWALK : JA_WALK);
#ifdef VERBOSE
    /* -dv64: an id for the records of this choice */
    ulong id = VB(VB_STRAT) ? ++ja_ids : 0;
    /* under -dJ the first choice is made whatever it would cost */
    bool force = (ja_force != -2);
#else
    bool force = 0;
#endif
    /* not worth choosing: leave it to the strategy and the gate */
    if (W < JA_MIN_WALK && auto_level >= 2 && !force)
        return sv;
    for (uint part = JA_LPARTS; part < JA_PARTS; ++part)
        ja_rx[part - JA_LPARTS] = ja_rsize(part, W0);
    ja_r1 = ja_ratio(L, JA_W1);
#ifdef VERBOSE
    if (!ja_tv)
        ja_tv = malloc(k * sizeof(double));
    for (uint vi = 0; vi < k; ++vi)
        ja_tv[vi] = -1;
#endif
    bool blind, sblind, pick_blind = 0;
    double sT = ja_cost(prev_node, cur_act, sv, HUGE_VAL, &sblind);
#ifdef VERBOSE
    ja_tv[sv] = sblind ? -3 : sT;
    bool e2 = id && ja_e2min > 0 && W * 1e6 >= ja_e2min;
    if (e2)
        ja_e2rec(prev_node, cur_act, id, sv,
                value[sv].alloc[cur_vlevel[sv] - 1].t, sblind);
#endif
    uint best = sv, nblind = 0, neval = 1;
    double bT = sT;
    ja_swap();
#ifdef VERBOSE
    /* Z <id> <vi> <t> <estimate>: each position costed, in us, with -1
     * if outside the model, -2 if alike to one already costed
     */
    if (id)
        fprintf(gs_file(), "Z %lu %u %u %.4g\n", id, sv,
                value[sv].alloc[cur_vlevel[sv] - 1].t,
                sblind ? -1.0 : sT * 1e6);
#endif
    if (sblind)
        goto done;
    if (W <= bT) {
        best = BV_WALK;
        bT = W;
    }
    for (uint vi = 0; vi < k; ++vi) {
        if (vi == sv)
            continue;
        /* only where a strategy could choose it */
        if (dis_at(prev_node, vi))
            continue;
#ifdef VERBOSE
        uint ti = value[vi].alloc[cur_vlevel[vi] - 1].t;
#endif
        /* A position alike to one before it (or to the strategy's
         * choice) cannot improve on it.
         */
        bool seen = ja_alike(prev_node, vi, sv);
        for (uint vj = 0; !seen && vj < vi; ++vj)
            if (ja_alike(prev_node, vi, vj))
                seen = 1;
        if (seen) {
#ifdef VERBOSE
            if (id)
                fprintf(gs_file(), "Z %lu %u %u -2\n", id, vi, ti);
#endif
            continue;
        }
        ++neval;
#ifdef VERBOSE
        /* Costed in full for the record: past bT it is not chosen
         * either way.
         */
        double T = ja_cost(prev_node, cur_act, vi,
                (id || ja_stol > 0) ? HUGE_VAL : bT, &blind);
        ja_tv[vi] = blind ? -3 : T;
        if (e2)
            ja_e2rec(prev_node, cur_act, id, vi, ti, blind);
        if (id)
            fprintf(gs_file(), "Z %lu %u %u %.4g\n", id, vi, ti,
                    blind ? -1.0 : T * 1e6);
#else
        double T = ja_cost(prev_node, cur_act, vi, bT, &blind);
#endif
        if (blind) {
            ++nblind;
            continue;
        }
        if (T < bT || (T == bT && best < BV_SPECIAL && vi < best)) {
            best = vi;
            bT = T;
            ja_swap();
        }
    }
#ifdef VERBOSE
    if (ja_stol > 0 && best < BV_SPECIAL) {
        uint pick = best;
        for (uint vi = 0; vi < k; ++vi)
            if (((ja_tv[vi] >= 0 && ja_tv[vi] <= bT * (1 + ja_stol))
                        || (ja_sblind && ja_tv[vi] == -3))
                    && ja_skey(vi) > ja_skey(pick))
                pick = vi;
        if (pick != best) {
            pick_blind = (ja_tv[pick] == -3);
            /* its estimates by x, for learning */
            if (!pick_blind) {
                ja_cost(prev_node, cur_act, pick, HUGE_VAL, &blind);
                ja_swap();
            }
            best = pick;
        }
    }
#endif
  done:
#ifdef VERBOSE
    if (force) {
        if (ja_force < 0)
            best = BV_WALK;
        else {
            uint vf = (uint)ja_force;
            if (vf >= k || dis_at(prev_node, vf))
                fail("-dJ%u: nothing may be allocated at v_%u", vf, vf);
            /* its estimates by x, for learning */
            ja_cost(prev_node, cur_act, vf, HUGE_VAL, &blind);
            ja_swap();
            best = vf;
        }
        ja_force = -2;
    }
#endif
    /* time what was chosen by cost: a walk whole, a position by x */
    if (auto_level >= 2 && !sblind && !pick_blind) {
        if (best == BV_WALK) {
            cur_act->ja_ew = W0;
            cur_act->ja_wp = fsq ? JA_QWALK : JA_WALK;
            cur_act->ja_t0 = gr_clock();
        } else {
            if (!cur_act->ja_ex) {
                cur_act->ja_ex = malloc(ja_nd * sizeof(double));
                cur_act->ja_xp = malloc(ja_nd);
            }
            memcpy(cur_act->ja_ex, ja_bx, ja_nd * sizeof(double));
            memcpy(cur_act->ja_xp, ja_bp, ja_nd);
            cur_act->ja_w = W0;
            cur_act->ja_on = 1;
        }
    }
#ifdef VERBOSE
    if (VB(VB_CHOICE))
        fprintf(gs_file(), "J %u %u %.4g %u %.4g %d %.4g %u %u %u\n",
                L, strategy, W * 1e6, sv, sblind ? -1.0
                : sT * 1e6, best < BV_SPECIAL ? (int)best : -1, bT * 1e6,
                neval, nblind, auto_level);
    /* Y <id> <level> <walk estimate> <chosen> <squares> <pattern> */
    if (id) {
        fprintf(gs_file(), "Y %lu %u %.4g %d %u %s\n", id, L, W * 1e6,
                best < BV_SPECIAL ? (int)best : -1, prev_node->have_square,
                ja_pattern(prev_node));
        cur_act->ja_id = id;
        cur_act->ja_tc = gr_clock();
        cur_act->ja_vb = 1;
    }
#endif
    return (auto_level >= 2) ? best : sv;
}

/* -Whp: the threshold W at which to sweep the node at prev_node above,
 * capping p^{x-1} at W, for the loop to go on over [p, W], if that is
 * estimated cheaper than either walking the node or recursing over all
 * of [p, cap]; else 0.
 * A swept prime costs as one of the loop (since walk_midp() rejects in
 * single limbs as the loop does) and its child walks, so over (W, cap]
 * the sweep differs from recursing by (1 - rr) for the walks of the near
 * children, against ja_node for every child, and pays ja_wset for the
 * sweep. Near children are not swept: what recursing below them saves
 * is known only through the scale, so W is at least q1, beyond which
 * every child is far, and then q1 itself saves most.
 */
ulong ja_wsweep(t_node *prev_node, t_act *cur_act, ulong p, ulong cap) {
    if (ja_wh < 2 || prev_node->have_square)
        return 0;
    uint x = divisors[cur_act->ti].div[cur_act->di];
    double a = cost_start(prev_node, p), b = cap;
    if (a < 2)
        a = 2;
    double w = pow(gr_iters(prev_node), 1.0 / (x - 1));
    if (w < a)
        w = a;
    if (b <= w)
        return 0;
    double rr = GR_RSCALE;
    t_grkids c = gr_kids(prev_node, w, b, x);
    double save = c.n * ja_node - (1 - rr) * c.near - ja_wset;
    if (save <= 0)
        return 0;
    /* the sweep must beat the better of walking and recursing */
    double r = gr_reprice(prev_node, a, b, x, rr);
    double w0 = gr_wcost(prev_node);
    if (w0 < r && r - save >= w0)
        return 0;
    ++ja_nsweep;
    return (ulong)w;
}

/* The gate under -ja: true if prev_node should be walked, rather than
 * recursed into by allocating p^{x-1} at cur_act's v_i for each prime
 * after p up to cap, given do_walk as the gain heuristics decided it.
 */
bool ja_gate(
    t_node *prev_node, t_act *cur_act, ulong p, ulong cap, bool do_walk
) {
    uint ti = cur_act->ti;
    uint x = divisors[ti].div[cur_act->di];
    uint vi = cur_act->vi;

    /* -ja1, except with a square fixed at the square itself, which keeps
     * the gain outside -k (see gq_costable()).
     */
    if (!prev_node->have_square) {
        uint L = prev_node->level;
        uint part = ja_rpart(ti, x);
        /* under -ja2, as corrected by what it has learnt */
        double w0 = gr_wcost(prev_node);
        double rw = (auto_level >= 2) ? ja_ratio(L, JA_WALK) : 1;
        double rr = (auto_level >= 2) ? ja_rsize(part, w0) : GR_RSCALE;
        if (ja_wh) {
            ulong a = cost_start(prev_node, p);
            do_walk = (cap < a) ? 0
                    : w0 < gr_reprice(prev_node, a, cap, x, rr);
        } else
            do_walk = gr_walk(prev_node, cost_start(prev_node, p), cap, x,
                    w0, rw, rr);
    } else if (prev_node->have_square == 1 && gq_costable(vi)) {
        /* likewise below one fixed square */
        uint L = prev_node->level;
        double w0 = gq_wcost(prev_node);
        double rw = (auto_level >= 2) ? ja_ratio(L, JA_QWALK) : 1;
        double rr = (auto_level >= 2) ? ja_rsize(JA_QREC, w0) : GQ_RSCALE;
        do_walk = gq_walk(prev_node, vi, cost_start(prev_node, p), cap, x,
                w0, rw, rr);
    }
    return do_walk;
}
