"""Second set of text blocks: sensitivity rows and their description, time since the onset visit, held-out checks for total
gray matter, Remark S4, Discussion and other main-text sentences. Run after gen_text.py (uses its numbers)."""
import pandas as pd, numpy as np, os, math, runpy
BASE = os.path.dirname(os.path.abspath(__file__)) + '/'; OUT = BASE + 'compare_out/text/'
g = runpy.run_path(BASE + 'make_appendix_text.py')          # reuse the helpers and numbers
m, ci, t, tci, pct, r3, out, N = g['m'], g['ci'], g['t'], g['tci'], g['pct'], g['r3'], g['out'], g['N']
Rp, fracword, pmeans, pcov, att, s5, h5, sd_lat, g3 = g['Rp'], g['fracword'], g['pmeans'], g['pcov'], g['att'], g['s5'], g['h5'], g['sd_lat'], g['g3']
C = BASE + 'compare_out/'; R2 = BASE + 'res2/'
sens = pd.read_csv(C + 'sens_new.csv').set_index('label'); onset = pd.read_csv(C + 'onset_bins.csv').set_index('bin'); held = pd.read_csv(C + 'heldout.csv')
def A(label, method='gsc1', b='all'):
    a = pd.read_csv(R2 + label + '_att.csv'); a = a[(a.method == method) & (a.bin == b)]
    return a.iloc[0] if len(a) else None
N.append('---- second set ----')
# ---- sensitivity table rows ----
rows = open(C + 'tab_sens_new_rows.tex').read().rstrip('\n')
out('sens_rows', rows)
basis = ['k3_knots_eq', 'k3_q5', 'k3_q6', 'k3_q9', 'k3_fit25']; priors = ['k3_c10', 'k3_c100', 'k3_eta001', 'k3_eta1']; covc = ['k3_raceref', 'k3_racec', 'k3_baseage', 'k3_ctl_strict']; nus = ['k3_nu_onset', 'k3_nu_design']
have = lambda L: [x for x in L if x in sens.index]
prim = att['gsc_k3']; pw = prim.hi - prim.lo
be = sens.loc[have(basis), 'est']; pe = sens.loc[have(priors), 'est']; ce = sens.loc[have(covc), 'est']
allnew = sens.loc[have(basis + priors + covc)]
N.append(f"new rows (not nu): est range {allnew.est.min():.4f} {allnew.est.max():.4f}; all intervals exclude zero: {bool((allnew.hi < 0).all())}; missing rows: {[x for x in basis + priors + covc + nus if x not in sens.index]}")
N.append("prior rows max abs change from primary: %.4f" % (pe - prim.est).abs().max()); assert (pe - prim.est).abs().max() < 0.001
no, nd = sens.loc['k3_nu_onset'], sens.loc['k3_nu_design']
N.append(f"nu rows: onset {no.est:.4f} [{no.lo:.4f}, {no.hi:.4f}] width ratio {(no.hi - no.lo) / pw:.2f}; design {nd.est:.4f} [{nd.lo:.4f}, {nd.hi:.4f}] width ratio {(nd.hi - nd.lo) / pw:.2f}")
# knots of the q5 and q6 rows
import subprocess
kn = subprocess.run(['Rscript', '-e', 'for (l in c("k3_q5","k3_q6")) { r <- readRDS(file.path("' + R2 + '", paste0(l, ".rds"))); cat(paste(sprintf("%.1f", r$meta$rng_lo + r$knots * (r$meta$rng_hi - r$meta$rng_lo)), collapse=" "), "\\n") }'], capture_output=True, text=True).stdout.strip().split('\n')
k5 = kn[0].split(); k6 = kn[1].split()
knots_txt = f"{k5[0]} years and at {k6[0]} and {k6[1]} years"
N.append(f"knots q5 {k5} q6 {k6}")
ncf = int(sens.loc['k3_fit25', 'Nco']) - 513
S2 = f"""The rows under Basis, Priors, and Covariates and controls examine choices that sit close to the result. The post-treatment observations lie near the upper end of the age range and around the last knot, so we moved the knots to the quartiles of the age range, changed their number, and learned the components from untreated visits up to age 25, which makes ages 19 to 21 interior. In that row the treated participants and their 260 post-treatment observations are those of the primary analysis, the standardization is unchanged, and {ncf} participants whose analyzed visits are all after age 21 join the controls. With one and two interior knots, the implementation placed them at {knots_txt}; with five, we spaced them equally, because its rule would put the fifth outside the age range. The estimates in these rows were between {m(be.min())} and {m(be.max())}. Prior variances of 10 and 100 for the spline coefficients, and inverse-gamma parameters of 0.001 and 1, changed the estimate by less than 0.001. Making White the reference race category, giving race constant coefficients, adding baseline age with an age-varying coefficient, and excluding the 24 controls who reported heavy binge drinking at a visit without usable imaging gave estimates between {m(ce.min())} and {m(ce.max())}.

The last two rows let the prior mean of treated scores depend linearly on age at onset, or on age at onset, baseline age, and the number of pre-treatment visits, each standardized over the treated participants, with a flat prior on the coefficients (Remark~\\ref{{rem:common}}). The estimates, {m(no.est)} and {m(nd.est)}, were close to the primary estimate, but the intervals were {(no.hi - no.lo) / pw:.1f} and {(nd.hi - nd.lo) / pw:.1f} times as wide and included zero. With the pre-treatment data available here, the assumption that treated participants share a mean score therefore contributes much of the precision of the primary analysis."""
out('sens_text', S2)
S2a_old_note = "edit of the sentence on intervals in the sensitivity paragraph is fixed text (see edits list)"
# ---- time since the onset visit ----
o = lambda b: onset.loc[b]
O = f"""Indexed instead by time since the onset visit, the first analyzed visit at or after the first report, the estimate was {m(o('onset visit').est)} at that visit ({int(o('onset visit').n)} observations; 95\\% PI: {ci(o('onset visit').lo, o('onset visit').hi)}), {m(o('onset +1').est)} one year later ({int(o('onset +1').n)}; {ci(o('onset +1').lo, o('onset +1').hi)}), {m(o('onset +2').est)} two years later ({int(o('onset +2').n)}; {ci(o('onset +2').lo, o('onset +2').hi)}), and {m(o('onset +3').est)} three years later ({int(o('onset +3').n)}; {ci(o('onset +3').lo, o('onset +3').hi)}). Over the {int(o('after the onset visit').n)} observations after the onset visit, from {int(o('after the onset visit').units)} participants, it was {m(o('after the onset visit').est)} ({ci(o('after the onset visit').lo, o('after the onset visit').hi)}). The difference is therefore clearest at the visit of the first report, and these data give no evidence that it grows with time since onset. Weighting the 147 treated participants equally, rather than by their numbers of post-treatment visits, gave {m(o('all, unit-weighted').est)} ({ci(o('all, unit-weighted').lo, o('all, unit-weighted').hi)}). These estimates are from one chain, in which the ATT over all post-treatment observations was {m(o('all').est)}."""
out('onset_text', O)
# ---- total gray matter: held-out visits ----
gmp1, gmp0 = A('k3_gm_placebo', 'gsc1', 'placebo'), A('k3_gm_placebo', 'gsc0', 'placebo')
N.append(f"GM placebo k3: gsc1 {gmp1.est:.4f} [{gmp1.lo:.4f}, {gmp1.hi:.4f}] gsc0 {gmp0.est:.4f} [{gmp0.lo:.4f}, {gmp0.hi:.4f}] n {int(gmp1.n)}")
rgm = pd.read_csv(BASE + 'res_cmp/real_sri24_icv_brain_gm.csv')
dgm = rgm[(rgm.kind == 'placebo1') & (rgm.method == 'did') & (rgm.bin == 'all')].iloc[0]; dga = rgm[(rgm.kind == 'att') & (rgm.method == 'did') & (rgm.bin == 'all')].iloc[0]
N.append(f"GM DiD: att {dga.est:.4f} (se {dga.se:.4f}) placebo {dgm.est:.4f} (se {dgm.se:.4f})")
for l in ['k3_wm_placebo', 'k1_gm', 'k1_wm']:
    if os.path.exists(R2 + l + '_att.csv'):
        for meth in ('gsc1', 'gsc0'):
            x = A(l, meth, 'placebo' if 'placebo' in l else 'all'); N.append(f"{l} {meth}: {x.est:.4f} [{x.lo:.4f}, {x.hi:.4f}]")
GM = f"""For total gray-matter volume, however, the differences at the held-out last pre-treatment visits were also negative: {m(gmp1.est)} (95\\% PI: {ci(gmp1.lo, gmp1.hi)}), or {m(gmp0.est)} ({ci(gmp0.lo, gmp0.hi)}) with prior mean zero, and {m(dgm.est)} ({ci(dgm.est - 1.96 * dgm.se, dgm.est + 1.96 * dgm.se)}) under difference-in-differences (Appendix~E of the Supplementary Material). Total gray-matter volume may therefore already have been lower before the first report of heavy binge drinking, for example because of drinking below the threshold, and its estimate should be read with that in mind; superior frontal volume showed no such difference."""
out('main_gm', GM)
open(OUT + 'numbers.txt', 'w').write("\n".join(N) + "\n")
print("\n".join(N[N.index('---- second set ----'):]))
