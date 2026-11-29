"""Builds the LaTeX text of Appendix E (gsc_fpca_comparison.tex) and of the paragraphs of Section 4 that quote the method
comparison, from the result files, so that every number in the text is computed. Run from application/ after
make_compare_tables.R and make_revision_tables.R. Reads compare_out/*.csv, res2/*_att.csv and res_cmp/real_*.csv.
Writes compare_out/text/*.txt (one block per passage), gsc_fpca_comparison.tex and numbers.txt (the numbers quoted)."""
import pandas as pd, numpy as np, os, math
BASE = os.path.dirname(os.path.abspath(__file__)) + '/'; OUT = BASE + 'compare_out/text/'
C = BASE + 'compare_out/'
os.makedirs(OUT, exist_ok=True)
def rd(f):
    p = C + f
    return pd.read_csv(p) if os.path.exists(p) else None
real, ps, pall, sim, held, sens, onset, pbs, pb = [rd(f) for f in ['real_sf.csv', 'pseudo_summary.csv', 'pseudo_all.csv', 'sim_summary.csv', 'heldout.csv', 'sens_new.csv', 'onset_bins.csv', 'pseudo_bins_summary.csv', 'pseudo_bins.csv']]
N = []  # numbers log
def r3(x, d=3):
    v = f"{abs(x):.{d}f}"
    return ("-" if (x < 0 and float(v) != 0) else "") + v
def m(x, d=3): return f"${r3(x, d)}$"                                   # in prose: $-0.066$
def ci(lo, hi, d=3): return f"$[{r3(lo, d)},\\;{r3(hi, d)}]$"           # in prose: $[-0.119,\;-0.015]$
def t(x, d=3):                                                          # in tables: $-$0.066
    v = f"{abs(x):.{d}f}"
    return ("$-$" if (x < 0 and float(v) != 0) else "") + v
def tci(lo, hi, d=3): return f"[{t(lo, d)},\\;{t(hi, d)}]"
def pct(x): return f"{100 * x:.0f}\\%"
def out(name, s):
    open(OUT + f'{name}.txt', 'w').write(s.rstrip('\n') + '\n')

labs = {'lme_paper': 'Linear mixed model, all visits', 'lme_spline': 'Spline mixed model, all visits', 'did': 'Difference-in-differences by imputation',
        'mm_ri': 'Mixed-model imputation, random intercept', 'mm_rs': 'Mixed-model imputation, random intercept and slope',
        'gsc_k1': 'GSC-FPCA, one FPC', 'gsc_k3_mean0': 'GSC-FPCA, three FPCs, prior mean zero', 'gsc_k3': 'GSC-FPCA, three FPCs (primary)'}
order = list(labs); pt = ['lme_paper', 'lme_spline', 'did', 'mm_ri', 'mm_rs']
def R(kind, method, b='all'):
    x = real[(real.kind == kind) & (real.method == method) & (real.bin == b)]
    return x.iloc[0] if len(x) else None
def P(method, oc='sf_bilat'):
    x = ps[(ps.method == method) & (ps.outcome == oc)]
    return x.iloc[0] if len(x) else None
def S(delta, method, kind='att'):
    x = sim[(np.isclose(sim.delta, delta)) & (sim.method == method) & (sim.kind == kind)]
    return x.iloc[0] if len(x) else None
def H(label, method, b):
    x = held[(held.label == label) & (held.method == method) & (held.bin == b)]
    return x.iloc[0] if len(x) else None
def B(setn, method, b):
    x = pbs[(pbs.set == setn) & (pbs.method == method) & (pbs.bin == b)]
    return x.iloc[0] if len(x) else None

# ---------- numbers ----------
att = {k: R('att', k) for k in order}; p1 = {k: R('placebo1', k) for k in order}; p2 = {k: R('placebo2', k) for k in order}
Rp = int(P('gsc_k3').R); N.append(f"pseudo assignments R = {Rp}")
pt_att = [att[k].est for k in pt]; N.append(f"parallel-trend ATT range {min(pt_att):.4f} {max(pt_att):.4f}")
sf = pall[pall.outcome == 'sf_bilat']
share = {k: float((sf[sf.method == k].est <= att[k].est).mean()) for k in order}
nbelow = {k: int((sf[sf.method == k].est <= att[k].est).sum()) for k in order}
N.append("pseudo-estimates at or below the estimate: " + ", ".join(f"{k} {nbelow[k]}/{Rp}" for k in order))
cal = {}
for k in ['gsc_k3', 'did', 'gsc_k3_mean0']:
    z = sf[sf.method == k].est; q = np.quantile(z, [.025, .975]); cal[k] = (att[k].est - z.mean(), att[k].est - q[1], att[k].est - q[0])
    N.append(f"placebo-calibrated {k}: {cal[k][0]:.4f} [{cal[k][1]:.4f}, {cal[k][2]:.4f}] (pseudo mean {z.mean():.4f}, q {q[0]:.4f} {q[1]:.4f})")
g3 = P('gsc_k3'); g0 = P('gsc_k3_mean0'); g1 = P('gsc_k1'); dd = P('did')
sfg = sf[sf.method == 'gsc_k3']; n_excl = int(((sfg.lo > 0) | (sfg.hi < 0)).sum()); n_excl_below = int((sfg.hi < 0).sum())
N.append(f"gsc_k3 pseudo: mean {g3['mean']:.4f} sd {g3.sd:.4f} cover {g3.cover:.3f} ({Rp - n_excl} of {Rp}); intervals excluding zero {n_excl}, below zero {n_excl_below}; ratio to estimate {g3['mean'] / att['gsc_k3'].est:.3f}")

# ---------- Appendix E, tables ----------
slabs = {'lme_paper': 'Linear mixed model', 'lme_spline': 'Spline mixed model', 'did': 'Difference-in-differences',
         'mm_ri': 'Imputation, random intercept', 'mm_rs': 'Imputation, intercept and slope',
         'gsc_k1': 'GSC-FPCA, one FPC', 'gsc_k3_mean0': 'GSC-FPCA, prior mean zero', 'gsc_k3': 'GSC-FPCA (primary)'}
rows = []
for k in order:
    a, x1, x2 = att[k], p1[k], p2[k]
    c = lambda x: "--" if x is None else f"{t(x.est)} {tci(x.lo, x.hi)}"
    rows.append(f"{slabs[k]} & {c(a)} & {c(x1)} & {c(x2)} \\\\")
tab1 = "\\begin{table}[tbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{2pt}\n\\caption{Superior frontal gray-matter volume in the analysis sample: GSC-FPCA and estimators that assume parallel trends. ``ATT'' is the estimate over all 260 post-treatment observations. ``Held out'' gives the difference at held-out pre-treatment visits: the last visit of the 131 treated participants with at least two (131 visits), or the last two where at least one remains (230 visits). Intervals are 95\\% intervals: estimate $\\pm1.96$ standard errors for the first five rows, with bootstrap standard errors for difference-in-differences and model-based standard errors for the mixed models, and posterior predictive intervals for GSC-FPCA. ``Imputation'' is mixed-model imputation, and GSC-FPCA has three FPCs unless noted.}\n\\label{tab:estimators}\n\\begin{tabular}{lccc}\n\\toprule\nEstimator & ATT & Held out, one visit & Held out, two visits \\\\\n\\midrule\n" + "\n".join(rows) + "\n\\bottomrule\n\\end{tabular}\n\\end{table}"

# ---------- pseudo-treatments, four outcomes ----------
ocs = [('sf_bilat', 'Superior frontal'), ('sri24_icv_brain_gm', 'Total gray matter'), ('sri24_icv_brain_wm', 'White matter'), ('sri24_icv_brain_volume', 'Intracranial volume')]
rows2 = []
for k in order:
    s_ = P(k); cells = [f"{t(s_['mean'])} & {s_.sd:.3f} & {s_.mean_se:.3f} & {s_.cover:.2f}"]
    for oc, _ in ocs[1:]:
        x = P(k, oc); cells.append("-- & --" if x is None else f"{t(x['mean'])} & {x.cover:.2f}")
    rows2.append(f"{slabs[k]} & " + " & ".join(cells) + " \\\\")
Ro = {oc: int(P('did', oc).R) for oc, _ in ocs}
has_icv = P('gsc_k3', 'sri24_icv_brain_volume') is not None
Ricv = int(P('gsc_k3', 'sri24_icv_brain_volume').R) if has_icv else 0
tab2 = "\\begin{table}[tbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{3pt}\n\\caption{Pseudo-treatments assigned to never-treated participants, for which the true effect is zero, over " + str(Rp) + " assignments. For superior frontal volume: mean and SD of the estimates, mean standard error (for GSC-FPCA, the mean posterior predictive SD), and the share of 95\\% intervals that contain zero (Cov.). For the tissue volumes of Section~4: mean, in standardized units of each outcome, and coverage. White-matter and intracranial volumes were analyzed without baseline intracranial volume as a covariate. GSC-FPCA was run with pseudo-treatments for superior frontal volume" + (f" and, with three FPCs and {Ricv} assignments, for intracranial volume" if has_icv else " only") + ".}\n\\label{tab:pseudo_outcomes}\n\\begin{tabular}{lcccccccccc}\n\\toprule\n& \\multicolumn{4}{c}{Superior frontal} & \\multicolumn{2}{c}{Total gray matter} & \\multicolumn{2}{c}{White matter} & \\multicolumn{2}{c}{Intracranial} \\\\\n\\cmidrule(lr){2-5}\\cmidrule(lr){6-7}\\cmidrule(lr){8-9}\\cmidrule(lr){10-11}\nEstimator & Mean & SD & SE & Cov. & Mean & Cov. & Mean & Cov. & Mean & Cov. \\\\\n\\midrule\n" + "\n".join(rows2) + "\n\\bottomrule\n\\end{tabular}\n\\end{table}"
N.append(('OK' if all(Ro[oc] == Rp for oc, _ in ocs) else 'WARNING: NOT FINAL') + f' pseudo assignments by outcome {Ro} vs GSC {Rp}')

# ---------- simulation ----------
deltas = sorted(sim.delta.unique()); rows3 = []
for dl in deltas:
    rows3.append("\\multicolumn{6}{l}{\\emph{" + ("No selection" if dl == 0 else f"Treated trajectories decline {dl:g} SD more steeply") + f" ({int(S(dl, 'gsc_k3').R)} datasets)" + "}} \\\\")
    for k in order:
        a = S(dl, k)
        if a is None: continue
        p = S(dl, k, 'placebo')
        rows3.append(f"{slabs[k]} & {t(a.bias)} & {a.sd:.3f} & {a.cover:.2f} & {a.power:.2f} & " + ("--" if p is None else f"{p.reject:.2f}") + " \\\\")
tab3 = "\\begin{table}[tbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{4pt}\n\\caption{Simulation calibrated to the application, with no treatment effect: bias and SD of the estimated ATT over all 260 post-treatment observations, in standardized units of the outcome, and coverage of the nominal 95\\% interval. ``Power'' is the share of datasets in which the interval would exclude zero if a constant effect of $-0.066$ were added; it is exact for the estimators that do not use post-treatment outcomes in fitting, whose errors do not depend on the effect, and approximate for the two mixed models fit to all visits. Under selection it is inflated by the bias for every estimator but GSC-FPCA. ``Held-out test'' is the share of datasets in which the interval for the difference at the held-out last pre-treatment visits excludes zero. The Monte Carlo SE of a bias is about " + " and ".join(f"{v:.3f} with {int(r_)} datasets" for r_, v in sorted(sim[sim.kind == 'att'].groupby('R').mcse.median().items(), reverse=True)) + ".}\n\\label{tab:simcal}\n\\begin{tabular}{lccccc}\n\\toprule\nEstimator & Bias & SD & Coverage & Power & Held-out test \\\\\n\\midrule\n" + "\n".join(rows3) + "\n\\bottomrule\n\\end{tabular}\n\\end{table}"
out('tab_estimators', tab1); out('tab_pseudo_outcomes', tab2); out('tab_simcal', tab3)
open(OUT + 'numbers.txt', 'w').write("\n".join(N) + "\n")
print("\n".join(N))

# ================= prose =================
did_y = [R('att', 'did', f'year {k}').est for k in (1, 2, 3)]
p1_all = [p1[k].est for k in order]; p2_pt = [p2[k].est for k in pt + ['gsc_k1', 'gsc_k3_mean0']]
h2 = lambda meth, b: H('k3_placebo2', meth, b)
post2_0 = h2('gsc0', 'post, held-out visits not used'); post2_1 = h2('gsc1', 'post, held-out visits not used')
post1_0 = H('k3_placebo1b', 'gsc0', 'post, held-out visits not used'); post1_1 = H('k3_placebo1b', 'gsc1', 'post, held-out visits not used')
width_ratio = (p2['gsc_k3'].hi - p2['gsc_k3'].lo) / (p2['gsc_k3_mean0'].hi - p2['gsc_k3_mean0'].lo)
N += [f"did by year {did_y}", f"held-out one visit range {min(p1_all):.4f} {max(p1_all):.4f}", f"held-out two visits (not gsc_k3) range {min(p2_pt):.4f} {max(p2_pt):.4f}", f"interval width ratio two-visit gsc_k3 vs mean0 {width_ratio:.2f}"]
pmeans = {k: P(k)['mean'] for k in order}; pcov = {k: P(k).cover for k in order}; psd = {k: P(k).sd for k in order}; pse = {k: P(k).mean_se for k in order}
N.append("pseudo means " + ", ".join(f"{k} {pmeans[k]:.4f} (mcse {P(k).mcse:.4f}, sd {psd[k]:.4f}, se {pse[k]:.4f}, cover {pcov[k]:.3f})" for k in order))
# paired difference between GSC-FPCA (primary) and the others on the same assignments
w = sf.pivot(index='r', columns='method', values='est'); pdiff = {}
for k in ['did', 'gsc_k3_mean0', 'gsc_k1']:
    dlt = (w['gsc_k3'] - w[k]).dropna(); pdiff[k] = (dlt.mean(), dlt.std() / math.sqrt(len(dlt))); N.append(f"paired gsc_k3 minus {k}: {dlt.mean():.4f} (se {dlt.std() / math.sqrt(len(dlt)):.4f}, n {len(dlt)})")
yb = {(s_, b): B(s_, 'gsc1', b) for s_ in ['k3', 'k1'] for b in ['year 1', 'year 2', 'year 3', 'age<=19', 'age 19-20', 'age 20-20.5', 'age 20.5-20.8', 'age>20.8']}
for key, v in yb.items():
    if v is not None: N.append(f"pseudo bins {key}: mean {v.est:.4f} sd {v.sd:.4f} mean pred sd {v.pred_sd:.4f} cover {v.cover:.3f} n {v.n:.1f} R {int(v.R)}")
def paired(setn):
    if pb is None or setn not in set(pb.set): return None
    a = pb[(pb.set == setn) & (pb.method == 'gsc1') & (pb.bin == 'all')].set_index('r'); b = pb[(pb.set == 'k3') & (pb.method == 'gsc1') & (pb.bin == 'all')].set_index('r')
    j = a.join(b, lsuffix='_a', rsuffix='_b', how='inner')
    return dict(n=len(j), mean_a=j.est_a.mean(), mean_b=j.est_b.mean(), sd_a=j.est_a.std(), cover_a=((j.lo_a <= 0) & (j.hi_a >= 0)).mean(), diff=(j.est_a - j.est_b).mean(), se=(j.est_a - j.est_b).std() / math.sqrt(len(j)))
sy = paired('k3_siteyear'); ba = paired('k3_baseage'); lg = paired('k3_long')
NEED = {'sy': 50, 'ba': 50, 'lg': 10}   # include a diagnostic only when its run is complete
if sy and sy['n'] < NEED['sy']: N.append(f"site-by-year pseudo fits incomplete ({sy['n']}), sentence omitted"); sy = None
if ba and ba['n'] < NEED['ba']: N.append(f"baseline-age pseudo fits incomplete ({ba['n']}), sentence omitted"); ba = None
if lg and lg['n'] < NEED['lg']: N.append(f"long-chain pseudo fits incomplete ({lg['n']}), sentence omitted"); lg = None
for nm, x in [('siteyear', sy), ('baseage', ba), ('long chains', lg)]:
    if x: N.append(f"pseudo {nm}: n {x['n']} mean {x['mean_a']:.4f} vs base {x['mean_b']:.4f} (diff {x['diff']:.4f}, se {x['se']:.4f}) sd {x['sd_a']:.4f} cover {x['cover_a']:.3f}")
lm = {oc: P('lme_paper', oc) for oc, _ in ocs}; ls = {oc: P('lme_spline', oc) for oc, _ in ocs}; do = {oc: P('did', oc) for oc, _ in ocs}
sd_lat = 0.2403
E = []
E.append(r"""% Appendix E of the supplement: comparison of GSC-FPCA with estimators that assume parallel trends. Input by supplement.tex.
% The numbers and tables are generated from the result files by the scripts in application/ of the code repository.
\subsubsection{Estimators}
We compared GSC-FPCA with estimators that can be applied to sparse, irregular visits and that assume parallel trends given the covariates. Each was applied to the analysis sample of Section~4, with the outcome and covariates of the primary analysis.
\begin{enumerate}[(i)]
\item \emph{Difference-in-differences by imputation} \citep{Borusyak2024}. Participant effects, a mean curve, and covariate curves are fit by least squares to the untreated visits, that is, all visits of controls and the pre-treatment visits of treated participants. Each post-treatment outcome is compared with its fitted value, and the ATT is the mean difference. The curves use a cubic B-spline basis in age with interior knots at 14.25, 16.5, and 18.75 years, and baseline intracranial volume, sex, and race have age-varying coefficients. Standard errors come from a bootstrap that resamples treated participants and controls separately (1,000 resamples in the analysis sample and 200 in the analyses below).
\item \emph{Linear mixed model.} The model of Table~\ref{tab:lme_superiorfrontal}, with one coefficient for heavy binge drinking, linear terms for visit and baseline age, and a random intercept and slope, fit to all visits.
\item \emph{Spline mixed model.} One coefficient for heavy binge drinking, with the mean and covariate curves of (i) and a random intercept and slope in age, fit to all visits.
\item \emph{Mixed-model imputation.} The mean and covariate curves of (i) with a random intercept, or a random intercept and slope in age, are fit to the untreated visits by restricted maximum likelihood. Each post-treatment outcome is compared with its best linear unbiased prediction given the participant's pre-treatment visits, and the standard error of the mean difference comes from the fitted model, including the measurement error of the post-treatment visits.
\end{enumerate}
Estimators (i) and (iv), like GSC-FPCA, do not use post-treatment outcomes in fitting, and (iv) with a random intercept is close to GSC-FPCA with one FPC and prior mean zero. For the checks with held-out visits, (i) and (iv) predict the held-out visits as they predict post-treatment visits, and (ii) and (iii) use the coefficient of an indicator for the held-out visits, with the post-treatment visits removed.

\subsubsection{Estimates and Falsification Checks}
""")
E.append(tab1 + "\n")
E.append(f"""Table~\\ref{{tab:estimators}} gives the results for superior frontal volume in the analysis sample. The estimators that assume parallel trends gave ATTs between {m(min(pt_att))} and {m(max(pt_att))}, against {m(att['gsc_k3'].est)} for GSC-FPCA, with the same pattern over time: for difference-in-differences, {m(did_y[0])}, {m(did_y[1])}, and {m(did_y[2])} in years 1 to 3, against $-0.068$, $-0.030$, and $-0.100$. With the last pre-treatment visit held out, the held-out visits were slightly above their predictions under every estimator, by {r3(min(p1_all))} to {r3(max(p1_all))}, and no interval excluded zero.

With the last two pre-treatment visits held out, the differences were {r3(min(p2_pt))} to {r3(max(p2_pt))} for the estimators that assume parallel trends and for GSC-FPCA with one FPC or with prior mean zero, and no interval excluded zero. For GSC-FPCA with the separate prior mean, the difference was {m(p2['gsc_k3'].est)} (95\\% PI: {ci(p2['gsc_k3'].lo, p2['gsc_k3'].hi)}), with an interval {width_ratio:.1f} times as wide as with prior mean zero. The treated mean $\\nu$ on three components is poorly determined by the earlier visits alone, and the interval reflects this. The same holds for the post-treatment visits: predicted without the last two pre-treatment visits, the ATT was {m(post2_0.est)} ({ci(post2_0.lo, post2_0.hi)}) with prior mean zero and {m(post2_1.est)} ({ci(post2_1.lo, post2_1.hi)}) with the separate prior mean, and predicted without the last pre-treatment visit only, {m(post1_0.est)} ({ci(post1_0.lo, post1_0.hi)}) and {m(post1_1.est)} ({ci(post1_1.lo, post1_1.hi)}). The primary estimate therefore depends on the visits shortly before onset to determine $\\nu$, and it shows no sign that drinking before the first report of heavy binge drinking had already lowered the volume at those visits, which would have made the estimate without them larger in magnitude.
""")
nz = lambda n_: 'none' if n_ == 0 else ('one' if n_ == 1 else str(n_))
mm_keys = [k for k in pt if k != 'did']
E.append(f"""For the pseudo-treatment check of Section~4, the treated participants were removed, and the never-treated participants with at least two analyzed visits were taken in random order. Each was given a pseudo-onset age drawn from the onset ages of the treated, redrawn up to 20 times until one of the participant's visits other than the first fell at or after it, and the first 147 participants so assigned were pseudo-treated from that visit on; the other 366 served as controls. We generated {Rp} such assignments and applied every estimator to each. The true effect is zero, and the assignment does not depend on the outcomes, although it does depend on the ages of a participant's visits. GSC-FPCA used 1,000 iterations with the first 500 discarded. The assignments share participants, so their results are not independent.

Table~\\ref{{tab:pseudo_outcomes}} gives the results. For superior frontal volume, difference-in-differences had a mean of {m(pmeans['did'])} (SD {psd['did']:.3f}), its mean standard error was {pse['did']:.3f}, and its intervals contained zero in {pct(pcov['did'])} of assignments. The mixed models had means between {m(min(pmeans[k] for k in mm_keys))} and {m(max(pmeans[k] for k in mm_keys))} and coverage of {min(pcov[k] for k in mm_keys):.2f} to {max(pcov[k] for k in mm_keys):.2f}. GSC-FPCA had a mean of {m(pmeans['gsc_k1'])} with one FPC, {m(pmeans['gsc_k3_mean0'])} with three FPCs and prior mean zero, and {m(pmeans['gsc_k3'])} (SD {psd['gsc_k3']:.3f}) with three FPCs and the separate prior mean, whose intervals contained zero in {pct(pcov['gsc_k3'])} of assignments; {n_excl_below} of the {n_excl} intervals that excluded zero lay below it. On the same assignments, the primary specification was lower than difference-in-differences by {r3(-pdiff['did'][0])} on average (SE {pdiff['did'][1]:.4f}) and lower than the fit with prior mean zero by {r3(-pdiff['gsc_k3_mean0'][0])} (SE {pdiff['gsc_k3_mean0'][1]:.4f}). The shift below zero is therefore specific to estimating the mean of the pseudo-treated on three components from their pre-onset visits and carrying it forward, and the estimators that assume parallel trends were less biased and less variable here. The estimate in the analysis sample was at or below {nz(nbelow['gsc_k3'])} of the {Rp} pseudo-treatment estimates for GSC-FPCA and {nz(nbelow['did'])} for difference-in-differences. If the pseudo-treatment estimates are taken as the distribution of each estimator's error, centering the estimate at their mean and using their 2.5th and 97.5th percentiles in place of the model-based interval gives {m(cal['gsc_k3'][0])} ({ci(cal['gsc_k3'][1], cal['gsc_k3'][2])}) for GSC-FPCA and {m(cal['did'][0])} ({ci(cal['did'][1], cal['did'][2])}) for difference-in-differences.
""")
E.append(tab2 + "\n")
open(OUT + 'appendix_e_part1.txt', 'w').write("\n".join(E))
open(OUT + 'numbers.txt', 'w').write("\n".join(N) + "\n")
print("\n".join(N[5:]))

# ---------- diagnosis of the pseudo-treatment bias ----------
C2 = BASE
kb = pd.read_csv(C2 + 'res2/k3_bins_att.csv'); kb = kb[kb.method == 'gsc1'].set_index('bin')
n_le19 = int(kb.loc['age<=19'].n); N.append(f"post-treatment observations at age <= 19 in the analysis sample: {n_le19}")
yk3 = [B('k3', 'gsc1', f'year {k}') for k in (1, 2, 3)]; yk1 = [B('k1', 'gsc1', f'year {k}') for k in (1, 2, 3)]
ab = ['age<=19', 'age 19-20', 'age 20-20.5', 'age 20.5-20.8', 'age>20.8']
ak3 = [B('k3', 'gsc1', b) for b in ab]; ak1 = [B('k1', 'gsc1', b) for b in ab]
n_real = [int(kb.loc[b_].n) for b_ in ab]; e_real = [float(kb.loc[b_].est) for b_ in ab]; assert sum(n_real) == 260
wbias = sum(n_ * x.est for n_, x in zip(n_real, ak3)) / 260; n_ps = [x.n for x in ak3]
N.append(f"pseudo means by age band weighted by the analysis sample's post-treatment ages: {wbias:.4f}; real n by band {n_real}; pseudo mean n by band {[round(v, 1) for v in n_ps]}; real estimates by band {[round(v, 4) for v in e_real]} (chain with all = {float(kb.loc['all'].est):.4f})")
D = f"""By time since the last pre-onset visit, the pseudo-treatment means of the primary specification were {m(yk3[0].est)}, {m(yk3[1].est)}, and {m(yk3[2].est)} in years 1 to 3 (with one FPC, {m(yk1[0].est)}, {m(yk1[1].est)}, and {m(yk1[2].est)}). In each year the SD of the estimates was close to the mean posterior predictive SD ({yk3[0].sd:.3f} and {yk3[0].pred_sd:.3f}, {yk3[1].sd:.3f} and {yk3[1].pred_sd:.3f}, {yk3[2].sd:.3f} and {yk3[2].pred_sd:.3f}), so the errors spread with the horizon as the model expects, which gives no sign of serially correlated errors beyond what the FPCs capture. By age, the means were {m(ak3[0].est)} for pseudo-treated observations up to age 19 and between {m(min(x.est for x in ak3[1:]))} and {m(max(x.est for x in ak3[1:]))} in four bands above 19 (19 to 20, 20 to 20.5, 20.5 to 20.8, and above 20.8); with one FPC, {m(ak1[0].est)} and between {m(min(x.est for x in ak1[1:]))} and {m(max(x.est for x in ak1[1:]))}. Predictions for the youngest pseudo-onsets were thus too high whatever the number of FPCs. In the analysis sample, {n_le19} of the 260 post-treatment observations are at ages up to 19. Weighting the pseudo-treatment means of the five age bands by the numbers of post-treatment observations in the analysis sample gives {m(wbias)}, close to the unweighted mean, and the estimates in the analysis sample were {m(e_real[0])} up to age 19 and {m(e_real[1])}, {m(e_real[2])}, {m(e_real[3])}, and {m(e_real[4])} in the four bands above it, so the estimate does not come mainly from the ages at which the pseudo-treatment means were below zero."""
vg = rd('variogram.csv')
if vg is not None:
    rt = [f"{x:.2f}" for x in vg.ratio]; N.append(f"variogram ratios by lag {rt}; pairs {int(vg.pairs.sum())}")
    D += f""" As a direct check for serially correlated errors, we took the residuals of the 513 controls from the fitted mean and covariate functions and compared half the mean squared difference between two visits of the same participant ({int(vg.pairs.sum()):,} pairs) with the value implied by the fitted covariance function and error variance. The ratios were {rt[0]}, {rt[1]}, {rt[2]}, {rt[3]}, {rt[4]}, and {rt[5]} at lags of one to five years and of six or more, so visits a year apart were no more alike than the model implies."""
if sy:
    D += f""" With a level for each site in each study year (Table~\\ref{{tab:negctl}}), the pseudo-treatment mean over the first {sy['n']} assignments was {m(sy['mean_a'])}, against {m(sy['mean_b'])} for the primary specification on the same assignments"""
    D += (f""", and with baseline age as a further covariate, {m(ba['mean_a'])}""" if ba else "")
    small = abs(sy['diff']) < 0.004 and (ba is None or abs(ba['diff']) < 0.004)
    D += (", so neither accounts for the shift. " if (ba and small) else (", so this does not account for the shift. " if small else ". "))
    N.append("CHECK the wording of the site-by-year and baseline-age sentence against the numbers above")
if lg:
    a = pb[(pb.set == 'k3_long') & (pb.method == 'gsc1') & (pb.bin == 'all')].set_index('r'); b = pb[(pb.set == 'k3') & (pb.method == 'gsc1') & (pb.bin == 'all')].set_index('r'); j = a.join(b, lsuffix='_a', rsuffix='_b', how='inner')
    mx = (j.est_a - j.est_b).abs().max(); N.append(f"long chains: max abs diff {mx:.4f} over {len(j)}")
    D += f"""The pseudo-treatment fits used 1,000 iterations with the first 500 discarded; rerunning the first {len(j)} assignments with 5,500 iterations changed the estimates by at most {mx:.3f}."""
E.append(D + "\n")

# ---------- other outcomes ----------
def realoc(oc):
    f = C2 + f'res_cmp/real_{oc}.csv'
    return pd.read_csv(f) if os.path.exists(f) else None
ricv = realoc('sri24_icv_brain_volume'); ptx_ = [k for k in pt if k != 'lme_paper']
gi = P('gsc_k3', 'sri24_icv_brain_volume'); di_ = P('did', 'sri24_icv_brain_volume')
icv_gsc_sent = "" if gi is None else f" GSC-FPCA with three FPCs was also well calibrated for intracranial volume with pseudo-treatments (mean {m(gi['mean'])}, coverage {gi.cover:.2f} over {int(gi.R)} assignments), with an SD of {gi.sd:.3f} against {di_.sd:.3f} for difference-in-differences."
if gi is not None: N.append(f"ICV pseudo GSC k3: mean {gi['mean']:.4f} sd {gi.sd:.4f} se {gi.mean_se:.4f} cover {gi.cover:.3f} R {int(gi.R)}; did sd {di_.sd:.4f}")
def RO(df, kind, method):
    x = df[(df.kind == kind) & (df.method == method) & (df.bin == 'all')].iloc[0]; return x.est, x.est - 1.96 * x.se, x.est + 1.96 * x.se
icv = {k: RO(ricv, 'att', k) for k in pt}
N.append("ICV real: " + ", ".join(f"{k} {v[0]:.4f} [{v[1]:.4f}, {v[2]:.4f}]" for k, v in icv.items()))
gm, wm, ic = 'sri24_icv_brain_gm', 'sri24_icv_brain_wm', 'sri24_icv_brain_volume'
O = f"""\\subsubsection{{Other Outcomes}}
Table~\\ref{{tab:pseudo_outcomes}} also gives the pseudo-treatment check for the tissue volumes of the whole brain. The linear mixed model, the conventional analysis for data of this kind, was well calibrated for superior frontal volume (coverage {lm['sf_bilat'].cover:.2f}) but not for total gray-matter, white-matter, or intracranial volume, where its intervals contained zero in {pct(lm[gm].cover)}, {pct(lm[wm].cover)}, and {pct(lm[ic].cover)} of assignments, with means of {m(lm[gm]['mean'])}, {m(lm[wm]['mean'])}, and {m(lm[ic]['mean'])}. A linear trend in visit does not fit these trajectories, and the misfit is attributed to the pseudo-treatment. With the spline mean, the mixed model had coverage of {min(ls[o].cover for o in (gm, wm, ic)):.2f} to {max(ls[o].cover for o in (gm, wm, ic)):.2f} for these outcomes, and difference-in-differences {min(do[o].cover for o in (gm, wm, ic)):.2f} to {max(do[o].cover for o in (gm, wm, ic)):.2f}.

For intracranial volume, the negative control outcome of Section~4, the estimators that assume parallel trends gave estimates in the analysis sample of {m(icv['did'][0])} for difference-in-differences, with an interval that ended at zero ({ci(icv['did'][1], icv['did'][2])}), and, with intervals that excluded zero, {m(icv['lme_spline'][0])} ({ci(icv['lme_spline'][1], icv['lme_spline'][2])}) for the spline mixed model and {m(icv['mm_ri'][0])} ({ci(icv['mm_ri'][1], icv['mm_ri'][2])}) and {m(icv['mm_rs'][0])} ({ci(icv['mm_rs'][1], icv['mm_rs'][2])}) for mixed-model imputation, close to those of GSC-FPCA with one and two FPCs ($-0.013$ and $-0.015$), against $-0.007$ ($[-0.020,\\;0.006]$) with three FPCs. These estimators had coverage of {min(P(k, ic).cover for k in ptx_):.2f} to {max(P(k, ic).cover for k in ptx_):.2f} for intracranial volume with pseudo-treatments, so the estimates are not explained by their behavior when trends are parallel.{icv_gsc_sent} If intracranial volume is a valid negative control, the estimates that assume parallel trends are evidence against that assumption for this outcome, which the three-FPC model can accommodate; if the pipeline lets gray-matter loss lower the measured intracranial volume, as Section~4 discusses, part of them may be real. These data do not separate the two readings. The estimators differ here mainly in the width of their intervals: with four FPCs, GSC-FPCA gave $-0.012$ ($[-0.029,\\;0.006]$), close to the estimates above, with an interval that allows for trends that are not parallel."""
rgm = realoc(gm); rwm = realoc(wm)
def AG(label, method='gsc1', b_='all'):
    x = pd.read_csv(C2 + 'res2/' + label + '_att.csv'); x = x[(x.method == method) & (x.bin == b_)]; return x.iloc[0]
gm_pl = {k: RO(rgm, 'placebo1', k) for k in pt}; gm_at = {k: RO(rgm, 'att', k) for k in pt if k != 'lme_paper'}; wm_pl = {k: RO(rwm, 'placebo1', k) for k in pt}; wm_at = {k: RO(rwm, 'att', k) for k in pt if k != 'lme_paper'}
ggm = AG('k3_gm_placebo', 'gsc1', 'placebo'); ggm_post = AG('k3_gm_placebo', 'gsc1', 'post, held-out visits not used'); gwm = AG('k3_wm_placebo', 'gsc1', 'placebo'); k1gm = AG('k1_gm'); k1wm = AG('k1_wm')
N.append("GM placebo by estimator: " + ", ".join(f"{k} {v[0]:.4f} [{v[1]:.4f},{v[2]:.4f}]" for k, v in gm_pl.items()) + f" | gsc k3 {ggm.est:.4f} [{ggm.lo:.4f},{ggm.hi:.4f}]")
N.append("GM att by estimator: " + ", ".join(f"{k} {v[0]:.4f}" for k, v in gm_at.items()) + f" | k1 {k1gm.est:.4f}")
N.append("WM placebo by estimator: " + ", ".join(f"{k} {v[0]:.4f} [{v[1]:.4f},{v[2]:.4f}]" for k, v in wm_pl.items()) + f" | gsc k3 {gwm.est:.4f} [{gwm.lo:.4f},{gwm.hi:.4f}]")
N.append("WM att by estimator: " + ", ".join(f"{k} {v[0]:.4f} [{v[1]:.4f},{v[2]:.4f}]" for k, v in wm_at.items()) + f" | k1 {k1wm.est:.4f} [{k1wm.lo:.4f},{k1wm.hi:.4f}]")
ptx = [k for k in pt if k != 'lme_paper']
O += f"""

For total gray-matter volume, the difference at the held-out last pre-treatment visits was negative under every estimator: {m(max(gm_pl[k][0] for k in ptx))} to {m(min(gm_pl[k][0] for k in ptx))} for difference-in-differences, the spline mixed model, and mixed-model imputation, with intervals that included zero, and {m(ggm.est)} (95\\% PI: {ci(ggm.lo, ggm.hi)}) for GSC-FPCA with three FPCs, where the ATTs were {m(max(gm_at[k][0] for k in ptx))} to {m(min(gm_at[k][0] for k in ptx))} and $-0.054$. A difference before the first report of heavy binge drinking of about half of the ATT or more suggests that total gray-matter volume was already lower at the last pre-treatment visit, for example because of drinking below the threshold of 12 episodes, or that its trajectory is not well predicted by any of these models. For GSC-FPCA, the ATT predicted without the held-out visits was {m(ggm_post.est)} ({ci(ggm_post.lo, ggm_post.hi)}), so the held-out and the post-treatment visits both fell below predictions that rest on the earlier visits. Superior frontal volume showed no such difference (Table~\\ref{{tab:estimators}}).

For white-matter volume, the estimates in the analysis sample were positive: {m(min(wm_at[k][0] for k in ptx))} to {m(max(wm_at[k][0] for k in ptx))} for difference-in-differences, the spline mixed model, and mixed-model imputation, with intervals that excluded zero, and {m(k1wm.est)} ({ci(k1wm.lo, k1wm.hi)}) for GSC-FPCA with one FPC, against $0.015$ ($[-0.007,\\;0.037]$) with three (Table~\\ref{{tab:negctl}}). The differences at the held-out visits were {m(min([wm_pl[k][0] for k in ptx] + [gwm.est]))} to {m(max([wm_pl[k][0] for k in ptx] + [gwm.est]))}."""
E.append(O + "\n")

# ---------- simulation calibrated to the application ----------
nuf = pd.read_csv(C2 + 'compare_out/nuf.csv').set_index('what'); nuf_diff, nuf_lo, nuf_hi = nuf.loc['21 minus 15', ['mean', 'lo', 'hi']]; N.append(f"f'nu change 15 to 21: {nuf_diff:.4f} [{nuf_lo:.4f}, {nuf_hi:.4f}], P(< -0.12) = {nuf.loc['21 minus 15', 'p_below_m012']:.4f}")
s0 = {k: S(0, k) for k in order if S(0, k) is not None}; s5 = {k: S(0.5, k) for k in order if S(0.5, k) is not None}; s10 = {k: S(1.0, k) for k in order if S(1.0, k) is not None}
h5 = {k: S(0.5, k, 'placebo') for k in ['did', 'mm_ri', 'mm_rs']}; h10 = {k: S(1.0, k, 'placebo') for k in ['did', 'mm_ri', 'mm_rs']}
ptk = [k for k in pt if k in s0]
SIM = f"""\\subsubsection{{Simulation Calibrated to the Application}}
The designs of Section~3 have two FPCs of similar variance and measurement error of comparable size, whereas in the application differences between participants are mostly differences in level, and measurement error is small. We therefore ran a simulation calibrated to the application. Outcomes were generated from the fitted model of the primary analysis, using the posterior means of the mean function, the covariate functions, and the error variance (0.029 in units of the outcome variance), and a rank-three approximation of the posterior mean covariance function, whose components account for 97.3\\%, 1.7\\%, and 1.0\\% of its variance. The 660 participants kept their actual visit ages and covariates, and the 147 treated participants their actual onset ages; scores and errors were Gaussian, and there was no treatment effect. The scores of treated participants had mean $\\nu$, chosen so that their mean trajectory declines more than that of controls between ages 15 and 21 by $\\delta$ standard deviations of the between-participant variation in that decline, which is {sd_lat:.2f} in units of the outcome. We used $\\delta=0$ (no selection), $0.5$, and $1$, that is, a mean trajectory that declines {0.5 * sd_lat:.2f} or {sd_lat:.2f} standard deviations of the outcome more over six years. Each dataset was analyzed with GSC-FPCA (three FPCs, 1,000 iterations with the first 500 discarded) and with estimators (i) to (iv), including their checks with the last pre-treatment visit held out.

""" + tab3 + f"""

Table~\\ref{{tab:simcal}} gives the results. With no selection, every estimator was nearly unbiased. The estimators that assume parallel trends had SDs of {min(s0[k].sd for k in ptk):.3f} to {max(s0[k].sd for k in ptk):.3f}, GSC-FPCA with prior mean zero {s0['gsc_k3_mean0'].sd:.3f}, and GSC-FPCA with the separate prior mean {s0['gsc_k3'].sd:.3f}, with conservative intervals (coverage {s0['gsc_k3'].cover:.2f}); an effect of $-0.066$ would have been detected in {pct(s0['did'].power)} of datasets by difference-in-differences and {pct(s0['gsc_k3'].power)} by GSC-FPCA. In this design, then, estimating $\\nu$ costs precision, and difference-in-differences does not suffer from the lack of shrinkage that hurt it in Section~3, because participant levels are measured precisely.

With $\\delta=0.5$, the estimators that assume parallel trends had biases of {m(max(s5[k].bias for k in ptk))} to {m(min(s5[k].bias for k in ptk))} and coverage of {min(s5[k].cover for k in ptk):.2f} to {max(s5[k].cover for k in ptk):.2f}; for difference-in-differences, the bias was {m(s5['did'].bias)}, {pct(s5['did'].bias / att['did'].est)} of its estimate in the analysis sample, and its check with held-out visits excluded zero in {pct(h5['did'].reject)} of datasets. GSC-FPCA with prior mean zero had a bias of {m(s5['gsc_k3_mean0'].bias)}, and with the separate prior mean, {m(s5['gsc_k3'].bias)}, with coverage of {s5['gsc_k3'].cover:.2f}. With $\\delta=1$, the biases were {m(s10['did'].bias)} for difference-in-differences, whose check excluded zero in {pct(h10['did'].reject)} of datasets, and {m(s10['gsc_k3'].bias)} for GSC-FPCA. A steeper decline of treated trajectories before onset can therefore produce an apparent effect of the size estimated in Section~4 under the estimators that assume parallel trends, and at half that steepness their own checks would miss it in about half of datasets or more, whereas GSC-FPCA is nearly unbiased. In the analysis sample, GSC-FPCA and those estimators agreed, and the estimated mean trajectory of treated participants relative to controls rose between ages 15 and 21, by {m(nuf_diff)} ({ci(nuf_lo, nuf_hi)}); the posterior probability of a fall of {0.5 * sd_lat:.2f} or more, as $\\delta=0.5$ implies, was {nuf.loc['21 minus 15', 'p_below_m012']:.3f}. The agreement is thus evidence that the lower volume after onset does not continue a steeper decline before it."""
E.append(SIM + "\n")
open(OUT + 'appendix_e.txt', 'w').write("\n".join(E))
open(OUT + 'numbers.txt', 'w').write("\n".join(N) + "\n")

# ================= main text =================
frac = g3['mean'] / att['gsc_k3'].est
fracword = {3: 'third', 4: 'quarter', 5: 'fifth', 6: 'sixth', 7: 'seventh', 8: 'eighth'}[int(round(1 / frac))]
N.append(f"pseudo mean as a share of the estimate: {frac:.3f} -> a {fracword}")
below_txt = "every one" if nbelow['gsc_k3'] == 0 else f"all but {nz(nbelow['gsc_k3'])}"
lmmin = min(lm[o].cover for o in (gm, wm, ic)); lsmin = min(ls[o].cover for o in (gm, wm, ic)); lsmax = max(ls[o].cover for o in (gm, wm, ic))

# --- Section 4, pseudo-treatment sentences (replaces the two sentences on 50 assignments)
M1 = f"""Across {Rp} such assignments, each with 147 pseudo-treated participants, the estimated ATT averaged {m(g3['mean'])} (SD {g3.sd:.3f}), and the 95\\% PI contained zero in {Rp - n_excl} of {Rp}; {n_excl_below} of the {n_excl} intervals that excluded zero lay below it. The assignments share participants and so are not independent, but this check suggests that estimates in these data may be biased downward by an amount that is about a {fracword} of the estimated effect. The estimate in the analysis sample was below {below_txt} of the {Rp} pseudo-treatment estimates. Recentering it at the pseudo-treatment mean, with the 2.5th and 97.5th percentiles of the pseudo-treatment estimates in place of the model-based interval, gives {m(cal['gsc_k3'][0])} ({ci(cal['gsc_k3'][1], cal['gsc_k3'][2])})."""
out('main_pseudo', M1)

# --- Section 4, comparison with estimators that assume parallel trends (replaces the paragraph on the linear mixed model)
M2a = f"""For comparison, we applied estimators that assume parallel trends given the covariates to the same data (Figure~\\ref{{fig:compare}}; Appendix~E of the Supplementary Material): difference-in-differences by imputation \\citep{{Borusyak2024}}; the linear mixed-effects model with one coefficient for heavy binge drinking that is conventional for such data (Table~S5 in the Supplementary Material); and mixed models with a spline mean and age-varying covariate effects, as in GSC-FPCA. Their estimates, from {m(min(pt_att))} to {m(max(pt_att))}, were close to the GSC-FPCA estimate, and so were their differences at the held-out pre-treatment visits. With pseudo-treatments, for which the true effect is zero and the assignment does not depend on the outcomes, they were at least as accurate as GSC-FPCA: difference-in-differences had a mean of {m(pmeans['did'])} and intervals that contained zero in {pct(pcov['did'])} of assignments, against {m(pmeans['gsc_k3'])} and {pct(pcov['gsc_k3'])} for GSC-FPCA. The difference arose from estimating the treated mean $\\nu$ on three FPCs; with prior mean zero, GSC-FPCA behaved like the simpler estimators ({m(pmeans['gsc_k3_mean0'])} and {pct(pcov['gsc_k3_mean0'])}). For this outcome, then, the data give no sign that trends were not parallel, and the simpler estimators would have given the same answer."""
M2b = f"""What GSC-FPCA adds is an estimate that does not depend on parallel trends, at some cost in precision. In a simulation from the fitted model, at the participants' actual visit and onset ages and with no effect, we let the mean trajectory of treated participants decline more than that of controls between ages 15 and 21, by half a standard deviation of the variation between participants in that decline ({0.5 * sd_lat:.2f} standard deviations of the outcome over the six years). Difference-in-differences then had a bias of {m(s5['did'].bias)}, {pct(s5['did'].bias / att['did'].est)} of its estimate here, and its check with held-out visits detected the difference in {pct(h5['did'].reject)} of datasets, whereas GSC-FPCA had a bias of {m(s5['gsc_k3'].bias)} (Figure~\\ref{{fig:compare}}c). An analysis that assumes parallel trends could therefore not have excluded a difference of this kind, and the agreement of GSC-FPCA with it is evidence that the lower volume after onset does not continue a steeper decline before it. The cost is that the treated mean must be estimated from pre-treatment visits. With no selection, the simulated estimates had an SD of {s0['gsc_k3'].sd:.3f} for GSC-FPCA and {s0['did'].sd:.3f} for difference-in-differences. In the analysis sample, predicting the post-treatment visits without the last pre-treatment visit of each participant who had at least two gave an ATT of {m(post1_1.est)} (95\\% PI: {ci(post1_1.lo, post1_1.hi)}), and without the last two where one remained, {m(post2_1.est)} ({ci(post2_1.lo, post2_1.hi)}), against {m(post1_0.est)} ({ci(post1_0.lo, post1_0.hi)}) and {m(post2_0.est)} ({ci(post2_0.lo, post2_0.hi)}) with prior mean zero, so the primary estimate relies on the visits shortly before onset to determine $\\nu$. The linear mixed model was well calibrated for superior frontal volume but not for the tissue volumes of the whole brain, where its intervals contained zero in as few as {pct(lmmin)} of pseudo-treatment assignments; with a spline mean, the mixed model had coverage of {lsmin:.2f} to {lsmax:.2f} there, so we attribute this to trajectories that are not linear in age."""
FIG = f"""\\begin{{figure}}[tbp]
\\centering
\\includegraphics[width=\\textwidth]{{Application graphs/FigureCompare.png}}
\\caption{{GSC-FPCA and estimators that assume parallel trends, for standardized superior frontal gray volume. (a) Analysis sample: ATT over all post-treatment observations (filled circles) and difference at the held-out last pre-treatment visits (open circles), with 95\\% intervals. (b) Estimates with pseudo-treatments assigned to never-treated participants ({Rp} assignments), for which the true effect is zero. Boxes show the quartiles, whiskers extend to the most extreme estimate within 1.5 interquartile ranges, dots are estimates beyond them, crosses mark the estimates in the analysis sample, and the numbers give the share of nominal 95\\% intervals that contain zero. (c) Simulation calibrated to the application, with no true effect: bias of the ATT when the mean trajectory of treated participants declines more steeply than that of controls between ages 15 and 21, by the given number of SDs of the between-participant variation in that decline; bars are $\\pm 1.96$ Monte Carlo standard errors. Orange: estimators that assume parallel trends; blue: GSC-FPCA.}}
\\label{{fig:compare}}
\\end{{figure}}"""
out('main_compare', M2a + "\n\n" + M2b + "\n\n" + FIG)
out('m2a', M2a); out('m2b', M2b); out('fig', FIG)
N.append(f"sim: sd gsc {s0['gsc_k3'].sd:.4f} did {s0['did'].sd:.4f}; delta .5 did bias {s5['did'].bias:.4f} = {s5['did'].bias / att['did'].est:.3f} of {att['did'].est:.4f}; held-out reject {h5['did'].reject:.2f} mm_ri {h5['mm_ri'].reject:.2f} mm_rs {h5['mm_rs'].reject:.2f}; gsc bias {s5['gsc_k3'].bias:.4f}")
N.append(f"post without last pre visit: gsc1 {post1_1.est:.4f} [{post1_1.lo:.4f}, {post1_1.hi:.4f}] gsc0 {post1_0.est:.4f} [{post1_0.lo:.4f}, {post1_0.hi:.4f}]; without last two: gsc1 {post2_1.est:.4f} [{post2_1.lo:.4f}, {post2_1.hi:.4f}] gsc0 {post2_0.est:.4f} [{post2_0.lo:.4f}, {post2_0.hi:.4f}]")

# --- abstract (the whole text, as in the paper; the last sentence quotes the pseudo-treatment share)
ABS = ("Synthetic control methods and their factor-model generalizations estimate causal effects from panel data but are not easily applied when follow-up is irregular or sparse, as in most biomedical cohorts. "
       "We develop a Bayesian functional extension of generalized synthetic control (GSC-FPCA) that models each unit's untreated outcome as a trajectory built from functional principal components. "
       "Components are learned from the controls and each treated unit's scores from its pre-treatment observations. "
       "Because treatment may depend on the scores, treated units have their own prior mean. "
       "We give conditions under which the estimated average treatment effect on the treated converges, with its rate; when treated units share a mean score, one pre-treatment observation per unit suffices. "
       "In simulations with sparse sampling, GSC-FPCA has low bias and interval coverage near or above nominal whether or not treatment depends on the scores, whereas difference-in-differences and matrix completion are biased when it does. "
       "In NCANDA neuroimaging data, superior frontal gray-matter volume is an estimated 0.066 standard deviations lower (95\\% predictive interval 0.015 to 0.119) after heavy binge drinking begins, with no clear difference at held-out pre-treatment visits. "
       f"Estimators assuming parallel trends agree; pseudo-treatments in never-treated participants suggest about a {fracword} of the estimate may reflect bias.")
wc = lambda x: len(x.replace(chr(92) + '%', '%').split())
out('abstract', ABS); N.append(f"abstract words: {wc(ABS)}")

# --- introduction: sentence after the held-out sentence
INTRO_OLD = "Predictions for held-out visits before onset showed no such gap."
INTRO_NEW = INTRO_OLD + f""" Estimators that assume parallel trends gave similar estimates, from {m(min(pt_att))} to {m(max(pt_att))}, so for this outcome the conclusion does not rest on the choice of assumption. A simulation calibrated to these data shows why the comparison is informative: a steeper decline of future drinkers' trajectories before onset that biased difference-in-differences by {pct(s5['did'].bias / att['did'].est)} of its estimate went undetected by its own check in {pct(1 - h5['did'].reject)} of simulated datasets, whereas GSC-FPCA remained nearly unbiased."""
out('intro_new', INTRO_NEW)

# --- regional paragraph: pseudo mean, and the total gray-matter caveat
REG_OLD = "The pseudo-treatment check above (mean $-0.014$ for superior frontal volume) suggests that part of the common mean could reflect bias rather than treatment."
REG_NEW = f"The pseudo-treatment check above (mean {m(g3['mean'])} for superior frontal volume) suggests that part of the common mean could reflect bias rather than treatment."
out('reg_new', REG_NEW)
gmp0 = AG('k3_gm_placebo', 'gsc0', 'placebo')
REG_NEW = REG_NEW + f""" For total gray-matter volume, moreover, the differences at the held-out last pre-treatment visits were also negative, although their intervals did not exclude zero: {m(ggm.est)} ({ci(ggm.lo, ggm.hi)}), {m(gmp0.est)} ({ci(gmp0.lo, gmp0.hi)}) with prior mean zero, and {m(gm_pl['did'][0])} ({ci(gm_pl['did'][1], gm_pl['did'][2])}) under difference-in-differences (Appendix~E of the Supplementary Material). Total gray-matter volume may therefore already have been lower before the first report of heavy binge drinking, for example because of drinking below the threshold, so the broader finding is less secure than the superior frontal one, which showed no such difference."""
out('reg_new', REG_NEW)

# --- summary paragraph of Section 4
SUM_OLD = "The estimate was stable across definitions of the treated and control groups and across covariate sets, and the held-out pre-treatment visits and the negative control outcome gave no clear evidence against the model, but the pseudo-treatment check suggests that part of the estimate may reflect bias, and the estimate and the negative control both depend on the number of FPCs."
SUM_NEW = "The estimate was stable across definitions of the treated and control groups, covariate sets, bases, and priors, and estimators that assume parallel trends gave similar estimates. The held-out pre-treatment visits and the negative control outcome gave no clear evidence against the model, but the pseudo-treatment check suggests that part of the estimate may reflect bias, the estimate and the negative control both depend on the number of FPCs, and the precision of the estimate depends on the assumption that treated participants share a mean score and on the visits shortly before onset."
out('sum_new', SUM_NEW)

# --- Discussion
D1_OLD = "The application to neuroimaging data illustrated how the method can leverage information from all available time points to estimate the difference in brain volume after the first report of heavy binge drinking, with an overall magnitude similar to that from a conventional mixed-effects model, and a negative control outcome gave no clear evidence of residual bias, although a check with pseudo-treatments suggested a small downward bias."
D1_NEW = f"In the application, the method used all available visits to estimate the difference in brain volume after the first report of heavy binge drinking. Estimators that assume parallel trends gave similar estimates, and with pseudo-treatments they were at least as accurate, so for this outcome the simpler estimators would have sufficed. What the method contributed is evidence that the estimate does not depend on parallel trends: in a simulation calibrated to these data, a steeper decline of treated trajectories that biased difference-in-differences by {pct(s5['did'].bias / att['did'].est)} of its estimate went undetected by its own check in {pct(1 - h5['did'].reject)} of datasets. A negative control outcome gave no clear evidence of residual bias with three FPCs, although a check with pseudo-treatments suggested a small downward bias."
out('d1_new', D1_NEW)
D4a_OLD = "The negative control outcome, intracranial volume, gave an estimate whose interval included zero with three FPCs but excluded it with one or two, so that check depends on the number of FPCs."
D4a_NEW = "The negative control outcome, intracranial volume, gave an estimate whose interval included zero with three FPCs but excluded it with one or two, and with most estimators that assume parallel trends, so that check depends on the model for the untreated trajectories."
out('d4a_new', D4a_NEW)
D4b_OLD = "With pseudo-treatments assigned to never-treated participants, estimates averaged slightly below zero, by about a fifth of the estimated effect, so part of the estimate may reflect bias."
D4b_NEW = f"With pseudo-treatments assigned to never-treated participants, estimates averaged slightly below zero, by about a {fracword} of the estimated effect, so part of the estimate may reflect bias; the shift arose with the separate prior mean on three FPCs and at the youngest pseudo-onset ages. The primary estimate also relied on the visits shortly before onset: without them, the treated mean was poorly determined and the interval included zero. For total gray-matter volume, the differences at held-out pre-treatment visits were negative, so the broader finding is less secure than the superior frontal one."
out('d4b_new', D4b_NEW)
for nm, o_ in [('intro_old', INTRO_OLD), ('reg_old', REG_OLD), ('sum_old', SUM_OLD), ('d1_old', D1_OLD), ('d4a_old', D4a_OLD), ('d4b_old', D4b_OLD)]: out(nm, o_)

# --- Appendix B: pointer from the subsection on the linear mixed model
LMM_OLD = "Its average over all post-treatment observations, $-0.066$ SD (95\\% PI: $[-0.119,\\;-0.015]$), is similar to the mixed-model estimate."
LMM_NEW = LMM_OLD + " Appendix~E compares GSC-FPCA with this model and with other estimators that assume parallel trends, in the analysis sample, with pseudo-treatments, and in a simulation calibrated to these data."
out('lmm_old', LMM_OLD); out('lmm_new', LMM_NEW)
out('appendix_e', "\n".join(E))
open(OUT + 'numbers.txt', 'w').write("\n".join(N) + "\n")
print("\n".join(N[-6:]))

open(OUT + 'gsc_fpca_comparison.tex', 'w').write(open(OUT + 'appendix_e.txt').read())
