# Tables and numbers for the method comparison (Appendix E): estimates in the analysis sample, held-out pre-treatment tests,
# pseudo-treatment calibration, and the simulation calibrated to the application. Reads res2/ (GSC-FPCA fits), res_cmp/
# (compare_real.R, pseudo_compare.R) and res_sim/ (sim_ncanda.R). Writes compare_out/*.csv and rows of the LaTeX tables.
dir.create("compare_out", showWarnings = FALSE)
neg <- function(x, d = 3) { v <- sprintf(paste0("%.", d, "f"), abs(x)); ifelse(x < 0 & as.numeric(v) != 0, paste0("$-$", v), v) }
ci <- function(a, b, d = 3) sprintf("[%s,\\;%s]", neg(a, d), neg(b, d))
gsc <- function(label, method = "gsc1", bin = "all") { f <- file.path("res2", paste0(label, "_att.csv")); if (!file.exists(f)) return(NULL); a <- read.csv(f); a <- a[a$method == method & a$bin == bin, ]; if (nrow(a)) a else NULL }
labs <- c(lme_paper = "Linear mixed model, all visits", lme_spline = "Spline mixed model, all visits", did = "Difference-in-differences by imputation",
          mm_ri = "Mixed-model imputation, random intercept", mm_rs = "Mixed-model imputation, random intercept and slope",
          gsc_k1 = "GSC-FPCA, one FPC", gsc_k3_mean0 = "GSC-FPCA, three FPCs, prior mean zero", gsc_k3 = "GSC-FPCA, three FPCs (primary)")
ord <- names(labs)

# ---- analysis sample: ATT and held-out pre-treatment visits ----
real <- read.csv("res_cmp/real_sf_bilat.csv"); real$lo <- real$est - 1.96 * real$se; real$hi <- real$est + 1.96 * real$se
g <- function(label, method, kind, bin = "all", nm) { a <- gsc(label, method, bin); if (is.null(a)) return(NULL); data.frame(method = nm, bin = "all", n = a$n, units = a$units, est = a$est, se = a$pred_sd, kind = kind, outcome = "sf_bilat", sc = a$sc, lo = a$lo, hi = a$hi) }
prim <- read.csv("out_final_k3/att_table.csv"); prim <- prim[prim$label == "all post-exposure", ]
real <- rbind(real,
  g("primary_s1", "gsc1", "att", nm = "gsc_k1"), g("k3_s1", "gsc0", "att", nm = "gsc_k3_mean0"),
  data.frame(method = "gsc_k3", bin = "all", n = prim$n, units = prim$units, est = prim$est, se = prim$pred_sd, kind = "att", outcome = "sf_bilat", sc = prim$sc, lo = prim$pred_lo, hi = prim$pred_hi),
  g("placebo", "gsc1", "placebo1", "placebo", "gsc_k1"), g("k3_placebo", "gsc0", "placebo1", "placebo", "gsc_k3_mean0"), g("k3_placebo", "gsc1", "placebo1", "placebo", "gsc_k3"),
  g("k1_placebo2", "gsc1", "placebo2", "placebo", "gsc_k1"), g("k3_placebo2", "gsc0", "placebo2", "placebo", "gsc_k3_mean0"), g("k3_placebo2", "gsc1", "placebo2", "placebo", "gsc_k3"))
write.csv(real, "compare_out/real_sf.csv", row.names = FALSE)

# ---- pseudo-treatments ----
pc <- do.call(rbind, lapply(list.files("res_cmp", pattern = "^pc_.*rds$", full.names = TRUE), readRDS)); pc <- pc[pc$bin == "all", ]
pc$lo <- pc$est - 1.96 * pc$se; pc$hi <- pc$est + 1.96 * pc$se
getp <- function(pat, method, nm, oc = "sf_bilat") { fs <- list.files("res2", pattern = pat, full.names = TRUE); if (!length(fs)) return(NULL)
  do.call(rbind, lapply(fs, function(f) { a <- readRDS(f)$att; a <- a[a$method == method & a$bin == "all", ]; data.frame(method = nm, bin = "all", n = a$n, units = a$units, est = a$est, se = a$pred_sd, r = as.numeric(sub(".*_(\\d+)\\.rds$", "\\1", f)), outcome = oc, lo = a$lo, hi = a$hi) })) }
pg <- rbind(getp("^pf1_\\d+\\.rds$", "gsc1", "gsc_k1"), getp("^pf3_\\d+\\.rds$", "gsc0", "gsc_k3_mean0"), getp("^pf3_\\d+\\.rds$", "gsc1", "gsc_k3"),
            getp("^pficv_\\d+\\.rds$", "gsc1", "gsc_k3", "sri24_icv_brain_volume"), getp("^pficv_\\d+\\.rds$", "gsc0", "gsc_k3_mean0", "sri24_icv_brain_volume"))
pp <- rbind(pc[, names(pg)], pg)
Rg <- max(pg$r[pg$method == "gsc_k3" & pg$outcome == "sf_bilat"]); pp <- pp[pp$outcome != "sf_bilat" | pp$r <= Rg, ]   # the same assignments for every estimator
write.csv(pp, "compare_out/pseudo_all.csv", row.names = FALSE)
sm <- function(z) data.frame(R = nrow(z), mean = mean(z$est), mcse = sd(z$est) / sqrt(nrow(z)), sd = sd(z$est), mean_se = mean(z$se), cover = mean(z$lo <= 0 & z$hi >= 0), rej_neg = mean(z$hi < 0), rej_pos = mean(z$lo > 0))
ps <- do.call(rbind, lapply(split(pp[!is.na(pp$est), ], list(pp$method[!is.na(pp$est)], pp$outcome[!is.na(pp$est)]), drop = TRUE), function(z) cbind(method = z$method[1], outcome = z$outcome[1], sm(z))))
write.csv(ps, "compare_out/pseudo_summary.csv", row.names = FALSE)
print(ps[order(ps$outcome, match(ps$method, ord)), ], digits = 3, row.names = FALSE)

# share of pseudo-estimates at or below the estimate in the analysis sample
att <- real[real$kind == "att", ]; sf <- pp[pp$outcome == "sf_bilat", ]
pl <- sapply(ord, function(m) { z <- sf$est[sf$method == m]; e <- att$est[att$method == m]; if (!length(z) || !length(e)) NA else mean(z <= e) })
cat("\nshare of pseudo-estimates at or below the estimate, by estimator:\n"); print(round(pl, 3))

# ---- rows of the comparison table ----
cell <- function(x) if (is.null(x) || !nrow(x)) "--" else sprintf("%s %s", neg(x$est), ci(x$lo, x$hi))
rows <- character()
for (m in ord) { a <- att[att$method == m, ]; p1 <- real[real$kind == "placebo1" & real$method == m & real$bin == "all", ]; p2 <- real[real$kind == "placebo2" & real$method == m & real$bin == "all", ]
  s <- ps[ps$method == m & ps$outcome == "sf_bilat", ]
  rows <- c(rows, sprintf("%s & %s & %s & %s & %s & %.3f & %.3f & %.2f \\\\", labs[m], cell(a), cell(p1), cell(p2), neg(s$mean), s$sd, s$mean_se, s$cover)) }
writeLines(rows, "compare_out/tab_compare_rows.tex")
ocs <- c(sf_bilat = "Superior frontal gray matter", sri24_icv_brain_gm = "Total gray matter", sri24_icv_brain_wm = "White matter", sri24_icv_brain_volume = "Intracranial volume")
rows2 <- character()
for (m in ord) { cells <- sapply(names(ocs), function(o) { s <- ps[ps$method == m & ps$outcome == o, ]; if (!nrow(s)) "--" else sprintf("%s & %.2f", neg(s$mean), s$cover) }); rows2 <- c(rows2, sprintf("%s & %s \\\\", labs[m], paste(cells, collapse = " & "))) }
writeLines(rows2, "compare_out/tab_pseudo_outcomes_rows.tex")

# ---- simulation calibrated to the application ----
fs <- list.files("res_sim", pattern = "^sim_d.*rds$", full.names = TRUE)
if (length(fs)) { x <- do.call(rbind, lapply(fs, readRDS)); x <- x[x$bin == "all" & !is.na(x$est), ]
  has <- unique(x[x$method == "gsc_k3", c("delta", "r")]); x <- merge(x, has)                 # replicates analyzed by every estimator
  ss <- do.call(rbind, lapply(split(x, list(x$method, x$kind, x$delta), drop = TRUE), function(z) data.frame(delta = z$delta[1], kind = z$kind[1], method = z$method[1], R = nrow(z), bias = mean(z$est), mcse = sd(z$est) / sqrt(nrow(z)), sd = sd(z$est), rmse = sqrt(mean(z$est^2)), mean_se = mean(z$se), cover = mean(z$lo <= 0 & z$hi >= 0), reject = mean(z$lo > 0 | z$hi < 0), power = mean(z$hi - 0.066 < 0))))
  write.csv(ss, "compare_out/sim_summary.csv", row.names = FALSE)
  print(ss[order(ss$delta, ss$kind, match(ss$method, ord)), ], digits = 3, row.names = FALSE)
  rows3 <- character()
  for (dl in sort(unique(ss$delta))) { rows3 <- c(rows3, sprintf("\\multicolumn{6}{l}{\\emph{%s}} \\\\", if (dl == 0) "No selection" else sprintf("Treated trajectories decline %.1f SD more steeply", dl)))
    for (m in ord) { a <- ss[ss$delta == dl & ss$kind == "att" & ss$method == m, ]; if (!nrow(a)) next; p <- ss[ss$delta == dl & ss$kind == "placebo" & ss$method == m, ]
      rows3 <- c(rows3, sprintf("%s & %s & %.3f & %.2f & %.2f & %s \\\\", labs[m], neg(a$bias), a$sd, a$cover, if (dl == 0) a$power else NA, if (nrow(p)) sprintf("%.2f", p$reject) else "--")) } }
  writeLines(rows3, "compare_out/tab_sim_rows.tex") }

# ---- pseudo-treatment estimates by bin, for the diagnosis of the pseudo-treatment bias ----
getb <- function(pat, set) { fs <- list.files("res2", pattern = pat, full.names = TRUE); if (!length(fs)) return(NULL)
  do.call(rbind, lapply(fs, function(f) { a <- readRDS(f)$att; data.frame(set = set, r = as.numeric(sub(".*_(\\d+)\\.rds$", "\\1", f)), a[, c("method", "bin", "n", "units", "est", "lo", "hi", "post_sd", "pred_sd")]) })) }
pb <- rbind(getb("^pf3_\\d+\\.rds$", "k3"), getb("^pf1_\\d+\\.rds$", "k1"), getb("^pf2_\\d+\\.rds$", "k2"), getb("^pfsy_\\d+\\.rds$", "k3_siteyear"), getb("^pfba_\\d+\\.rds$", "k3_baseage"), getb("^pf3L_\\d+\\.rds$", "k3_long"))
write.csv(pb, "compare_out/pseudo_bins.csv", row.names = FALSE)
bs <- aggregate(cbind(est, pred_sd, cover = as.numeric(lo <= 0 & hi >= 0), n) ~ set + method + bin, data = pb, FUN = mean)
sds <- aggregate(est ~ set + method + bin, data = pb, FUN = sd); names(sds)[4] <- "sd"; cnt <- aggregate(est ~ set + method + bin, data = pb, FUN = length); names(cnt)[4] <- "R"
bs <- merge(merge(bs, sds), cnt); write.csv(bs, "compare_out/pseudo_bins_summary.csv", row.names = FALSE)
