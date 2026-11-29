# Rows and numbers for the analyses of queue_revision.R: further rows of the sensitivity table, the ATT by time since the
# onset visit, and the held-out-visit checks. Reads res2/*_att.csv and res2/*.rds. Writes compare_out/.
dir.create("compare_out", showWarnings = FALSE)
neg <- function(x, d = 3) { v <- sprintf(paste0("%.", d, "f"), abs(x)); ifelse(x < 0 & as.numeric(v) != 0, paste0("$-$", v), v) }
ci <- function(a, b, d = 3) sprintf("[%s,\\;%s]", neg(a, d), neg(b, d))
att <- function(label, method = "gsc1", bin = "all") { f <- file.path("res2", paste0(label, "_att.csv")); if (!file.exists(f)) return(NULL); a <- read.csv(f); a <- a[a$method == method & a$bin == bin, ]; if (nrow(a)) a else NULL }
meta <- function(label) { f <- file.path("res2", paste0(label, ".rds")); if (file.exists(f)) readRDS(f)$meta else NULL }
specs <- list(
  list("\\emph{Basis}", NULL),
  list("Knots at 14.25, 16.5, and 18.75 years", "k3_knots_eq"), list("One interior knot ($q=5$)", "k3_q5"), list("Two interior knots ($q=6$)", "k3_q6"), list("Five interior knots ($q=9$)", "k3_q9"),
  list("Components learned from untreated visits to age 25", "k3_fit25"),
  list("\\emph{Priors}", NULL),
  list("$c=10$", "k3_c10"), list("$c=100$", "k3_c100"), list("$\\pi_1=\\pi_2=0.001$", "k3_eta001"), list("$\\pi_1=\\pi_2=1$", "k3_eta1"),
  list("\\emph{Covariates and controls}", NULL),
  list("White as the reference race category", "k3_raceref"), list("Race with constant coefficients", "k3_racec"), list("Baseline age added", "k3_baseage"),
  list("Excluding controls with a report at a visit without imaging", "k3_ctl_strict"),
  list("\\emph{Prior mean of treated scores}", NULL),
  list("Depends on age at onset", "k3_nu_onset"), list("Depends on age at onset, baseline age, and number of pre-treatment visits", "k3_nu_design"))
rows <- character(); num <- list()
for (sp in specs) {
  if (is.null(sp[[2]])) { rows <- c(rows, sprintf("\\multicolumn{4}{l}{%s} \\\\", sp[[1]])); next }
  a <- att(sp[[2]]); m <- meta(sp[[2]]); if (is.null(a)) { rows <- c(rows, sprintf("%s & -- & -- & -- \\\\", sp[[1]])); next }
  rows <- c(rows, sprintf("%s & %d/%d/%d & %s %s & -- \\\\", sp[[1]], m$Ntr, m$Nco, a$n, neg(a$est), ci(a$lo, a$hi)))
  num[[sp[[2]]]] <- data.frame(label = sp[[2]], Ntr = m$Ntr, Nco = m$Nco, n = a$n, est = a$est, lo = a$lo, hi = a$hi, pred_sd = a$pred_sd, gsc0 = att(sp[[2]], "gsc0")$est)
}
writeLines(rows, "compare_out/tab_sens_new_rows.tex"); num <- do.call(rbind, num); write.csv(num, "compare_out/sens_new.csv", row.names = FALSE); print(num, digits = 3, row.names = FALSE)
for (l in c("k3_knots_eq", "k3_q5", "k3_q6", "k3_q9")) { f <- file.path("res2", paste0(l, ".rds")); if (file.exists(f)) { r <- readRDS(f); cat(l, "knots (years):", round(r$meta$rng_lo + r$knots * (r$meta$rng_hi - r$meta$rng_lo), 2), "\n") } }

# ATT by time since the onset visit, unit-weighted ATT
b <- att("k3_bins", bin = "all"); if (!is.null(b)) {
  bins <- c("onset visit", "onset +1", "onset +2", "onset +3", "onset +4 or more", "after the onset visit", "all", "all, unit-weighted")
  labs <- c("Onset visit", "One year later", "Two years later", "Three years later", "Four or more years later", "All visits after the onset visit", "All post-treatment visits", "All, participants weighted equally")
  x <- do.call(rbind, lapply(bins, function(bn) att("k3_bins", bin = bn))); x$lab <- labs[match(x$bin, bins)]
  write.csv(x, "compare_out/onset_bins.csv", row.names = FALSE)
  writeLines(sprintf("%s & $%d$ & $%d$ & %s & %s & $%.0f$ \\\\", x$lab, x$n, x$units, neg(x$est), ci(x$lo, x$hi), x$est * x$sc), "compare_out/tab_onset_rows.tex")
  print(x[, c("lab", "n", "units", "est", "lo", "hi")], digits = 3, row.names = FALSE)
}
# held-out visits: one and two deep, with both prior means; post-treatment visits predicted without them
pl <- do.call(rbind, lapply(c("k3_placebo1b", "k3_placebo2", "k1_placebo2", "placebo", "k3_gm_placebo", "k3_wm_placebo"), function(l) { f <- file.path("res2", paste0(l, "_att.csv")); if (!file.exists(f)) return(NULL); a <- read.csv(f); a[, c("label", "method", "bin", "n", "units", "est", "lo", "hi", "pred_sd", "sc")] }))
if (!is.null(pl)) { write.csv(pl, "compare_out/heldout.csv", row.names = FALSE); print(pl, digits = 3, row.names = FALSE) }
# number of FPCs for intracranial volume
lo <- lapply(1:4, function(q) { f <- sprintf("res2/icv_loo_k%d.rds", q); if (file.exists(f)) readRDS(f) else NULL })
if (!any(sapply(lo, is.null))) { source("../method/loo_cut.R")
  cat("ICV elpd by k:", round(sapply(lo, function(r) r$loo$elpd), 1), "\n")
  for (q in 1:3) { d <- elpd_diff(lo[[q + 1]]$loo, lo[[q]]$loo); cat(sprintf("ICV k=%d minus k=%d: %.1f (SE %.1f), %.1f SE | high Pareto k: %d\n", q + 1, q, d[1], d[2], d[1] / d[2], sum(lo[[q + 1]]$loo$pareto_k > 0.7))) }
  for (q in 1:4) { a <- lo[[q]]$att; a <- a[a$method == "gsc1" & a$bin == "all", ]; cat(sprintf("ICV k=%d ATT %.4f (%.3f, %.3f)\n", q, a$est, a$lo, a$hi)) }
}
# change between ages 15 and 21 of the mean trajectory of treated participants relative to controls, f(t)'nu
f <- "res2/k3_bins.rds"; if (file.exists(f)) { r <- readRDS(f); g <- round(r$age_grid, 2); i15 <- which(g == 15); i21 <- which(g == 21); i18 <- which(g == 18); i12 <- which(g == 12)
  dd <- r$NuF[, i21] - r$NuF[, i15]; d2 <- r$NuF[, i21] - r$NuF[, i18]; d3 <- r$NuF[, i18] - r$NuF[, i12]
  nf <- data.frame(what = c("21 minus 15", "21 minus 18", "18 minus 12", paste("at", g)), mean = c(mean(dd), mean(d2), mean(d3), colMeans(r$NuF)), lo = c(quantile(dd, .025), quantile(d2, .025), quantile(d3, .025), apply(r$NuF, 2, quantile, .025)), hi = c(quantile(dd, .975), quantile(d2, .975), quantile(d3, .975), apply(r$NuF, 2, quantile, .975)),
                   p_below_m012 = c(mean(dd < -0.12), NA, NA, rep(NA, length(g))))
  write.csv(nf, "compare_out/nuf.csv", row.names = FALSE); print(nf, digits = 3, row.names = FALSE) }
