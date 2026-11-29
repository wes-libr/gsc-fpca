# Further analyses of the empirical example for the revision of 29 November 2026: held-out visits two deep, basis and prior
# sensitivity, components learned to age 25, race coded differently, stricter controls, and placebo fits for total gray and
# white matter. Run with: Rscript queue_revision.R <worker>
source("app2_core.R"); stopifnot(defaults$discont == "itt")
dir.create("claims_revision", showWarnings = FALSE); dir.create("res2", showWarnings = FALSE)
base_t <- c("icv_baseline", "sexF", "race_labelBlack", "race_labelAsian", "race_labelWhite")
nc_t <- c("sexF", "race_labelBlack", "race_labelAsian", "race_labelWhite")
specs <- list(); add <- function(...) specs[[length(specs) + 1]] <<- list(...)
add(label = "k3_placebo2", Q = 3, placebo = 2); add(label = "k1_placebo2", Q = 1, placebo = 2)
add(label = "k3_bins", Q = 3, seed = 20264104, nloop = 5500, burnin = 500, age_bins = TRUE, onset_bins = TRUE, unit_weighted = TRUE)   # same chain as k3_s1, with further bins
add(label = "k3_placebo1b", Q = 3, placebo = TRUE)   # repeats k3_placebo, adding the post-treatment visits predicted without the held-out visit
add(label = "k3_q5", Q = 3, nknots = 1); add(label = "k3_q6", Q = 3, nknots = 2)
add(label = "k3_q9", Q = 3, knots = (1:5) / 6)   # five knots, equally spaced: the placement rule from the observed times puts the fifth knot outside the range
add(label = "k3_knots_eq", Q = 3, knots = c(.25, .5, .75))   # knots at the quartiles of the age range (14.25, 16.5, 18.75 years)
add(label = "k3_fit25", Q = 3, fit_amax = 25)
add(label = "k3_raceref", Q = 3, covs_t = c("icv_baseline", "sexF", "race_labelBlack", "race_labelAsian", "race_labelOther"))
add(label = "k3_racec", Q = 3, covs_t = c("icv_baseline", "sexF"), covs_c = c("race_labelBlack", "race_labelAsian", "race_labelWhite"))
add(label = "k3_c10", Q = 3, c_omega = 10); add(label = "k3_c100", Q = 3, c_omega = 100)
add(label = "k3_eta001", Q = 3, eta = c(0.001, 0.001)); add(label = "k3_eta1", Q = 3, eta = c(1, 1))
add(label = "k3_ctl_strict", Q = 3, controls = "strict")
M$base_age_c <- M$base_age; assign("M", M, envir = globalenv())
add(label = "k3_baseage", Q = 3, covs_t = c(base_t, "base_age_c"))
add(label = "k3_nu_onset", Q = 3, nu_covs = "onset"); add(label = "k3_nu_design", Q = 3, nu_covs = c("onset", "base", "npre"))
add(label = "k3_gm_placebo", Q = 3, outcome = "sri24_icv_brain_gm", placebo = TRUE)
add(label = "k3_wm_placebo", Q = 3, outcome = "sri24_icv_brain_wm", covs_t = nc_t, placebo = TRUE)
add(label = "k1_gm", Q = 1, outcome = "sri24_icv_brain_gm"); add(label = "k1_wm", Q = 1, outcome = "sri24_icv_brain_wm", covs_t = nc_t)
for (q in 1:4) add(label = sprintf("icv_loo_k%d", q), Q = q, outcome = "sri24_icv_brain_volume", covs_t = nc_t, psloo = 1, nloop = 3500, burnin = 500)
for (sp in specs) {
  f <- file.path("res2", paste0(sp$label, ".rds"))
  if (file.exists(f)) next
  if (!dir.create(file.path("claims_revision", sp$label), showWarnings = FALSE)) next
  t0 <- Sys.time()
  r <- tryCatch(run_app(sp), error = function(e) { cat("ERROR", sp$label, conditionMessage(e), "\n"); NULL })
  if (!is.null(r)) {
    a <- r$att[r$att$method == "gsc1" & r$att$bin %in% c("all", "placebo"), ]
    cat(format(Sys.time(), "%H:%M:%S"), sp$label, "N", r$meta$Ntr, r$meta$Nco, "post", a$n, "secs", round(as.numeric(difftime(Sys.time(), t0, units = "secs"))), "ATT", round(a$est, 4), "(", round(a$lo, 3), round(a$hi, 3), ")", if (!is.null(r$loo)) paste("elpd", round(r$loo$elpd, 1)) else "", "\n")
  }
}
cat("queue finished\n")
