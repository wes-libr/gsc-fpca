# Pseudo-treatment (placebo-in-space) fits for the method comparison of Section 4: never-treated participants are given
# pseudo-onsets drawn from the onset ages of the treated, as in the 50 assignments of queue_first_onset_k3.R (same seeds, so
# assignments 1 to 50 repeat those fits), extended to more assignments (200 in the paper), with one and three FPCs. compare_methods.R applies
# the other estimators to the same assignments. Run with: Rscript queue_pseudo.R <worker> [first] [last] [set]
args <- commandArgs(TRUE); first <- if (length(args) >= 2) as.numeric(args[2]) else 1; last <- if (length(args) >= 3) as.numeric(args[3]) else 500
set <- if (length(args) >= 4) args[4] else "base"
source("app2_core.R"); stopifnot(defaults$discont == "itt")
dir.create("claims_pseudo", showWarnings = FALSE); dir.create("res2", showWarnings = FALSE)
specs <- list(); add <- function(...) specs[[length(specs) + 1]] <<- list(...)
if (set == "base") for (r in first:last) {
  add(label = sprintf("pf3_%03d", r), Q = 3, fake = TRUE, seed = 9000 + r, nloop = 1000, burnin = 500, age_bins = TRUE)
  add(label = sprintf("pf1_%03d", r), Q = 1, fake = TRUE, seed = 9000 + r, nloop = 1000, burnin = 500, age_bins = TRUE)
}
if (set == "k2") for (r in first:last) add(label = sprintf("pf2_%03d", r), Q = 2, fake = TRUE, seed = 9000 + r, nloop = 1000, burnin = 500, age_bins = TRUE)
if (set == "long") for (r in first:last) add(label = sprintf("pf3L_%03d", r), Q = 3, fake = TRUE, seed = 9000 + r, nloop = 5500, burnin = 500, age_bins = TRUE)   # longer chains, to check that 1,000 iterations suffice
if (set == "icv") for (r in first:last) add(label = sprintf("pficv_%03d", r), Q = 3, fake = TRUE, seed = 9000 + r, nloop = 1000, burnin = 500, outcome = "sri24_icv_brain_volume", covs_t = c("sexF", "race_labelBlack", "race_labelAsian", "race_labelWhite"))
if (set == "baseage") {
  # baseline age (the accelerated-cohort variable) as a further baseline covariate with an age-varying coefficient
  M$base_age_c <- M$base_age; assign("M", M, envir = globalenv())
  for (r in first:last) add(label = sprintf("pfba_%03d", r), Q = 3, fake = TRUE, seed = 9000 + r, nloop = 1000, burnin = 500, age_bins = TRUE, covs_t = c(defaults$covs_t, "base_age_c"))
}
if (set == "siteyear") {
  # a level for each site in each study year, as in scanner_check/refit_siteyear.R
  M$wave <- M$visit - 1
  o0 <- modifyList(defaults, list(outcome = "sri24_icv_brain_volume")); d0 <- prep_data(o0)
  ever <- tapply(d0$binge12, d0$id, max); ctl0 <- d0[ever[as.character(d0$id)] == 0, ]
  cells <- list()
  for (s in c("A", "B", "C", "D", "E")) {
    w <- sort(unique(d0$visit[d0$site == s] - 1)); n <- sapply(w, function(k) sum(ctl0$site == s & ctl0$visit - 1 == k))
    grp <- integer(length(w)); g <- 0
    for (j in seq_along(w)) { if (j == 1 || n[j] >= 10) g <- g + 1; grp[j] <- g }
    cells[[s]] <- data.frame(site = s, wave = w, n_ctl = n, cell = paste0("sy_", s, grp))
  }
  cells <- do.call(rbind, cells)
  cell_of <- cells$cell[match(paste(M$site, M$wave), paste(cells$site, cells$wave))]
  lv <- setdiff(unique(cells$cell), "sy_E1")
  for (c in lv) M[[c]] <- as.numeric(!is.na(cell_of) & cell_of == c)
  assign("M", M, envir = globalenv())
  for (r in first:last) add(label = sprintf("pfsy_%03d", r), Q = 3, fake = TRUE, seed = 9000 + r, nloop = 1000, burnin = 500, age_bins = TRUE, covs_c = lv)
}
for (sp in specs) {
  f <- file.path("res2", paste0(sp$label, ".rds"))
  if (file.exists(f)) next
  if (!dir.create(file.path("claims_pseudo", sp$label), showWarnings = FALSE)) next
  t0 <- Sys.time()
  r <- tryCatch(run_app(sp), error = function(e) { cat("ERROR", sp$label, conditionMessage(e), "\n"); NULL })
  if (!is.null(r)) {
    a <- r$att[r$att$method == "gsc1" & r$att$bin == "all", ]
    cat(format(Sys.time(), "%H:%M:%S"), sp$label, "N", r$meta$Ntr, r$meta$Nco, "post", a$n, "secs", round(as.numeric(difftime(Sys.time(), t0, units = "secs"))), "ATT", round(a$est, 4), "(", round(a$lo, 3), round(a$hi, 3), ")\n")
  }
}
cat("queue finished\n")
