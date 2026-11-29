# The comparison estimators of compare_methods.R on the pseudo-treatment assignments of queue_pseudo.R (same seeds, so the same
# pseudo-treated participants and pseudo-onsets as the GSC-FPCA fits). Usage: Rscript pseudo_compare.R <outcome> <first> <last>
args <- commandArgs(TRUE); oc <- args[1]; first <- as.numeric(args[2]); last <- as.numeric(args[3])
suppressMessages(source("app2_core.R")); source("compare_methods.R")
nc_t <- c("sexF", "race_labelBlack", "race_labelAsian", "race_labelWhite")
covs <- if (grepl("^sri24_icv_brain_(volume|wm|csf)$", oc)) nc_t else cov_base
dir.create("res_cmp", showWarnings = FALSE)
for (r in first:last) {
  f <- file.path("res_cmp", sprintf("pc_%s_%03d.rds", oc, r)); if (file.exists(f)) next
  d <- run_app(list(label = "t", outcome = oc, covs_t = covs, fake = TRUE, seed = 9000 + r, data_only = TRUE))
  set.seed(700000 + r)
  x <- rbind(did_impute(d, covs = covs, B = 200), lme_paper(d, covs = covs), lme_spline(d, covs = covs), mm_impute(d, covs = covs, slope = FALSE), mm_impute(d, covs = covs, slope = TRUE))
  attributes(x)[c("resid", "boot")] <- NULL; x$r <- r; x$outcome <- oc
  saveRDS(x, f)
}
cat("done", oc, first, last, "\n")
