# Method comparison on the analysis sample: ATT overall and by year, and held-out pre-treatment (placebo) tests, for the
# estimators of compare_methods.R. GSC-FPCA results are read from res2/. Usage: Rscript compare_real.R [outcome]
args <- commandArgs(TRUE); oc <- if (length(args)) args[1] else "sf_bilat"
suppressMessages(source("app2_core.R")); source("compare_methods.R")
nc_t <- c("sexF", "race_labelBlack", "race_labelAsian", "race_labelWhite")
covs <- if (grepl("^sri24_icv_brain_(volume|wm|csf)$", oc)) nc_t else cov_base
set.seed(20261129)
d <- run_app(list(label = "t", outcome = oc, covs_t = covs, data_only = TRUE))
d1 <- run_app(list(label = "t", outcome = oc, covs_t = covs, placebo = TRUE, data_only = TRUE))
d2 <- run_app(list(label = "t", outcome = oc, covs_t = covs, placebo = 2, data_only = TRUE))
run <- function(dd, pl, B = 1000) { x <- rbind(did_impute(dd, pl, covs = covs, B = B), lme_paper(dd, pl, covs = covs), lme_spline(dd, pl, covs = covs), mm_impute(dd, pl, covs = covs, slope = FALSE), mm_impute(dd, pl, covs = covs, slope = TRUE)); attributes(x)[c("resid", "boot")] <- NULL; x }
a <- run(d, FALSE); a$kind <- "att"; p1 <- run(d1, TRUE); p1$kind <- "placebo1"; p2 <- run(d2, TRUE); p2$kind <- "placebo2"
x <- rbind(a, p1, p2); x$outcome <- oc; x$sc <- sd(d[[oc]]) # sd over analysis rows
dir.create("res_cmp", showWarnings = FALSE); write.csv(x, file.path("res_cmp", sprintf("real_%s.csv", oc)), row.names = FALSE)
print(x[, c("kind", "method", "bin", "n", "units", "est", "se")], digits = 3, row.names = FALSE)
