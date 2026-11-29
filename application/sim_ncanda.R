# Simulation calibrated to the NCANDA application (Appendix E). Outcomes are generated from the fitted three-FPC model of the
# primary analysis (posterior means of the mean function, covariate functions, covariance function and error variance, saved by
# run_app(..., keep_fit = TRUE)), at the actual visit ages, covariates, treated participants and onset ages of the analysis
# sample. There is no treatment effect. Treated participants' scores have mean nu, chosen so that their mean trajectory
# declines by `delta` (in SD of the latent between-person variation in that decline) more than the controls' between ages 15
# and 21; delta = 0 is no selection. Each dataset is analyzed with GSC-FPCA (three FPCs, both prior means), and with the
# estimators of compare_methods.R, including their held-out pre-treatment (placebo) tests.
# Usage: Rscript sim_ncanda.R <delta> <first> <last> [gsc: 1 or 0]
args <- commandArgs(TRUE); delta <- as.numeric(args[1]); first <- as.numeric(args[2]); last <- as.numeric(args[3]); do_gsc <- length(args) < 4 || args[4] == "1"
suppressMessages(source("app2_core.R")); source("compare_methods.R")
fs <- readRDS("res2/k3_keep.rds")$fitsum; rows <- fs$rows; K <- nrow(fs$phi_cont)
col_of <- function(age2) round(age2, 3) * 1000 + 1
Pm <- fs$phi_cont[, col_of(rows$age2), drop = FALSE]                                  # K x rows
eta <- as.vector(crossprod(Pm, fs$mu)); for (j in seq_along(fs$covs_t)) eta <- eta + rows[[fs$covs_t[j]]] * as.vector(crossprod(Pm, fs$Gam[, j]))
ev <- eigen(fs$Sig, symmetric = TRUE); W <- ev$vectors[, 1:3] %*% diag(sqrt(ev$values[1:3])); Sig3 <- W %*% t(W)   # rank-three covariance of the deviations
a2 <- function(age) (age - fs$rng[1]) / (fs$rng[2] - fs$rng[1])
g <- fs$phi_cont[, col_of(a2(21))] - fs$phi_cont[, col_of(a2(15))]                    # change of a deviation from age 15 to 21
sd_lat <- sqrt(as.numeric(t(g) %*% Sig3 %*% g))
m_shift <- -delta * sd_lat * as.vector(Sig3 %*% g) / as.numeric(t(g) %*% Sig3 %*% g)  # g'm = -delta * sd_lat
ids <- unique(rows$id); pos <- match(rows$id, ids); tr <- ids %in% unique(rows$id[rows$binge12 == 1])
key <- match(paste(rows$id, rows$visit), paste(M$id, M$visit)); stopifnot(!anyNA(key))
dir.create("res_sim", showWarnings = FALSE); tag <- sprintf("d%03d", round(100 * delta))
if (first == 1) cat("latent SD of the change in deviation from 15 to 21:", round(sd_lat, 4), "| treated mean shift at 15, 18, 21:", round(sapply(c(15, 18, 21), function(a) sum(fs$phi_cont[, col_of(a2(a))] * m_shift)), 4), "\n")
for (r in first:last) {
  f <- file.path("res_sim", sprintf("sim_%s_%03d.rds", tag, r)); if (file.exists(f)) next
  set.seed(5000000 + 1000 * round(100 * delta) + r)
  A <- matrix(rnorm(3 * length(ids)), 3); Wi <- W %*% A; Wi[, tr] <- Wi[, tr] + m_shift
  y <- eta + colSums(Pm * Wi[, pos, drop = FALSE]) + rnorm(nrow(rows), 0, sqrt(fs$sigma2))
  M$sim_y <- NA; M$sim_y[key] <- fs$center + fs$sc * y; assign("M", M, envir = globalenv())
  d <- run_app(list(label = "t", outcome = "sim_y", data_only = TRUE)); stopifnot(nrow(d) == nrow(rows))
  dp <- run_app(list(label = "t", outcome = "sim_y", placebo = TRUE, data_only = TRUE))
  k <- sd(M$sim_y[key]) / fs$sc                                                      # back to the SD of the real outcome
  x <- rbind(did_impute(d, B = 200), lme_paper(d), lme_spline(d), mm_impute(d, slope = FALSE), mm_impute(d, slope = TRUE))
  attributes(x)[c("resid", "boot")] <- NULL; x$kind <- "att"
  p <- rbind(did_impute(dp, TRUE, B = 200)[1, ], mm_impute(dp, TRUE, slope = FALSE)[1, ], mm_impute(dp, TRUE, slope = TRUE)[1, ]); attributes(p)[c("resid", "boot")] <- NULL; p$kind <- "placebo"
  x <- rbind(x, p); x$lo <- x$est - 1.96 * x$se; x$hi <- x$est + 1.96 * x$se
  if (do_gsc) {
    rr <- run_app(list(label = sprintf("sim_%s_%03d", tag, r), outcome = "sim_y", Q = 3, nloop = 1000, burnin = 500, seed = 6000000 + r))
    a <- rr$att[rr$att$bin %in% c("all", "year 1", "year 2", "year 3"), ]
    x <- rbind(x, data.frame(method = ifelse(a$method == "gsc1", "gsc_k3", "gsc_k3_mean0"), bin = a$bin, n = a$n, units = a$units, est = a$est, se = a$pred_sd, kind = "att", lo = a$lo, hi = a$hi))
    file.remove(file.path("res2", sprintf("sim_%s_%03d.rds", tag, r)), file.path("res2", sprintf("sim_%s_%03d_att.csv", tag, r)))
  }
  for (v in c("est", "se", "lo", "hi")) x[[v]] <- x[[v]] * k
  x$r <- r; x$delta <- delta; saveRDS(x, f)
}
cat("done", delta, first, last, "\n")
