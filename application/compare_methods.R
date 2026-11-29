# Other estimators of the ATT, applied to the analysis data that GSC-FPCA uses (run_app(..., data_only = TRUE) in
# app2_core.R), for the method comparison of Section 4 and Appendix E. Every estimator gets the same covariates as
# GSC-FPCA: a smooth mean in age, and baseline intracranial volume, sex and race with effects that vary smoothly with age.
#
#   did        difference-in-differences by imputation (Borusyak, Jaravel and Spiess, 2024): participant effects, the mean
#              and covariate curves, fit to untreated visits; cluster bootstrap for the standard error
#   lme_paper  the linear mixed model of Table S5: one coefficient for treatment, linear in visit, fit to all visits
#   lme_spline one coefficient for treatment with the spline mean and covariate curves, random intercept and slope, all visits
#   mm_ri      mixed-model imputation: random intercept, fit to untreated visits, best linear unbiased prediction afterward
#   mm_rs      the same with a random intercept and slope in age
#
# d must have: id, visit, visit_age, age2 (age scaled to [0, 1]), y (standardized outcome), binge12, group ("exposed" marks the
# visits to be predicted; in placebo mode these are held-out pre-treatment visits) and the covariates.
suppressPackageStartupMessages({library(splines); library(lme4); library(nlme)})
cov_base <- c("icv_baseline", "sexF", "race_labelBlack", "race_labelAsian", "race_labelWhite")

rows_of <- function(d, placebo = FALSE) {
  fit <- d$group == "control"
  tgt <- if (placebo) d$group == "exposed" & d$binge12 == 0 else d$group == "exposed"
  list(fit = fit, tgt = tgt)
}
# mean and covariate curves: cubic B-splines with interior knots at the quartiles of the scaled age range, as in GSC-FPCA
curve_design <- function(d, covs = cov_base, knots = c(.25, .5, .75)) {
  B0 <- bs(d$age2, knots = knots, Boundary.knots = c(0, 1), intercept = FALSE); colnames(B0) <- paste0("mu", seq_len(ncol(B0)))
  B1 <- bs(d$age2, knots = knots, Boundary.knots = c(0, 1), intercept = TRUE)
  X <- B0
  for (v in covs) { Z <- B1 * d[[v]]; colnames(Z) <- paste0(v, "_", seq_len(ncol(Z))); X <- cbind(X, Z) }
  X
}
# time since the last untreated visit that was used in fitting, as in app2_core.R
time_bins <- function(d, r) {
  lastpre <- tapply(d$visit_age[r$fit], d$id[r$fit], max)
  T_scaled <- d$visit_age[r$tgt] - lastpre[as.character(d$id[r$tgt])]
  floor(T_scaled + .5)
}
summarize_resid <- function(res, d, r, se = NA, method) {
  yr <- time_bins(d, r)
  out <- data.frame(method = method, bin = "all", n = length(res), units = length(unique(d$id[r$tgt])), est = mean(res), se = se)
  for (k in 1:3) if (any(yr == k)) out <- rbind(out, data.frame(method = method, bin = sprintf("year %d", k), n = sum(yr == k), units = length(unique(d$id[r$tgt][yr == k])), est = mean(res[yr == k]), se = NA))
  if ("held" %in% names(d) && any(d$held[r$tgt] > 1)) for (h in sort(unique(d$held[r$tgt]))) { w <- d$held[r$tgt] == h
    out <- rbind(out, data.frame(method = method, bin = sprintf("placebo h%d", h), n = sum(w), units = length(unique(d$id[r$tgt][w])), est = mean(res[w]), se = NA)) }
  out
}

# ---- difference-in-differences by imputation ----
did_impute <- function(d, placebo = FALSE, covs = cov_base, B = 200, by_bin = TRUE) {
  r <- rows_of(d, placebo); X <- curve_design(d, covs); y <- d$y; id <- as.character(d$id)
  uf <- unique(id[r$fit]); n <- as.vector(table(factor(id[r$fit], levels = uf)))
  ybar <- as.vector(rowsum(y[r$fit], factor(id[r$fit], levels = uf))) / n; names(ybar) <- uf
  Xbar <- rowsum(X[r$fit, , drop = FALSE], factor(id[r$fit], levels = uf)) / n
  yd <- y[r$fit] - ybar[id[r$fit]]; Xd <- X[r$fit, , drop = FALSE] - Xbar[id[r$fit], , drop = FALSE]
  q <- qr(Xd); keep <- q$pivot[seq_len(q$rank)]            # covariate main effects are absorbed by the participant effects
  Xd <- Xd[, keep, drop = FALSE]; p <- ncol(Xd)
  stopifnot(all(id[r$tgt] %in% uf))
  Xt <- X[r$tgt, keep, drop = FALSE] - Xbar[id[r$tgt], keep, drop = FALSE]; yt <- y[r$tgt] - ybar[id[r$tgt]]
  b <- solve(crossprod(Xd), crossprod(Xd, yd))
  res <- as.vector(yt - Xt %*% b)
  # cluster bootstrap, resampling treated participants and controls separately, from per-participant sufficient statistics
  se <- NA; boot <- NULL
  if (B > 0) {
    units <- unique(id); U <- length(units)
    by_unit <- function(m, g) { rs <- rowsum(m, g); o <- matrix(0, U, ncol(rs)); o[match(rownames(rs), units), ] <- rs; o }
    S <- matrix(0, U, p * p); for (j in seq_len(p)) S[, (j - 1) * p + seq_len(p)] <- by_unit(Xd * Xd[, j], id[r$fit])
    s <- by_unit(Xd * yd, id[r$fit])
    a <- as.vector(by_unit(matrix(yt, ncol = 1), id[r$tgt])); C <- by_unit(Xt, id[r$tgt])
    nt <- as.vector(by_unit(matrix(1, sum(r$tgt), 1), id[r$tgt])); is_tr <- nt > 0
    boot <- numeric(B)
    for (bb in seq_len(B)) {
      w <- tabulate(c(sample(which(is_tr), sum(is_tr), TRUE), sample(which(!is_tr), sum(!is_tr), TRUE)), U)
      bs_ <- tryCatch(solve(matrix(crossprod(S, w), p, p), crossprod(s, w)), error = function(e) NULL)
      boot[bb] <- if (is.null(bs_)) NA else sum(w * (a - C %*% bs_)) / sum(w * nt)
    }
    se <- sd(boot, na.rm = TRUE)
  }
  out <- summarize_resid(res, d, r, se, "did"); attr(out, "resid") <- res; attr(out, "boot") <- boot; out
}

# ---- mixed models with one treatment coefficient, fit to all visits ----
lme_paper <- function(d, placebo = FALSE, covs = cov_base) {
  r <- rows_of(d, placebo); dd <- d[r$fit | r$tgt, ]; dd$D <- as.numeric(r$tgt[r$fit | r$tgt])
  dd$base_age0 <- ave(dd$visit_age, dd$id, FUN = min); dd$race_f <- relevel(factor(dd$race_label), ref = "Other")
  fm <- if ("icv_baseline" %in% covs) y ~ D + icv_baseline + sexF + visit + base_age0 + race_f else y ~ D + sexF + visit + base_age0 + race_f
  f <- tryCatch(lme(fm, random = ~ visit | id, data = dd), error = function(e)
    tryCatch(lme(fm, random = ~ visit | id, data = dd, control = lmeControl(opt = "optim", maxIter = 500, msMaxIter = 500)), error = function(e) NULL))
  if (is.null(f)) return(data.frame(method = "lme_paper", bin = "all", n = sum(dd$D), units = length(unique(dd$id[dd$D == 1])), est = NA, se = NA))
  tt <- summary(f)$tTable
  data.frame(method = "lme_paper", bin = "all", n = sum(dd$D), units = length(unique(dd$id[dd$D == 1])), est = tt["D", "Value"], se = tt["D", "Std.Error"])
}
lme_spline <- function(d, placebo = FALSE, covs = cov_base) {
  r <- rows_of(d, placebo); use <- r$fit | r$tgt; dd <- d[use, ]; X <- curve_design(d, covs)[use, , drop = FALSE]
  dd$D <- as.numeric(r$tgt[use]); dd$agec <- dd$age2 - .5
  f <- suppressMessages(suppressWarnings(lmer(y ~ D + X + (1 + agec | id), data = dd, REML = TRUE, control = lmerControl(calc.derivs = FALSE, check.rankX = "silent.drop.cols"))))
  cf <- summary(f)$coefficients
  data.frame(method = "lme_spline", bin = "all", n = sum(dd$D), units = length(unique(dd$id[dd$D == 1])), est = cf["D", "Estimate"], se = cf["D", "Std. Error"])
}

# ---- mixed-model imputation: fit to untreated visits, predict the rest ----
mm_impute <- function(d, placebo = FALSE, covs = cov_base, slope = TRUE) {
  r <- rows_of(d, placebo); X <- cbind(1, curve_design(d, covs)); colnames(X)[1] <- "int"; agec <- d$age2 - .5
  df <- data.frame(y = d$y[r$fit], id = d$id[r$fit], agec = agec[r$fit]); Xf <- X[r$fit, -1, drop = FALSE]
  f <- suppressMessages(suppressWarnings(if (slope) lmer(y ~ Xf + (1 + agec | id), data = df, REML = TRUE, control = lmerControl(calc.derivs = FALSE, check.rankX = "silent.drop.cols"))
                        else lmer(y ~ Xf + (1 | id), data = df, REML = TRUE, control = lmerControl(calc.derivs = FALSE, check.rankX = "silent.drop.cols"))))
  be <- fixef(f); keepc <- c("int", sub("^Xf", "", names(be)[-1])); Xk <- X[, keepc, drop = FALSE]; Vb <- as.matrix(vcov(f))
  G <- as.matrix(VarCorr(f)$id); attr(G, "stddev") <- attr(G, "correlation") <- NULL; s2 <- sigma(f)^2
  Zr <- if (slope) cbind(1, agec) else matrix(1, nrow(d), 1)
  ids <- unique(d$id[r$tgt]); res <- numeric(0); vsum <- 0; a <- rep(0, ncol(Xk)); ord <- integer(0)
  for (i in ids) {
    pre <- which(d$id == i & r$fit); tg <- which(d$id == i & r$tgt)
    Zp <- Zr[pre, , drop = FALSE]; Zt <- Zr[tg, , drop = FALSE]
    Vp <- Zp %*% G %*% t(Zp) + diag(s2, length(pre)); W <- G %*% t(Zp) %*% solve(Vp)        # BLUP weights
    bh <- W %*% (d$y[pre] - Xk[pre, , drop = FALSE] %*% be)
    res <- c(res, d$y[tg] - as.vector(Xk[tg, , drop = FALSE] %*% be + Zt %*% bh)); ord <- c(ord, tg)
    Ci <- G - W %*% Zp %*% G
    vsum <- vsum + sum(Zt %*% Ci %*% t(Zt)) + s2 * length(tg)
    a <- a + colSums(Xk[tg, , drop = FALSE] - Zt %*% W %*% Xk[pre, , drop = FALSE])
  }
  res <- res[order(ord)]            # back to the row order of the target visits
  se <- sqrt(vsum + as.numeric(t(a) %*% Vb %*% a)) / length(res)
  nm <- if (slope) "mm_rs" else "mm_ri"
  out <- summarize_resid(res, d, r, se, nm); attr(out, "resid") <- res; out
}

all_methods <- function(d, placebo = FALSE, B = 200, which = c("did", "lme_paper", "lme_spline", "mm_ri", "mm_rs")) {
  out <- list()
  if ("did" %in% which) out$did <- did_impute(d, placebo, B = B)
  if ("lme_paper" %in% which) out$lme_paper <- lme_paper(d, placebo)
  if ("lme_spline" %in% which) out$lme_spline <- lme_spline(d, placebo)
  if ("mm_ri" %in% which) out$mm_ri <- mm_impute(d, placebo, slope = FALSE)
  if ("mm_rs" %in% which) out$mm_rs <- mm_impute(d, placebo, slope = TRUE)
  o <- do.call(rbind, lapply(out, function(x) { attributes(x)[c("resid", "boot")] <- NULL; x })); rownames(o) <- NULL; o
}
