# Residual diagnostic for serial correlation among controls (referee comment 3): empirical semivariance of within-participant
# differences of residuals from the fitted mean and covariate functions, by lag, against the semivariance implied by the fitted
# covariance function and error variance. Uses res2/k3_keep.rds (posterior means) and the analysis data. Writes compare_out/variogram.csv (aggregate).
suppressMessages(source("app2_core.R"))
fs <- readRDS("res2/k3_keep.rds")$fitsum; rows <- fs$rows
d <- run_app(list(label = "t", data_only = TRUE)); stopifnot(nrow(d) == nrow(rows), all(d$id == rows$id), all(d$visit == rows$visit)); rows$y <- d$y
col_of <- function(age2) round(age2, 3) * 1000 + 1
Pm <- fs$phi_cont[, col_of(rows$age2), drop = FALSE]
eta <- as.vector(crossprod(Pm, fs$mu)); for (j in seq_along(fs$covs_t)) eta <- eta + rows[[fs$covs_t[j]]] * as.vector(crossprod(Pm, fs$Gam[, j]))
stopifnot("y" %in% names(rows))
ever <- tapply(rows$binge12, rows$id, max); ctl <- rows$id %in% names(ever)[ever == 0]
r <- rows$y - eta
out <- list(); k <- 0
for (i in unique(rows$id[ctl])) {
  w <- which(rows$id == i); if (length(w) < 2) next
  cb <- combn(length(w), 2); a <- w[cb[1, ]]; b <- w[cb[2, ]]
  lag <- abs(rows$visit_age[b] - rows$visit_age[a])
  emp <- (r[b] - r[a])^2 / 2
  pa <- Pm[, a, drop = FALSE]; pb <- Pm[, b, drop = FALSE]
  caa <- colSums(pa * (fs$Sig %*% pa)); cbb <- colSums(pb * (fs$Sig %*% pb)); cab <- colSums(pa * (fs$Sig %*% pb))
  mod <- (caa + cbb - 2 * cab) / 2 + fs$sigma2
  k <- k + 1; out[[k]] <- data.frame(lag = lag, emp = emp, mod = mod, lat = (caa + cbb - 2 * cab) / 2)
}
x <- do.call(rbind, out); x$bin <- cut(x$lag, c(0, 1.5, 2.5, 3.5, 4.5, 5.5, 10), labels = c("1", "2", "3", "4", "5", "6 or more"))
res <- do.call(rbind, lapply(split(x, x$bin), function(z) data.frame(lag_years = z$bin[1], pairs = nrow(z), mean_lag = mean(z$lag), empirical = mean(z$emp), model = mean(z$mod), latent_part = mean(z$lat), ratio = mean(z$emp) / mean(z$mod))))
res$error_variance <- fs$sigma2
write.csv(res, "compare_out/variogram.csv", row.names = FALSE); print(res, digits = 3, row.names = FALSE)
cat("controls:", length(unique(rows$id[ctl])), "pairs:", nrow(x), "\n")
# residual variance by age band among controls, against the model
ab <- cut(rows$visit_age[ctl], c(12, 14, 16, 18, 19, 20, 21.01)); pc <- Pm[, ctl, drop = FALSE]
mv <- colSums(pc * (fs$Sig %*% pc)) + fs$sigma2
print(data.frame(age = levels(ab), n = as.vector(table(ab)), emp_var = as.vector(tapply(r[ctl]^2, ab, mean)), model_var = as.vector(tapply(mv, ab, mean)), mean_resid = as.vector(tapply(r[ctl], ab, mean))), digits = 3, row.names = FALSE)
