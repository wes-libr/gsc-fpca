# Comparison figure of the main text (Figure 10): GSC-FPCA and estimators that assume parallel trends, (a) in the analysis sample, (b) with
# pseudo-treatments assigned to never-treated participants, and (c) in the simulation calibrated to the application.
# Reads compare_out/ (make_compare_tables.R). Writes compare_out/FigureCompare.png.
suppressPackageStartupMessages({library(ggplot2); library(patchwork)})
labs <- c(lme_paper = "Linear mixed model", lme_spline = "Spline mixed model", did = "Difference-in-differences", mm_rs = "Mixed-model imputation",
          gsc_k1 = "GSC-FPCA, one FPC", gsc_k3_mean0 = "GSC-FPCA, prior mean zero", gsc_k3 = "GSC-FPCA (primary)")
ord <- rev(names(labs)); fam <- function(m) ifelse(grepl("^gsc", m), "GSC-FPCA", "Parallel trends")
cols <- c("GSC-FPCA" = "#2470C2", "Parallel trends" = "#B5651D")   # checked for colour-vision deficiency and contrast on white; identity is also carried by the row labels, shapes and line types
ysc <- scale_y_discrete(drop = FALSE, expand = expansion(add = c(.6, 1.15)))
th <- theme_bw(base_size = 9) + theme(panel.grid.minor = element_blank(), panel.grid.major.y = element_blank(), legend.position = "none", plot.title = element_text(size = 9, face = "bold"), plot.title.position = "plot")

# (a) analysis sample
real <- read.csv("compare_out/real_sf.csv"); real <- real[real$bin == "all" & real$method %in% names(labs) & real$kind %in% c("att", "placebo1"), ]
real$m <- factor(real$method, levels = ord, labels = labs[ord]); real$fam <- fam(real$method)
real$what <- factor(ifelse(real$kind == "att", "att", "held"), levels = c("held", "att"))
pa <- ggplot(real, aes(est, m, colour = fam, shape = what, group = what)) + geom_vline(xintercept = 0, linetype = 2, linewidth = .3) +
  geom_errorbarh(aes(xmin = lo, xmax = hi), height = 0, linewidth = .5, position = position_dodge(width = .55)) + geom_point(size = 1.8, fill = "white", position = position_dodge(width = .55)) +
  scale_shape_manual(values = c(held = 21, att = 16)) + scale_colour_manual(values = cols) + ysc + labs(x = "Estimate (SD), 95% interval", y = NULL, title = "(a) Analysis sample") + th

# (b) pseudo-treatments, no true effect
pp <- read.csv("compare_out/pseudo_all.csv"); pp <- pp[pp$outcome == "sf_bilat" & pp$method %in% names(labs) & !is.na(pp$est), ]
pp$m <- factor(pp$method, levels = ord, labels = labs[ord]); pp$fam <- fam(pp$method)
ps <- read.csv("compare_out/pseudo_summary.csv"); ps <- ps[ps$outcome == "sf_bilat" & ps$method %in% names(labs), ]; ps$m <- factor(ps$method, levels = ord, labels = labs[ord])
att <- real[real$kind == "att", ]; xr <- range(c(pp$est, att$est)); xt <- xr[2] + .010
pb <- ggplot(pp, aes(est, m, colour = fam)) + geom_vline(xintercept = 0, linetype = 2, linewidth = .3) + geom_boxplot(outlier.size = .4, linewidth = .35, width = .6) +
  geom_point(data = att, aes(est, m), shape = 4, size = 1.8, stroke = .8, colour = "black") +
  geom_text(data = ps, aes(x = xt, y = m, label = sprintf("%.2f", cover)), colour = "black", size = 2.5, hjust = 0) +
  annotate("text", x = xt + .028, y = Inf, label = "Coverage", vjust = 1.6, hjust = 1, size = 2.4, colour = "black") + ysc +
  scale_x_continuous(limits = c(xr[1] - .005, xt + .030), breaks = c(-.05, 0, .05)) +
  scale_colour_manual(values = cols) + labs(x = "Estimate with pseudo-treatment", y = NULL, title = "(b) Pseudo-treatments") + th + theme(axis.text.y = element_blank(), axis.ticks.y = element_blank())

# (c) simulation calibrated to the application
ss <- read.csv("compare_out/sim_summary.csv"); sel <- c("did", "mm_rs", "gsc_k3_mean0", "gsc_k3"); ss <- ss[ss$kind == "att" & ss$method %in% sel, ]
lab_c <- c(did = "Difference-in-differences", mm_rs = "Mixed-model imputation", gsc_k3_mean0 = "GSC-FPCA, prior mean zero", gsc_k3 = "GSC-FPCA (primary)")
ss$m <- factor(ss$method, levels = sel, labels = lab_c[sel])
colc <- setNames(c(cols[["Parallel trends"]], cols[["Parallel trends"]], cols[["GSC-FPCA"]], cols[["GSC-FPCA"]]), lab_c[sel])
pc <- ggplot(ss, aes(delta, bias, colour = m, linetype = m, shape = m, group = m)) + geom_hline(yintercept = 0, linetype = 2, linewidth = .3) +
  geom_errorbar(aes(ymin = bias - 1.96 * mcse, ymax = bias + 1.96 * mcse), width = .04, linewidth = .35, linetype = 1, show.legend = FALSE) + geom_line(linewidth = .5) + geom_point(size = 1.6, fill = "white") +
  scale_colour_manual(values = colc) + scale_linetype_manual(values = setNames(c(1, 2, 2, 1), lab_c[sel])) + scale_shape_manual(values = setNames(c(16, 21, 21, 16), lab_c[sel])) + scale_x_continuous(breaks = sort(unique(ss$delta))) +
  labs(x = "Steeper decline of treated trajectories (SD)", y = "Bias of the ATT", title = "(c) Simulation calibrated to NCANDA") + th +
  theme(legend.position = c(.02, .04), legend.justification = c(0, 0), legend.title = element_blank(), legend.background = element_rect(fill = alpha("white", .85), colour = NA), legend.key.height = unit(11, "pt"), legend.key.width = unit(24, "pt"), legend.text = element_text(size = 8), legend.margin = margin(1, 3, 1, 3))
# two rows, so that the lettering stays legible at the text width of the journal: (a) and (b) share the row labels, (c) below
g <- wrap_elements(full = pa + pb + plot_layout(widths = c(1.2, 1))) / wrap_elements(full = pc) + plot_layout(heights = c(1.3, 1))
ggsave("compare_out/FigureCompare.png", g, width = 6.6, height = 5.3, dpi = 400)
cat("written compare_out/FigureCompare.png\n")
