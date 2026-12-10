import math
import itertools
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
from scipy.special import erfc

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.serif": ["STIXGeneral", "DejaVu Serif"],
    "axes.labelsize": 10.5,
    "axes.titlesize": 11.0,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "legend.fontsize": 8.6,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

c_blue = "#1b4f72"
c_red = "#a93226"
c_teal = "#117864"
c_gray = "#566573"
c_purple = "#7d3c98"

# =========================================================================
# FIGURE 1: Dimensional Phase Diagram (p_d vs q_d) & Planar G_5^- Geometry
# =========================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.4), gridspec_kw={"width_ratios": [1.22, 1.0]})

dims = np.array([1, 2, 3, 4, 5, 6])
p_upper = np.array([0.5, 0.25, 0.25, 3/16, 3/16, 3/16])
q_upper = np.array([7/32, 3/16, 3/16, 3/16, 3/16, 3/16])
p_lower = np.array([0.5] + [((d+1)**2 * (2*math.sqrt(3)-3)) / (15*d*d + 6*d + 15) for d in [2, 3, 4, 5, 6]])

ax1.fill_between(dims, p_lower, p_upper, color=c_blue, alpha=0.10, label=r"Open gap for $p_d$ ($d \geq 2$)")
ax1.plot(dims, p_upper, "o-", color=c_blue, lw=2.0, ms=6.5, label=r"Upper bound on $p_d$ ($1/2 \to 1/4 \to 3/16$)")
ax1.plot(dims, q_upper, "s--", color=c_red, lw=2.0, ms=6.0, label=r"Upper bound on $q_d$ ($7/32 \to 3/16$)")
ax1.plot(dims[1:], p_lower[1:], "^-", color=c_teal, lw=1.8, ms=5.8, label=r"Proved lower bound on $p_d$ (Thm. 4)")

ax1.axhline(3/16, color=c_red, ls=":", lw=1.1, alpha=0.75)
ax1.axhline(0.031936, color=c_gray, ls="-.", lw=1.3, label=r"$p_\infty = q_\infty \geq 0.03193$ (Thm. 5)")

ax1.annotate(r"$p_1 = 1/2$ (Keller--Klein)", xy=(1, 0.5), xytext=(1.35, 0.475),
             fontsize=8.5, color=c_blue, arrowprops=dict(arrowstyle="->", color=c_blue, lw=0.9))
ax1.annotate(r"$q_1 = 7/32$ (Hollom--Portier)", xy=(1, 7/32), xytext=(1.35, 0.285),
             fontsize=8.5, color=c_red, arrowprops=dict(arrowstyle="->", color=c_red, lw=0.9))
ax1.annotate(r"Equil. $\Delta_2$: $1/4$", xy=(2, 0.25), xytext=(2.20, 0.345),
             fontsize=8.5, color=c_blue, arrowprops=dict(arrowstyle="->", color=c_blue, lw=0.9))
ax1.annotate(r"$G_5^-$ (rank 2): $3/16$", xy=(2, 3/16), xytext=(2.25, 0.125),
             fontsize=8.5, color=c_red, arrowprops=dict(arrowstyle="->", color=c_red, lw=0.9))
ax1.annotate(r"$G_5^+$ (rank 4): $3/16$", xy=(4, 3/16), xytext=(4.15, 0.275),
             fontsize=8.5, color=c_blue, arrowprops=dict(arrowstyle="->", color=c_blue, lw=0.9))

ax1.set_xlim(0.75, 6.3)
ax1.set_ylim(0.0, 0.55)
ax1.set_xticks([1, 2, 3, 4, 5, 6])
ax1.set_xticklabels(["1", "2", "3", "4", "5", r"$\dots\ \infty$"])
ax1.set_xlabel(r"Dimension $d$ (rank ceiling $\mathrm{rank}(G) \leq d$)")
ax1.set_ylabel("Probability constant")
ax1.set_title(r"(a) Dimensional Phase Transition of $p_d$ and $q_d$")
ax1.grid(True, ls="--", alpha=0.28)
ax1.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="#cccccc")

# Panel (b): Planar 5-vector configuration G_5^-/10
s5 = math.sqrt(5.0)
vecs = np.array([
    [1.0/s5, 0.0],
    [1.0/s5, 0.0],
    [1.0/s5, 0.0],
    [-1.0/(2*s5), math.sqrt(3.0)/(2*s5)],
    [-1.0/(2*s5), -math.sqrt(3.0)/(2*s5)],
])

circ = Circle((0, 0), 1.0, fill=False, edgecolor="#2c3e50", lw=1.6, ls="--", label=r"Unit circle $\|S\|_2 = 1$")
ax2.add_patch(circ)

sum_counts = {}
for eps in itertools.product((-1, 1), repeat=5):
    pt = sum(e * v for e, v in zip(eps, vecs))
    key = (round(float(pt[0]), 6), round(float(pt[1]), 6))
    sum_counts[key] = sum_counts.get(key, 0) + 1

for (x, y), cnt in sum_counts.items():
    r2 = x*x + y*y
    if r2 >= 1.0 - 1e-9:
        ax2.scatter([x], [y], s=36 + 18*cnt, color=c_red, alpha=0.92, edgecolors="black", lw=0.8, zorder=5)
    else:
        ax2.scatter([x], [y], s=28 + 18*cnt, color=c_blue, alpha=0.78, edgecolors="white", lw=0.7, zorder=4)

ax2.scatter([], [], s=55, color=c_blue, edgecolors="white", label=r"$\|S\|_2 < 1$ (26/32 signs)")
ax2.scatter([], [], s=65, color=c_red, edgecolors="black", label=r"$\|S\|_2 \geq 1$ (6/32 = 3/16)")

ax2.annotate("", xy=(vecs[0,0], vecs[0,1]), xytext=(0,0),
             arrowprops=dict(arrowstyle="-|>", color=c_teal, lw=2.4))
ax2.annotate("", xy=(vecs[3,0], vecs[3,1]), xytext=(0,0),
             arrowprops=dict(arrowstyle="-|>", color=c_teal, lw=1.9))
ax2.annotate("", xy=(vecs[4,0], vecs[4,1]), xytext=(0,0),
             arrowprops=dict(arrowstyle="-|>", color=c_teal, lw=1.9))

ax2.text(0.46, 0.10, r"$v_1=v_2=v_3$" + "\n" + r"$(\times 3)$", fontsize=8.3, color=c_teal, ha="center")
ax2.text(-0.38, 0.43, r"$v_4$", fontsize=9.0, color=c_teal)
ax2.text(-0.38, -0.52, r"$v_5$", fontsize=9.0, color=c_teal)
ax2.text(1.52, 0.17, r"$\|S\|^2 = 16/5$" + "\n(2/32)", fontsize=7.9, color=c_red, ha="center")
ax2.text(1.08, 0.90, r"$\|S\|^2 = 12/5$" + "\n(4/32)", fontsize=7.9, color=c_red, ha="center")

ax2.set_aspect("equal")
ax2.set_xlim(-2.05, 2.05)
ax2.set_ylim(-1.42, 1.42)
ax2.set_xlabel(r"$x$-coordinate")
ax2.set_ylabel(r"$y$-coordinate")
ax2.set_title(r"(b) Planar 5-Vector $G_5^-/10$ Realizing $q_2 \leq 3/16$")
ax2.grid(True, ls="--", alpha=0.25)
ax2.legend(loc="lower left", frameon=True, framealpha=0.92, edgecolor="#cccccc", fontsize=8.1)

fig.tight_layout(w_pad=2.2)
fig.savefig("fig1_phase_diagram.pdf", bbox_inches="tight")
plt.close(fig)

# =========================================================================
# FIGURE 2: Moment Geometry (s, kappa) & Self-Gaussianization Crossover
# =========================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.35))

s_vals = np.linspace(-3.0, 3.0, 400)
k_vals = np.linspace(1.0, 16.0, 400)
S, K = np.meshgrid(s_vals, k_vals)
D = 4.0*K - 3.0*S*S
with np.errstate(invalid="ignore", divide="ignore"):
    B = np.where((K >= S*S + 1.0) & (D > 0), 2.0 / (D + S*np.sqrt(np.maximum(D, 0.0))), np.nan)

levels = [0.032, 0.04, 0.05, 0.07, 0.10, 0.15, 0.25, 0.40]
ax1.contourf(S, K, B, levels=levels, cmap="YlGnBu", alpha=0.72, extend="both")
cs = ax1.contour(S, K, B, levels=levels, colors="#2c3e50", linewidths=0.7, alpha=0.7)
ax1.clabel(cs, fmt="%.3f", fontsize=7.8, inline=True)

s_par = np.linspace(-2.95, 2.95, 300)
ax1.plot(s_par, s_par**2 + 1.0, color="black", lw=1.8, label=r"Moment boundary $\kappa = s^2 + 1$")
ax1.axhline(15.0, color=c_red, lw=1.8, ls="--", label=r"Sharp kurtosis ceiling $\kappa \leq 15$ (Thm. 4)")

for d_val, col, lbl in [(1, c_teal, r"$d=1$: $s_Y \leq 0$"),
                        (2, c_blue, r"$d=2$: $s_Y \leq 2/\sqrt{3}$"),
                        (3, c_purple, r"$d=3$: $s_Y \leq 2\sqrt{6}/3$")]:
    s_bar = math.sqrt(8.0) * (d_val - 1) / math.sqrt(d_val * (d_val + 1))
    ax1.axvline(s_bar, color=col, lw=1.5, ls=":", label=lbl)

ax1.scatter([2/math.sqrt(3)], [7/3], s=65, color=c_blue, marker="D", edgecolors="black", zorder=6)
ax1.annotate(r"$\Delta_2$", xy=(2/math.sqrt(3), 7/3), xytext=(1.42, 2.0), fontsize=8.8, color=c_blue)

ax1.scatter([math.sqrt(8), -math.sqrt(8)], [15.0, 15.0], s=65, color=c_red, marker="*", edgecolors="black", zorder=6)
ax1.annotate(r"$\chi_1^2 - 1$", xy=(math.sqrt(8), 15.0), xytext=(2.05, 13.7), fontsize=8.8, color=c_red)

vals_A5 = np.array([-22, -14, 2, 10], dtype=float)
probs_A5 = np.array([2, 4, 20, 6], dtype=float) / 32.0
e2_A5 = np.sum(probs_A5 * vals_A5**2)
e3_A5 = np.sum(probs_A5 * vals_A5**3)
e4_A5 = np.sum(probs_A5 * vals_A5**4)
sY_A5 = -e3_A5 / (e2_A5**1.5)
k_A5 = e4_A5 / (e2_A5**2)
ax1.scatter([sY_A5], [k_A5], s=65, color="#d35400", marker="s", edgecolors="black", zorder=6)
ax1.annotate(r"$A_5$", xy=(sY_A5, k_A5), xytext=(sY_A5 + 0.16, k_A5 - 0.35), fontsize=8.8, color="#d35400")

ax1.set_xlim(-3.0, 3.0)
ax1.set_ylim(1.0, 16.0)
ax1.set_xlabel(r"Skewness $s_Y = \mathbb{E}[(-X/\sigma)^3]$")
ax1.set_ylabel(r"Kurtosis $\kappa = \mathbb{E}[X^4] / (\mathbb{E}[X^2])^2$")
ax1.set_title(r"(a) Moment Geometry & Contours of $B(s_Y, \kappa)$")
ax1.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cccccc", fontsize=7.9)

# Panel (b): Spectral-Diagonal Self-Gaussianization Crossover (Shevtsova non-i.i.d. C_BE = 0.5600)
C_BE = 0.5600
lams = np.linspace(0.960, 0.999, 200)
r2_curve = []
r1_amgm = []
r1_exact = []
t_fix = 0.62  # sqrt((1+t)/2) = 0.9 exact!
erfc_09 = erfc(0.9)
for l in lams:
    s4 = l**4 + min(l**2*(1 - l**2), (1 - l**2)**2)
    r2_curve.append((2*math.sqrt(3) - 3) / (3.0 + 12.0 * s4))
    # Closed-form 2-line AM-GM cancellation bound at t = 0.62:
    val_amgm = erfc_09 - 0.5 * (C_BE**2) * (t_fix**2) - 2.0*(1 - l**2)/((l**2)*(t_fix**2))
    r1_amgm.append(max(0.0, val_amgm))
    # Coupled Cantelli bound at t = 0.62:
    rmax = (1 - l**2)/(l**2)
    rhos = np.linspace(0.0, rmax, 201)
    vW = np.maximum(0.0, 2.0*(1 - l**2 - l**2*rhos))
    cant = np.where(vW > 0, vW / (vW + l**2 * t_fix**2), 0.0)
    r1_exact.append(max(0.0, float(np.min(erfc_09 - 2.0*C_BE*np.sqrt(rhos) - cant))))

ax2.plot(lams, r2_curve, color=c_blue, lw=2.2, label=r"Regime 2: $(2\sqrt{3}-3)/\kappa(\lambda_1)$")
ax2.plot(lams, r1_amgm, color=c_teal, lw=2.1, ls="-", label=r"Regime 1: AM--GM closed form ($t=0.62$)")
ax2.plot(lams, r1_exact, color=c_purple, lw=1.7, ls="--", label=r"Regime 1: Coupled Cantelli ($C_{\mathrm{BE}}=0.56$)")
ax2.axhline((2*math.sqrt(3) - 3)/15.0, color=c_red, ls=":", lw=1.5, label=r"Pure algebraic $(2\sqrt{3}-3)/15 \approx 0.03094$")

# Mark lam* = 0.99
r2_99 = (2*math.sqrt(3)-3)/(3.0 + 12.0*(0.99**4 + (1-0.99**2)**2))
ax2.scatter([0.99], [r2_99], s=60, color=c_teal, edgecolors="black", zorder=6)
ax2.annotate(r"$0.031936$" + "\n" + r"($\lambda_* = 0.99$)", xy=(0.99, r2_99), xytext=(0.971, 0.060),
             fontsize=8.6, color=c_teal, arrowprops=dict(arrowstyle="->", color=c_teal, lw=0.9))

ax2.set_xlim(0.960, 1.000)
ax2.set_ylim(0.0, 0.095)
ax2.set_xlabel(r"Normalized spectral norm $\lambda_1 = \|A\|_{\mathrm{op}} / \|A\|_F$")
ax2.set_ylabel(r"Universal lower bound on $p_\infty = q_\infty$")
ax2.set_title(r"(b) Self-Gaussianization Crossover ($C_{\mathrm{BE}} = 0.56$)")
ax2.grid(True, ls="--", alpha=0.28)
ax2.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cccccc", fontsize=7.9)

fig.tight_layout(w_pad=2.2)
fig.savefig("fig2_moment_crossover.pdf", bbox_inches="tight")
plt.close(fig)
print("Generated fig1_phase_diagram.pdf and fig2_moment_crossover.pdf successfully!")
