"""The coefficient of the dynamic exponent: the integrand over the shapes of triangles, and the growth of the resistance."""
from style import *
from scipy.integrate import dblquad
f = lambda t2, u: 2 * t2 / (1 + u**3 + t2**1.5) ** 2                                  # t1 = u^2
g2 = dblquad(f, 0, np.inf, lambda u: abs(u * u - 1), lambda u: u * u + 1, epsabs=1e-7)[0] / 9; print("gamma_2 =", g2); assert 0.0463 <= g2 < 0.0464
b, eps = 9 / (2 * np.pi**2), 0.1
fig, ax = plt.subplots(1, 2, figsize=(11.2, 4.3))
a = ax[0]; t1, t2 = np.meshgrid(np.linspace(0.005, 3, 600), np.linspace(0.005, 3.5, 700)); w = t2 / np.sqrt(t1) / (1 + t1**1.5 + t2**1.5) ** 2 / 9
w[(t2 < abs(t1 - 1)) | (t2 > t1 + 1)] = np.nan; c = a.pcolormesh(t1, t2, w, cmap=LinearSegmentedColormap.from_list("w", ["#eef4fc", BLUE, "#123a7a"]), vmin=0, vmax=0.03, shading="auto", rasterized=True)
cb = fig.colorbar(c, ax=a, pad=0.02, ticks=[0, 0.01, 0.02, 0.03]); cb.outline.set_visible(False)
a.set_xlabel("second side of the triangle"), a.set_ylabel("third side"), a.set_title("contribution of three waves with $q_1+q_2+q_3=0$"); bare(a)
for x, y in ((1, 1), (2.2, 2.2), (0.35, 1.0)):
    X = (x * x + 1 - y * y) / 2; Y = np.sqrt(max(x * x - X * X, 0)); s = 0.24; P = np.array([[0, 0], [1, 0], [X, Y], [0, 0]]) * s; P -= P[:3].mean(0); a.plot(P[:, 0] + x, P[:, 1] + y, color=ORANGE, lw=1.6)
a = ax[1]; T = np.linspace(0, 3000, 4000); r = g2 * b**2
for e_, col, l in ((eps, ORANGE, "$\\varepsilon=0.1$: the coupling is held"), (0, BLUE, "$\\varepsilon=0$: the coupling decays")):
    g = e_ / (b + (e_ / 0.5 - b) * np.exp(-e_ * T)) if e_ else 1 / (2 + b * T)
    a.plot(T, np.exp(np.concatenate([[0], np.cumsum((g[1:] ** 2 + g[:-1] ** 2) / 2 * np.diff(T))]) * r), color=col, label=l)
a.set_yscale("log"); a.set_yticks([1, 2, 4], ["1", "2", "4"]); a.minorticks_off(); a.set_xlabel("logarithm of the length"), a.set_ylabel("resistance"), a.set_title("the resistance grows like a power"); a.legend(frameon=False, fontsize=11); bare(a)
fig.tight_layout(w_pad=3); save(fig, "../exponent.svg")
