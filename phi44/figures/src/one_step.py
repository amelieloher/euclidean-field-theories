"""One exact step of coarse-graining for a single spin: the new coefficient between its two bounds, and the minimiser."""
from style import *
from scipy.linalg import solve_banded
r, g = -0.6, 0.5
x = np.linspace(-9, 9, 6001); dx = x[1] - x[0]
H, D, Q = r / 2 * x**2 + g / 4 * x**4, r * x + g * x**3, r + 3 * g * x**2
ph = np.linspace(-4, 4, 161); ex, lo, up, chk = [], [], [], []
def law(p):
    e = -H - (x - p) ** 2 / 2; m = np.exp(e - e.max()); return m / m.sum()
def minimiser(p):
    m = law(p); k = np.sqrt(m[1:] * m[:-1]) / dx**2                # -(m u')' + m (H''+1) u = m
    d = m * (Q + 1); d[:-1] += k; d[1:] += k
    s = m > 1e-280; i = np.where(s)[0]; a, b = i[0], i[-1] + 1
    M = np.zeros((3, b - a)); M[1] = d[a:b] / m[a:b]; M[0, 1:] = -k[a:b - 1] / m[a:b - 1]; M[2, :-1] = -k[a:b - 1] / m[a + 1:b]
    return x[a:b], solve_banded((1, 1), M, np.ones(b - a)), m[a:b]
for p in ph:
    m = law(p); E = lambda f: (m * f).sum()
    ex.append(1 - (E(x * x) - E(x) ** 2)); lo.append(1 - E(1 / (Q + 1))); up.append(1 - 1 / E(Q + 1))
    X, u, mm = minimiser(p); chk.append(1 - (mm * u).sum())
print("largest difference between the variance and the variational formula:", np.abs(np.array(ex) - np.array(chk)).max())
assert np.all(np.array(lo) <= np.array(ex) + 1e-9) and np.all(np.array(ex) <= np.array(up) + 1e-9)
fig, ax = plt.subplots(1, 2, figsize=(11, 4.1))
a = ax[0]; s = np.abs(ph) <= 3
a.plot(ph, r + 3 * g * ph**2, color=LINE, label="old coefficient $H''$")
a.fill_between(ph, lo, up, color=BLUE, alpha=0.13, lw=0)
a.plot(ph, up, color=BLUE, lw=1.2), a.plot(ph, lo, color=BLUE, lw=1.2)
a.plot(ph, ex, color=ORANGE, lw=2.6, label="new coefficient")
a.axhline(0, color=LINE, lw=0.8); a.set_ylim(-0.75, 1.15), a.set_xlim(-3, 3), a.set_xlabel("observed field $\\varphi'$"), a.set_title("the new coefficient lies between two bounds")
a.text(-2.95, 0.86, "upper bound: constant $u$", color=SOFT, fontsize=10), a.text(-2.95, 0.33, "lower bound:\nwithout $|\\partial u|^2$", color=SOFT, fontsize=10, va="top"), a.legend(frameon=False, loc="lower right", fontsize=10.5)
a = ax[1]; X, u, mm = minimiser(0.0); s = np.abs(X) <= 3
a.plot(X[s], (1 / (Q[np.abs(x) <= 9] + 1))[np.searchsorted(x, X)][s], color=LINE, label="minimiser without $|\\partial u|^2$")
a.plot(X[s], u[s], color=ORANGE, lw=2.6, label="minimiser $u$")
a.fill_between(X[s], 0, mm[s] / mm.max() * 0.45, color=BLUE, alpha=0.13, lw=0); a.text(0, 0.12, "law of $\\varphi$", ha="center", color=SOFT, fontsize=10.5)
a.set_xlim(-3, 3), a.set_ylim(0, 2.7), a.set_xlabel("field $\\varphi$, given the observation $\\varphi'=0$"), a.set_title("the minimiser averages the coefficient"), a.legend(frameon=False, loc="upper right", fontsize=10.5)
for a in ax: bare(a)
fig.tight_layout(w_pad=3); save(fig, "../one-step.svg")
