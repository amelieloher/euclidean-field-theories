"""two-particles.svg: the minimisation for two particles, with an attraction which is constant in a disk of radius a."""
from scipy.special import j0, j1
from style import *

v, a, R = 1.2, 0.02, 1.0
x = np.sqrt(v / np.pi)
ua = 2 * np.pi * x * j1(x) / j0(x)
uR = 1 / (1 / ua - np.log(R / a) / (2 * np.pi))


def chi(z):
    top = 1 + uR / (2 * np.pi) * np.log(R / a)
    return np.where(z < a, top * j0(x * np.minimum(z, a) / a) / j0(x), 1 + uR / (2 * np.pi) * np.log(R / np.maximum(z, a)))


z = np.geomspace(1e-5, 1, 200001)
zm, dz = (z[1:] + z[:-1]) / 2, np.diff(z)


def energy(p):
    """Energy of the function 1 + p (chi - 1)."""
    f = 1 + p * (chi(z) - 1)
    fm = (f[1:] + f[:-1]) / 2
    return 2 * np.pi * np.sum((np.diff(f) / dz) ** 2 * zm * dz) - v / (np.pi * a * a) * 2 * np.pi * np.sum(np.where(zm < a, fm ** 2, 0) * zm * dz)


p = np.linspace(-0.4, 2.4, 57)
en = np.array([energy(q) for q in p])
print("u_a", ua, "u_R", uR, "energy of the minimiser", energy(1.0), "energy of the constant", energy(0.0), "min at", p[en.argmin()])
fig, (l, r) = plt.subplots(1, 2, figsize=(9.2, 4.0), gridspec_kw=dict(width_ratios=[1.25, 1]))
zz = np.geomspace(2e-3, 1, 500)
l.axvspan(2e-3, a, color=ORANGE, alpha=0.14, lw=0)
l.plot(zz, np.ones_like(zz), color=SOFT, lw=1.2, ls=(0, (4, 2)))
l.plot(zz, chi(zz), color=BLUE, lw=2.6)
l.set_xscale("log"), l.set_xlim(2e-3, 1), l.set_ylim(0.8, 1.25 * chi(a))
l.set_xticks([a, 1], [r"$\varepsilon$", "$R$"]), l.minorticks_off(), l.set_yticks([1])
l.text(6.3e-3, 0.45 + 0.5 * chi(a), "attraction", color=ORANGE, ha="center", fontsize=11)
l.text(0.17, 0.47 * chi(a) + 0.6, "straight line", color=BLUE, fontsize=11), l.text(0.03, 1.07, "free particles", color=SOFT, fontsize=11)
l.set_xlabel("distance of the two particles"), l.set_title("the best function")
r.plot(p, en, color=INK, lw=1.8), r.plot([1], [energy(1.0)], "o", color=BLUE, ms=9), r.plot([0], [energy(0.0)], "o", color=SOFT, ms=7)
r.axhline(-uR, color=BLUE, lw=1, ls=(0, (4, 2))), r.axhline(-v, color=SOFT, lw=1, ls=(0, (4, 2)))
r.set_yticks([-v, -uR], ["$-v$", "$-u_R$"]), r.set_xticks([0, 1], ["constant", "best"]), r.set_title("the energy")
r.set_xlabel("functions between the two, and beyond")
bare(l), bare(r), fig.tight_layout(), save(fig, "../two-particles.svg")
