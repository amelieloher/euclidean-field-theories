"""step.gif: the attraction of range epsilon and strength v is replaced by one of range r and strength u_r."""
from scipy.special import j0, j1
from style import *

v, a, R = 1.2, 0.02, 1.0
x = np.sqrt(v / np.pi)
ua = 2 * np.pi * x * j1(x) / j0(x)
uR = 1 / (1 / ua - np.log(R / a) / (2 * np.pi))
tail = lambda z: 1 + uR / (2 * np.pi) * np.log(R / z)
z = np.geomspace(4e-3, 1, 500)
chi = np.where(z < a, tail(a) * j0(x * np.minimum(z, a) / a) / j0(x), tail(np.maximum(z, a)))
ims = []
for r in np.geomspace(0.03, 0.4, 32):
    u = 1 / (1 / uR + np.log(R / r) / (2 * np.pi))
    fig, (l, p) = plt.subplots(1, 2, figsize=(8.6, 4.1), gridspec_kw=dict(width_ratios=[1, 1.35]))
    l.add_patch(plt.Circle((0, 0), R, fill=False, color=LINE, lw=1.4))
    l.add_patch(plt.Circle((0, 0), r, fill=False, color=ORANGE, lw=9, alpha=0.75))
    l.add_patch(plt.Circle((0, 0), a, color=BLUE))
    l.plot([0, r * 0.71], [0, r * 0.71], color=INK, lw=1)
    l.text(0, -1.17, f"range $r={r:.2f}R$,  strength $u_r={u:.2f}$", ha="center")
    l.set_xlim(-1.1, 1.1), l.set_ylim(-1.28, 1.1), l.set_aspect("equal"), empty(l)
    p.axvspan(r * 0.93, r * 1.07, color=ORANGE, alpha=0.3, lw=0), p.axvspan(4e-3, a, color=BLUE, alpha=0.13, lw=0)
    p.plot(z, chi, color=BLUE, lw=1.8), p.plot(z, tail(np.maximum(z, r)), color=ORANGE, lw=2.6)
    p.set_xscale("log"), p.set_xlim(4e-3, 1), p.set_ylim(0.7, 1.07 * chi.max()), p.minorticks_off()
    p.set_xticks([a, 1], [r"$\varepsilon$", "$R$"]), p.set_yticks([1]), p.set_xlabel("distance of the two particles"), p.set_title("the best function")
    p.text(0.0225, chi.max() * 0.985, "old attraction", color=BLUE, fontsize=11), p.text(4.6e-3, tail(r) - 0.34, "new attraction", color=ORANGE, fontsize=11)
    bare(p), fig.tight_layout()
    ims.append(frame(fig))
gif(ims, "../step.gif", 110, last=2200, colors=96)
