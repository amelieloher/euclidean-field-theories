"""An SU(2) gauge field on a torus of side 24 at beta = 2.6, averaged over growing lengths with the Wilson flow. Left: its energy density in a plane. Right: its stiffness."""
from style import *
from gauge import Field
f = Field(24, 2.6, 80, 3); L = np.r_[0, np.geomspace(0.5, 6.0, 19)]; fr = []; e = []
for l in L: f.flow(l * l / 8); e.append(f.energy()); fr.append(f.stiffness()); print("length %.2f stiffness %.3f" % (l, fr[-1]))
k = np.unravel_index(np.argmax(e[-1]), e[-1].shape); ims = []; kap = 11 * 4 / (12 * np.pi**2)
for i, l in enumerate(L):
    fig, ax = plt.subplots(1, 2, figsize=(9.6, 4.6), gridspec_kw={"width_ratios": [1, 1.05]}); a = ax[0]; s = np.roll(e[i][k[0], k[1]], (7 - k[2], 17 - k[3]), (0, 1)); s = (s / e[i].mean()) ** 0.8
    a.imshow(s, cmap=HEAT, vmin=0, vmax=4.5, interpolation="bicubic" if l > 1.2 else "nearest"); empty(a); a.set_title("the field itself" if l == 0 else "averaged over the length %.1f" % l)
    a = ax[1]; a.semilogx(L[1:], fr[1:], color=LINE, lw=2); a.semilogx(L[1 : i + 1], fr[1 : i + 1], color=BLUE, lw=2.6)
    if i: a.plot([l], [fr[i]], "o", color=ORANGE, ms=10)
    a.set_ylim(0, 2.6), a.set_xlim(0.45, 6.6); a.set_xticks([0.5, 1, 2, 4], ["0.5", "1", "2", "4"]); a.minorticks_off(); a.set_xlabel("length"), a.set_title("stiffness"); bare(a); fig.tight_layout(w_pad=2.5); ims.append(frame(fig))
gif(ims, "../average.gif", [1500] + [260] * (len(ims) - 2) + [2600], colors=200)
