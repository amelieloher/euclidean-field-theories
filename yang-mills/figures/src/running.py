"""The stiffness of a simulated SU(2) field as a function of the length, for four values of beta, with the two-loop flow. A torus of side 16, six fields for each beta. About one minute."""
from style import *
from gauge import Field
kap = 11 * 4 / (12 * np.pi**2); fig, ax = plt.subplots(1, 2, figsize=(11, 4.3)); a = ax[0]
for beta, c in ((3.0, ORANGE), (4.0, "#c0508f"), (6.0, AQUA), (8.0, BLUE)):
    f = Field(16, beta, 160, 7); x, Y = np.geomspace(1.2, 5, 12), []
    for i in range(6):
        f.sweeps(beta, 15, 50 + i); u = f.u.copy(); f.t = 0.0; y = []
        for l in x: f.flow(l * l / 8); y.append(f.stiffness())
        f.u = u; Y.append(y)
    y = np.mean(Y, 0); print("standard error at the end %.3f" % (np.std(Y, 0)[-1] / 6**0.5)); z, X = [y[4]], np.log(np.geomspace(x[4], 5.3, 200)); g = X[1] - X[0]
    for _ in X[1:]: z.append(z[-1] - g * (kap + 51 / 121 * kap**2 / z[-1]))
    z2, X2 = [y[4]], np.log(np.geomspace(x[4], 1.15, 100)); [z2.append(z2[-1] + (X2[0] - X2[1]) * (kap + 51 / 121 * kap**2 / z2[-1])) for _ in X2[1:]]
    a.semilogx(np.exp(X), z, color=c, lw=1.4), a.semilogx(np.exp(X2), z2, color=c, lw=1.4); a.plot(x, y, "o", color=c, ms=5, label=r"$\beta=%d$" % beta); s = np.polyfit(np.log(x[4:]), y[4:], 1)[0]; print(beta, np.round(y, 3), "slope", s, "expected", (z[-1] - z[0]) / (X[-1] - X[0]))
a.set_ylim(0, 8); a.set_xticks([1, 2, 4], ["1", "2", "4"]); a.minorticks_off(); a.set_xlabel("length"), a.set_title("stiffness in a simulation"); a.legend(frameon=False, ncol=4, fontsize=10, loc="lower left", columnspacing=1, handletextpad=0.2); bare(a)
a = ax[1]; b = 3
for beta, c in ((10, ORANGE), (15, "#c0508f"), (20, AQUA), (25, BLUE)):
    y = [beta]
    while y[-1] > 3: y.append(y[-1] - kap * np.log(b) - 51 / 121 * kap**2 * np.log(b) / y[-1])
    x = np.arange(len(y)) * np.log10(b); a.plot(x, y, color=c, lw=2.4); e = (beta / kap - 51 / 121 * np.log(beta)) / np.log(10); a.plot([e], [0], "|", color=c, ms=16, mew=2.4)
a.set_xlim(0, 30), a.set_ylim(0, 26); a.set_xticks([0, 10, 20, 30], ["$1$", "$10^{10}$", "$10^{20}$", "$10^{30}$"]); a.set_xlabel("length"), a.set_title("the equation of the theorem"); bare(a); fig.tight_layout(w_pad=3); save(fig, "../running.svg")
