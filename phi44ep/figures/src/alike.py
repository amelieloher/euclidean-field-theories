"""Ising spins and soft spins at their critical points, observed at growing lengths. A Monte Carlo simulation on a torus of side 64 with eps = 0.2.
The critical points were estimated from the sizes 12 and 24. Usage: python alike.py ising; python alike.py soft; python alike.py draw   (one to two minutes each)"""
import sys, os, tempfile; import numpy as np, scipy.fft as sf; from scipy.special import gamma
n, eps, al, bc, lam, g = 64, 0.2, 1.6, 0.2925, -0.79, 1.0; TMP = tempfile.gettempdir(); kind = sys.argv[1]; r = np.random.default_rng(11 if kind == "ising" else 23)
k = 2 * np.pi * np.fft.fftfreq(n); kz = k[: n // 2 + 1]; w2 = (2 * (3 - np.cos(k)[:, None, None] - np.cos(k)[None, :, None] - np.cos(kz)[None, None, :])).astype(np.float32); om = w2 ** (al / 2)
f = lambda x: sf.rfftn(x, workers=2); b = lambda x: sf.irfftn(x, s=(n,) * 3, workers=2); gauss = lambda: r.standard_normal((n,) * 3, dtype=np.float32)
if kind == "ising":                                                            # exact Gibbs steps with a Gaussian auxiliary field
    c = 12 ** (al / 2) - om; q, rb, s = np.sqrt(np.maximum(c, 0)), np.float32(bc**0.5), np.sign(gauss())
    for _ in range(1800): s = np.where(r.random(s.shape, dtype=np.float32) < 1 / (1 + np.exp(-2 * rb * b(rb * c * f(s) + q * f(gauss())))), np.float32(1), np.float32(-1))
    np.save(TMP + "/ising.npy", rb * s)
elif kind == "soft":                                                           # Fourier accelerated hybrid Monte Carlo
    K = om + np.float32(0.7); dt, L, ph, acc = 0.09, 11, 0.45 * gauss(), 0
    H = lambda x, fx: float(((lam / 2 + g / 4 * x * x) * x * x).sum(dtype=np.float64) + 0.5 * (x * b(om * fx)).sum(dtype=np.float64)); F = lambda x, fx: -(b(om * fx) + lam * x + g * x**3); kin = lambda p: 0.5 * float((p * b(f(p) / K)).sum(dtype=np.float64))
    for i in range(330):
        p = b(np.sqrt(K) * f(gauss())); x, fx = ph, f(ph); h0 = H(x, fx) + kin(p); p = p + dt / 2 * F(x, fx)
        for j in range(L): x = x + dt * b(f(p) / K); fx = f(x); p = p + (dt if j < L - 1 else dt / 2) * F(x, fx)
        if i < 15 or np.log(r.random()) < h0 - H(x, fx) - kin(p): ph = x; acc += 1
    print("acceptance", acc / 330); np.save(TMP + "/soft.npy", ph)
else:
    from style import *
    cal = al / 2 / gamma(1 - al / 2); v = np.linspace(0, 14, 500)
    def D(s): x = np.linspace(0, 12, 900); y = cal * s**-al * np.trapezoid(np.exp(-np.minimum(s * s * np.exp(v) * x[:, None], 700) - al / 2 * v), v, axis=1); return np.interp(w2, x, y)
    sp = [np.load(TMP + "/ising.npy"), np.load(TMP + "/soft.npy")]; L = np.geomspace(4.5, 0.7, 11); obs, z = [], [0, 0]
    for i, s in enumerate(L):
        d = D(s) - (D(L[i - 1]) if i else 0); z = [a + np.sqrt(np.maximum(d, 0)) * f(gauss()) for a in z]; h = [b(D(s) * f(p) + a) * s ** ((3 + al) / 2) for p, a in zip(sp, z)]; obs.append((s, h)); print("length %.2f" % s, "standard deviations %.3f %.3f" % (h[0].std(), h[1].std()))
    ims = []; e = np.linspace(-3.3, 3.3, 34); u = np.mean([o[1][0].std() for o in obs[:7]])
    for s, h in [(0, [x / x.std() for x in sp])] + [(s, [x / u for x in h]) for s, h in obs[::-1]]:
        fig, ax = plt.subplots(1, 3, figsize=(11, 4), gridspec_kw={"width_ratios": [1, 1, 0.8]})
        for a, x, t in zip(ax, h, ("Ising spins", "soft spins")): a.imshow(x[n // 2], cmap=FIELD, vmin=-2.2, vmax=2.2, interpolation="nearest"); a.set_title(t); empty(a)
        a = ax[2]
        for x, col, l in zip(h, (BLUE, ORANGE), ("Ising", "soft")): y = np.histogram(x, e)[0] / x.size / (e[1] - e[0]); a.stairs(y, e, color=col, lw=2, label=l)
        a.set_ylim(0, 0.62), a.set_xlim(-3.3, 3.3), a.set_yticks([]), a.set_title("the spins" if s == 0 else "observed at the length %.1f" % s); a.legend(frameon=False, fontsize=10.5, loc="upper right"); bare(a); a.spines["left"].set_visible(False)
        fig.tight_layout(w_pad=1.6); ims.append(frame(fig))
    gif(ims, "../alike.gif", [1900] + [430] * (len(ims) - 2) + [2800])
