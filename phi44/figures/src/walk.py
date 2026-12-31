"""The Helffer-Sjostrand operator as a walk in a moving potential: Langevin dynamics of phi^4 on a four-dimensional torus and its linearisation at one site."""
from style import *
rng = np.random.default_rng(3); L, g, dt = 20, 1.0, 0.05; lam = -3 * g * 0.1549334
w = 2 - 2 * np.cos(2 * np.pi * np.fft.fftfreq(L)); om = w[:, None, None, None] + w[None, :, None, None] + w[None, None, :, None] + w[None, None, None, :]; om[0, 0, 0, 0] = 0.3
f = np.fft.ifftn(np.fft.fftn(rng.standard_normal((L,) * 4)) / np.sqrt(om)).real.astype(np.float32)
lap = lambda u: sum(np.roll(u, 1, i) + np.roll(u, -1, i) for i in range(4)) - 8 * u
def move(f): return f + dt * (lap(f) - lam * f - g * f**3) + np.sqrt(2 * dt) * rng.standard_normal(f.shape, dtype=np.float32)
for _ in range(160): f = move(f)
o = L // 2; u = np.zeros_like(f); u[o, o, o, o] = 1; F, U, T = [f[o, o]], [u[o, o]], [0.0]; M = [1.0]
show = [1, 2, 3, 4, 6, 8, 10, 13, 16, 20, 24, 28, 33, 38, 44, 50, 57, 64, 72, 80, 90, 100, 110, 120]
for k in range(1, 121):
    u = u + dt * (lap(u) - (lam + 3 * g * f**2) * u); f = move(f)
    if k in show: F.append(f[o, o]); U.append(u[o, o]); T.append(k * dt); M.append(float(u.sum()))
print("sites with negative potential:", float((lam + 3 * g * f**2 < 0).mean()), "mass", np.round(M, 3)); ims = []
for a, b, t, m in zip(F, U, T, M):
    fig = plt.figure(figsize=(8.6, 4.75), dpi=80, facecolor="white")
    p = fig.add_axes([0.02, 0.03, 0.46, 0.84]); p.imshow(lam + 3 * g * a**2, cmap=FIELD, vmin=-1.4, vmax=1.4, interpolation="nearest"); empty(p); p.set_title("the potential $\\lambda+3g\\varphi^2$", fontsize=12.5)
    p = fig.add_axes([0.52, 0.03, 0.46, 0.84]); p.imshow((b / b.max()) ** 0.5, cmap=HEAT, vmin=0, vmax=1, interpolation="nearest"); empty(p); p.set_title("the walk", fontsize=12.5)
    fig.text(0.5, 0.945, f"time {t:.2f}", ha="center", fontsize=12.5); ims.append(frame(fig))
gif(ims, "../walk.gif", [900] + [230] * (len(ims) - 2) + [2200])
