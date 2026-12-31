"""A critical field in dimension four, observed at larger and larger scales (a plane through the field). The field is Gaussian."""
from style import *
rng = np.random.default_rng(7)
L = 81
w = 2 - 2 * np.cos(2 * np.pi * np.fft.fftfreq(L)); wr = 2 - 2 * np.cos(2 * np.pi * np.fft.rfftfreq(L))
om = (w[:, None, None, None] + w[None, :, None, None] + w[None, None, :, None] + wr[None, None, None, :]).astype(np.float32)
om[0, 0, 0, 0] = np.inf
f = np.fft.irfftn(np.fft.rfftn(rng.standard_normal((L,) * 4, dtype=np.float32)) / np.sqrt(om), s=(L,) * 4).astype(np.float32)
print("variance", f.var())
P = [f[40, 40]]
A = f
for k in range(3):
    n = A.shape[0] // 3
    A = A.reshape(n, 3, n, 3, n, 3, n, 3).sum(axis=(1, 3, 5, 7)) / 27 + 0.12 * rng.standard_normal((n,) * 4, dtype=np.float32)
    P.append(A[n // 2, n // 2]); print(k + 1, A.shape, A.var())
S = [81, 27, 9, 3]
big = [np.kron(p, np.ones((81 // s, 81 // s))) for p, s in zip(P, S)]
sd = [b.std() for b in P]
v = 2.3 * f.std()
B4 = 9 / (8 * np.pi**2)
ims, ms = [], []
def draw(Z, m, grid, note):
    fig = plt.figure(figsize=(8.6, 4.5), dpi=80, facecolor="white")
    a = fig.add_axes([0.02, 0.04, 0.47, 0.86]); a.imshow(Z, cmap=FIELD, vmin=-v, vmax=v, interpolation="nearest", extent=(0, 81, 0, 81))
    if grid:
        for t in range(0, 82, grid):
            a.axhline(t, color="white", lw=0.8, alpha=0.9), a.axvline(t, color="white", lw=0.8, alpha=0.9)
    empty(a); a.set_title(note, fontsize=12.5)
    c = fig.add_axes([0.61, 0.17, 0.36, 0.66]); bare(c)
    t = np.linspace(0, 3.2, 100); c.plot(t, 1 / (1 + B4 * 6 * np.log(3) * t), color=LINE, lw=2)
    q = np.arange(int(np.floor(m)) + 1); c.plot(q, 1 / (1 + B4 * 6 * np.log(3) * q), "o", color=BLUE, ms=9)
    c.set_xlim(-0.2, 3.3), c.set_ylim(0, 1.12), c.set_yticks([0]), c.set_xticks([0, 1, 2, 3], ["1", "3", "9", "27"])
    c.set_xlabel("length of the observation"), c.set_title("coupling (schematic)", fontsize=12.5)
    return frame(fig)
names = ["the field", "observed at the length 3", "observed at the length 9", "observed at the length 27"]
for k in range(4):
    ims.append(draw(big[k], k, 0, names[k])); ms.append(1500 if k < 3 else 2600)
    if k == 3: break
    ims.append(draw(big[k], k, 3 ** (k + 1), "average over blocks")); ms.append(900)
    for s in np.linspace(0.15, 0.9, 6):
        ims.append(draw((1 - s) * big[k] + s * big[k + 1], k, 3 ** (k + 1), "average over blocks")); ms.append(110)
gif(ims, "../observe.gif", ms, ref=0)

