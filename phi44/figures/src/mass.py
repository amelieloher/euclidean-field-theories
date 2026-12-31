"""Choosing the mass: the recursion g' = g - B g^2, r' = b^2 r + g^2 for many starting masses."""
from style import *
B, b2, N = 9 * np.log(3) / (8 * np.pi**2), 9.0, 12
def path(r, g=0.6):
    R, G = [r], [g]
    for _ in range(N): r, g = b2 * r + g * g, g - B * g * g; R.append(r); G.append(g)
    return np.array(R), np.array(G)
lo, hi = -1.0, 1.0
for _ in range(80):
    m = (lo + hi) / 2; lo, hi = (lo, m) if path(m)[0][-1] > 0 else (m, hi)
c, G = path(lo); fig, a = plt.subplots(figsize=(8.6, 3.9)); wall = 3.2 * G**2; k = np.arange(N + 1)
for d in np.concatenate([10.0 ** -np.arange(0.4, 11.5, 0.75)]):
    for s in (1, -1):
        R = path(lo + s * d)[0]; j = np.argmax(np.abs(R) > 2.2) if np.any(np.abs(R) > 2.2) else N
        a.plot(k[: j + 1], R[: j + 1], color=BLUE if s > 0 else ORANGE, lw=1.3, alpha=0.85)
a.fill_between(k, -wall, wall, color=INK, alpha=0.07, lw=0); a.plot(k, c, color=INK, lw=2.8); a.set_ylim(-1.9, 1.9), a.set_xlim(0, N), a.set_yticks([0]), a.set_xlabel("step"), a.set_ylabel("mass"); bare(a)
a.text(8.4, 1.45, "larger $\\lambda$: correlations are summable", color=INK, fontsize=11, ha="center", backgroundcolor="white"), a.text(8.4, -1.6, "smaller $\\lambda$: the field is magnetised", color=INK, fontsize=11, ha="center", backgroundcolor="white"), a.text(11.9, 0.42, "critical", ha="right", fontsize=11, backgroundcolor="white")
fig.tight_layout(); save(fig, "../mass.svg")
