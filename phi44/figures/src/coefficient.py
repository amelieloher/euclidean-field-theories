"""The coefficient of the operator through many scales, in the hierarchical model: V -> -b^4 log E exp(-V(x/b + z)) at the critical mass."""
from style import *
b, s2, g0, N = 2.0, 0.25, 0.9, 13
x = np.linspace(-14, 14, 5601); dx = x[1] - x[0]
z, w = np.polynomial.hermite_e.hermegauss(60); z = z * np.sqrt(s2); w = w / w.sum()
def step(V):
    a = np.stack([np.interp(x / b + t, x, V) for t in z]); m = a.min(0); W = -b**4 * np.log((w[:, None] * np.exp(-(a - m))).sum(0)) + b**4 * m
    return W - W[len(x) // 2]
def curv(V, h=40):
    return (V[2 * h:] - 2 * V[h:-h] + V[:-2 * h]) / (h * dx) ** 2
def run(r, n, keep=False):
    V = r / 2 * x**2 + g0 / 4 * x**4; out = [V]
    for _ in range(n):
        V = step(V); out.append(V)
        c = curv(V)[(len(x) - 80) // 2]
        if not keep and abs(c) > 3: return np.sign(c), out
    return np.sign(curv(V)[(len(x) - 80) // 2]), out
lo, hi = -6.0, 0.5
for _ in range(58):
    mid = (lo + hi) / 2
    lo, hi = (lo, mid) if run(mid, 60)[0] > 0 else (mid, hi)
print("critical mass", lo); out = run(lo, N, True)[1]
X = x[40:-40]; C = [curv(V) for V in out]
var = s2 / (1 - b**-2)
def g(V):
    c = curv(V); m = np.exp(-X**2 / (2 * var)); m /= m.sum(); return ((X**2 / var - 1) * c * m).sum() / (2 * var) / 3 * 1.0
G = np.array([g(V) for V in out]); print("couplings", G[:12].round(4), "increments of 1/g", np.diff(1 / G)[5:20].round(3))
ims, ms = [], []
def draw(c, m):
    fig = plt.figure(figsize=(8.6, 4.3), dpi=80, facecolor="white"); a = fig.add_axes([0.08, 0.15, 0.5, 0.73]); bare(a); q = np.abs(X) < 1.7
    a.fill_between(X[q], -1.7, -1.7 + 0.8 * np.exp(-X[q] ** 2 / (2 * var)), color=BLUE, alpha=0.14, lw=0); a.text(0, -1.62, "typical fields", ha="center", fontsize=10, color=SOFT)
    a.axhline(0, color=LINE, lw=1); a.plot(X[q], C[0][q], color=LINE, lw=1.6); a.plot(X[q], c[q], color=ORANGE, lw=3); a.set_ylim(-1.7, 4.4), a.set_xlim(-1.7, 1.7), a.set_xlabel("field"), a.set_title(f"coefficient of the operator, step {int(m + 0.5)}", fontsize=12.5)
    e = fig.add_axes([0.69, 0.15, 0.29, 0.73]); bare(e); k = np.arange(int(m + 1e-9) + 1); e.plot(k, 1 / G[k], "o", color=BLUE, ms=4.5); e.set_xlim(-1, N + 1), e.set_ylim(0, 1 / G[N] * 1.08); e.set_title("1 / coupling", fontsize=12.5); e.set_xlabel("step")
    return frame(fig)
for m in range(N + 1):
    if m <= 6 and m:
        for t in (0.33, 0.67): ims.append(draw((1 - t) * C[m - 1] + t * C[m], m - 1 + t)); ms.append(80)
    ims.append(draw(C[m], m)); ms.append(1300 if m == 0 else 420 if m <= 6 else 330)
ms[-1] = 2600; gif(ims, "../coefficient.gif", ms)
