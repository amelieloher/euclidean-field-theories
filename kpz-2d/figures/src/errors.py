"""errors.svg: sums over all doublings of the radius of errors of order u and of order u^2, for a flow which ends at u = 0.3."""
from style import *

q = np.log(2) / (2 * np.pi)
v = np.geomspace(1e-6, 0.2, 200)
first, second = [], []
for x in v:
    n = int((1 / x - 1 / 0.3) / q)
    m = np.arange(min(n, 2_000_000))                               # counted from the end, where the terms are largest
    u = 1 / (1 / 0.3 + q * m)
    tail = (np.log(1 / x) - np.log(1 / u[-1])) / q if n > len(m) else 0.0
    first.append(u.sum() + tail), second.append((u ** 2).sum())
fig, ax = plt.subplots(figsize=(7.4, 3.9))
ax.plot(v, first, color=ORANGE), ax.plot(v, second, color=BLUE)
ax.text(2e-6, first[0] - 17, "errors of order $u_R$", color=ORANGE), ax.text(2e-6, second[0] + 4, "errors of order $u_R^2$", color=BLUE)
ax.set_xscale("log"), ax.set_xlim(0.2, 1e-6), ax.set_ylim(0, None)
ax.set_xlabel("strength $v$ of the noise"), ax.set_ylabel("sum of the errors")
bare(ax), fig.tight_layout(), save(fig, "../errors.svg")
print(first[0], second[0], "bound for the second:", 0.09 + 0.3 / q)
