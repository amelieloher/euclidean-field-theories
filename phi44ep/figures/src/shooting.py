"""Shooting for the critical mass: the running mass leaves the strip through the top or the bottom, except for one start."""
from style import *
from scipy.integrate import quad, solve_ivp
from scipy.special import gamma
eps, al, dl, b, g0 = 0.1, 1.55, 0.12, 9 / (2 * np.pi**2), 0.3; cal = al / 2 / gamma(1 - al / 2)
F = lambda s: s ** (al / 2) + cal * quad(lambda u: np.exp(-u * s) * u ** (-1 - al / 2), 1, np.inf)[0]
I = lambda n: quad(lambda q: q * q * np.exp(-q * q) / F(q * q) ** n, 0, 8)[0] / (2 * np.pi**2)
print("beta from the integral:", 18 * al * F(0) * I(3), " 9/(2 pi^2):", b); I2 = I(2)
g = lambda T: eps / (b + (eps / g0 - b) * np.exp(-eps * T)); rhs = lambda T, y: al * y * (y - 1) - 3 * al * g(T) * I2 * y * y
crit = solve_ivp(rhs, (60, 0), [1 / (1 - 3 * g(60) * I2)], rtol=1e-12, atol=1e-13, dense_output=True); y0 = crit.y[0, -1]; print("critical start:", y0)
hit = lambda T, y: (y[0] - (1 - dl)) * (1 + dl - y[0]); hit.terminal = True
def shoot(t):
    s = solve_ivp(rhs, (0, 40), [y0 + t], rtol=1e-11, atol=1e-13, events=hit, max_step=0.05); return s.t, s.y[0]
ts = [s * 0.06 * 3.0**-k for k in range(12) for s in (1, -1)]; runs = [shoot(t) for t in ts]; T = np.linspace(0, 20, 400); ims = []
for n in range(0, len(ts) + 1, 2):
    fig, ax = plt.subplots(1, 2, figsize=(9.6, 3.9), gridspec_kw={"width_ratios": [1.35, 1]}); a = ax[0]
    a.axhspan(1 - dl, 1 + dl, color=LINE, alpha=0.22, lw=0)
    for i in range(n):
        new = i >= n - 2; a.plot(*runs[i], color=BLUE if ts[i] > 0 else ORANGE, lw=2.4 if new else 1.2, alpha=1 if new else 0.35)
    if n == len(ts): a.plot(T, crit.sol(T)[0], color=INK, lw=2.6)
    a.set_xlim(0, 20), a.set_ylim(1 - dl - 0.03, 1 + dl + 0.03), a.set_xlabel("logarithm of the length"), a.set_ylabel("running mass"), a.set_title("starts too high: up, too low: down"); bare(a)
    a = ax[1]; a.set_xlim(1, 8), a.set_ylim(0, 12)
    for i in range(n): a.plot(-np.log10(abs(ts[i])), runs[i][0][-1], "o", color=BLUE if ts[i] > 0 else ORANGE, ms=6, alpha=0.85)
    a.set_xlabel("correct digits of the starting value"), a.set_ylabel("where the strip is left"), a.set_title("each digit buys the same factor"); bare(a); fig.tight_layout(w_pad=2.5); ims.append(frame(fig))
gif(ims, "../shooting.gif", [900] + [650] * (len(ims) - 2) + [3200])
