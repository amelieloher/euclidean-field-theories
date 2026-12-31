"""Left: the energy per site of an affine function in a random medium on squares of growing side; it converges. Right: the cost of a rotation in the O(3) model; it runs."""
from style import *
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.linalg import spsolve
r = np.random.default_rng(3)


def cell(N):
    """Least energy per site with boundary values x in a square of N x N cells with conductances 1 or 9."""
    m = N + 1; id = np.arange(m * m).reshape(m, m); E = np.concatenate([np.c_[id[:-1].ravel(), id[1:].ravel()], np.c_[id[:, :-1].ravel(), id[:, 1:].ravel()]]); c = r.choice([1.0, 9.0], len(E))
    e = np.arange(m * m) // m; bd = np.zeros((m, m), bool); bd[[0, -1]] = bd[:, [0, -1]] = True; bd = bd.ravel(); f = e.astype(float)
    L = coo_matrix((np.r_[c, c, -c, -c], (np.r_[E[:, 0], E[:, 1], E[:, 0], E[:, 1]], np.r_[E[:, 0], E[:, 1], E[:, 1], E[:, 0]])), shape=(m * m,) * 2).tocsr(); i = np.where(~bd)[0]
    if len(i): f[i] = spsolve(L[i][:, i].tocsc(), -L[i][:, np.where(bd)[0]] @ f[bd])
    onb = (bd[E[:, 0]] & bd[E[:, 1]]); g = c * (f[E[:, 0]] - f[E[:, 1]]) ** 2 * np.where(onb, 0.5, 1.0); return g.sum() / N**2


Ns = 2 ** np.arange(0, 8); y = [np.mean([cell(N) for _ in range(max(12, 20000 // N**2))]) for N in Ns]; print(np.round(y, 3))
beta = 12.0; Phi = lambda b: 2 * np.pi * b - np.log(b); b = np.linspace(2, beta, 2000); x = (Phi(beta) - Phi(b)) / np.log(10)
fig, ax = plt.subplots(1, 2, figsize=(11, 4)); a = ax[0]
a.semilogx(Ns, y, "o-", color=BLUE, ms=7); a.axhline(3, color=ORANGE, lw=1.6, ls=(0, (4, 2))); a.text(1.1, 2.86, "the effective coefficient", color=INK, va="top"); a.set_ylim(0, 5.4), a.set_title("a random medium"), a.set_xlabel("side of the square"), a.set_ylabel("coarse-grained coefficient"); bare(a)
a = ax[1]; a.plot(x, b / beta, color=BLUE); a.set_ylim(0, 1.05), a.set_xlim(0, x[0] * 1.02); a.set_xticks([0, 10, 20], ["$1$", "$10^{10}$", "$10^{20}$"]); a.set_title("the $O(3)$ model"), a.set_xlabel("side of the square"), a.set_ylabel(r"cost of a rotation $B(r)/\beta$"); bare(a)
fig.tight_layout(w_pad=3); save(fig, "../coefficients.svg")
