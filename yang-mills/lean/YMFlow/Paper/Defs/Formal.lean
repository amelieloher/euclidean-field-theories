module

public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.M1.Defs.Event
public import Mathlib.Order.Partition.Finpartition

/-!
# The polynomials `Y_j` and `P_j` of the block average on a torus (Section 8)

The paper, sections/08-formal.tex:58-109: for local actions `W_0, …, W_q` and a fine torus `Λ` of side
`L_f = b L_c` (the fine side `L_f` is a parameter of every object, so that they apply on the
tori `Λ_m`, `Λ_{m+1}` of a flow, whose sides are `b`-multiples only propositionally; each is the paper's
object when `L_f = b L_c`): `Φ(U,V)` (08:63-67), `Y^s(A,B)` ((e.ys) 08:83-88), its Taylor coefficients `Y_j` (08:88),
the joint cumulant `cum` and `P_j` ((e.cumulants) 08:97-102), `P_0(B) = ½⟨B, (K')^Λ B⟩` ((e.series)
03:66-70 with 08:77), and the symmetric forms `G'_{h,l}` ((e.output) 08:104-109, with all slots, and
`G'_{0,2} = K'`, `G'_{0,1} = 0`).

Domains. The formulas are total. They are the paper's objects for local actions with `K = D²W_0(1)`
satisfying part (ii) of d.admissible (08:61), so that the free-link matrix `M^Λ` is positive definite
and `Γ^Λ` is its inverse (08:77-79; M1 `gammaT`), for `s > 0` and fine fields `A` vanishing on the tree
`𝒯` inside the chart with `exp(sA)` near flat (`Y^s`, `TorusYsDomain`), and, for the cumulants, when the
products of the `Y_{j_i}(JB+Z,B)` over every set of indices are integrable for the Gaussian law (they
are polynomials in `Z`, 08:95); statements reading them assert these conditions.

The Gaussian step on the torus is that of M1 (`gammaT`, `jmapT`, Statement 4.9(vi)) for the kernel
`K = D²W_0(1)` (Core `LocalTerms.kernel`); the expectation over `Z` is M1 `gaussExpT`. The density `υ`
of Haar measure in exponential coordinates, normalised by `υ(0) = 1` (08:83), is `J/J(0)` for the
exponential chart `H` of M1 (`HaarChart`, as in M1 `Ys`).

These are the paper's objects on the torus. The objects on `ℤ⁴` (limits as the side grows, and the
heat recursion which replaces the graph sums of l.graphs) are not defined here.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `Φ(U,V) = W_0(U) + Σ_e ρ(V_e Q_e(U)⁻¹)` (08:63-67) for a fine field `U` on the torus of side `L_f`
and a coarse field `V` on the torus of side `L_c`, `Q_e` the function of part (iii) of Axiom a.average
(`Construction.qLocal`) and `W_0` summed over the points of the torus (Core `LocalTerms.onTorus`). The
paper's `Φ` when `L_f = b L_c` (`K.fineSide Lc`, or `F.side m` with `F.side (m+1)` for a flow, M1
`Flow.side_succ`); the fine side is a parameter so that it applies on the tori of a flow. -/
def torusPhi (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+}
    (U : Field (Torus Lf) (SU N)) (V : Field (Torus Lc) (SU N)) : ℝ :=
  W0.onTorus U + ∑ f, rho (V f * (K.qLocal U f)⁻¹)

/-- The domain of `torusYs` at `(s, A)` ((e.ys) 08:83-86, "For $s>0$, for a coarse field~$B$ and for a fine
field~$A$ which vanishes on~$\mathcal T$"; M1 `YsDomain`, with the near-flat condition):
`s > 0`, `A` vanishes on the tree `𝒯`, `|sA_e|` lies in the ball of the chart `H` (where `υ = J/J(0)` is
the density of Haar measure), and the fine field `exp(sA)` has small plaquettes, `|exp(sA)(p)| ≤ δ₀` for
every plaquette `p` (Core `hol`, `absSU`: the condition of part (iii) of Axiom
a.average itself, 02:24, "on the set of fields with $|U(p)|\le\delta_0$ for every plaquette", in place of
the sufficient link bound `|exp(sA_e)| ≤ δ₀/4` of the region of integration, 03:63): there part (iii)
applies and `Q_e` (`Construction.qLocal`) is "the function in this part" (08:67). -/
def TorusYsDomain (K : Construction N ε) (H : HaarChart N) {Lf : ℕ+} (s : ℝ)
    (A : Field (Torus Lf) (Lie N)) : Prop :=
  0 < s ∧ (∀ e, inTreeT K.b e → A e = 0) ∧ (∀ e, ‖s • A e‖ < H.r) ∧
    ∀ p : Plaq (Torus Lf), absSU (hol (expField (s • A)) p) ≤ K.δ₀

/-- `Y^s(A,B) = s^{-2}Φ(exp(sA), exp(sB)) + Σ_{h=1}^q s^{2h-2}W_h(exp(sA)) - Σ_{e∉𝒯} log υ(sA_e)`
((e.ys) 08:83-86), for a fine field `A` on the torus of side `L_f` and a coarse field `B` on the torus of
side `L_c`. The paper's `Y^s` when `L_f = b L_c` and `TorusYsDomain K H s A` (`s > 0`, `A` vanishes on
`𝒯`, `|sA_e|` inside the chart, the plaquettes of `exp(sA)` at most `δ₀` so that `Q_e` is the function of
part (iii) of Axiom a.average); the formula is total, and a statement reads it under these conditions. M1 `Ys` is
the case `q = 0`, `W_0 = W̃_m`, `L_f = F.side m`, `L_c = F.side (m+1)`. -/
def torusYs (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    {Lc Lf : ℕ+} (s : ℝ) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) : ℝ :=
  s⁻¹ ^ 2 * torusPhi K (W 0) (expField (s • A)) (expField (s • B)) +
    ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
      s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField (s • A)) -
    ∑ e : FreeT K.b Lf, Real.log (H.J (s • A e.1) / H.J 0)

/-- `Y_j(A,B)`, the coefficient of `s^j` in the Taylor expansion of `Y^s(A,B)` at `s = 0` (08:88), term by
term: the coefficient of `s^{j+2}` of `Φ(exp(sA), exp(sB))`, of `s^{j+2-2h}` of `W_h(exp(sA))` for
`1 ≤ h`, `2h ≤ j+2`, and of `s^j` of `log υ(sA_e)`. These functions are smooth near `s = 0` (for small
`|s|` the field `exp(sA)` is near flat, so only part (iii) of Axiom a.average enters, and `sA_e` lies in
the chart) and `Φ` vanishes there to the second order, so this is the paper's coefficient, when
`L_f = b L_c` and `A` vanishes on `𝒯`. -/
def torusYj (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    {Lc Lf : ℕ+} (j : ℕ) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) : ℝ :=
  taylorCoeff (j + 2) (fun s => torusPhi K (W 0) (expField (s • A)) (expField (s • B))) +
    ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2),
      taylorCoeff (j + 2 - 2 * h) (fun s => (W h).onTorus (expField (s • A))) -
    ∑ e : FreeT K.b Lf, taylorCoeff j (fun s => Real.log (H.J (s • A e.1) / H.J 0))

/-- The covariance `Γ^Λ` of the Gaussian step on the fine torus of side `L_f` over the coarse torus of side
`L_c` for `K = D²W_0(1)` (08:77; M1 `gammaT`); the paper's when `L_f = b L_c`. -/
def torusGamma (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc Lf : ℕ+) :
    Link (Torus Lf) → Link (Torus Lf) → ℝ :=
  gammaT K.params Lc Lf W0.kernel

/-- `J^Λ B` for a coarse Lie field `B` (08:77; M1 `jmapT`), acting in the same way on each component, on
the fine torus of side `L_f`; the paper's when `L_f = b L_c`. -/
def torusJB (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc : ℕ+} (Lf : ℕ+)
    (B : Field (Torus Lc) (Lie N)) : Field (Torus Lf) (Lie N) :=
  fun e => ∑ f, jmapT K.params Lc Lf W0.kernel e f • B f

/-- The joint cumulant `cum[X_1, …, X_v] = Σ_π (|π|-1)! (-1)^{|π|-1} Π_{S ∈ π} E[Π_{i ∈ S} X_i]` of
random variables for the expectation `Ex`, the sum over the partitions `π` of `{1, …, v}` (08:97), for
`v ≥ 1`. The paper's cumulant when `Ex` is an expectation and the products over every set of indices
are integrable. -/
def jointCum {Ω : Type} (Ex : (Ω → ℝ) → ℝ) {v : ℕ} (X : Fin v → Ω → ℝ) : ℝ :=
  ∑ π : Finpartition (Finset.univ : Finset (Fin v)),
    ((π.parts.card - 1).factorial : ℝ) * (-1) ^ (π.parts.card - 1) *
      ∏ S ∈ π.parts, Ex fun ω => ∏ i ∈ S, X i ω

/-- The sum over the compositions `j_1 + ⋯ + j_v = j` with `j_i ≥ 1`. -/
def sumCompositions (v j : ℕ) (g : (Fin v → ℕ) → ℝ) : ℝ :=
  ∑ js : Fin v → Fin (j + 1),
    if (∀ i, 1 ≤ (js i : ℕ)) ∧ ∑ i, (js i : ℕ) = j then g fun i => (js i : ℕ) else 0

/-- The expression of (e.cumulants) before the subtraction:
`Σ_{v ≥ 1} (-1)^{v-1}/v! Σ_{j_1+⋯+j_v = j} cum[Y_{j_1}(JB+Z,B), …, Y_{j_v}(JB+Z,B)]` (only `v ≤ j`
contribute), `Z` the centred Gaussian field on the fine torus of side `L_f` with covariance `Γ^Λ`; the
paper's when `L_f = b L_c`. -/
def torusCumSum (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    {Lc : ℕ+} (Lf : ℕ+) (j : ℕ) (B : Field (Torus Lc) (Lie N)) : ℝ :=
  ∑ v ∈ Finset.Icc 1 j, ((-1 : ℝ) ^ (v - 1) / v.factorial) *
    sumCompositions v j fun js =>
      jointCum (gaussExpT (N := N) (torusGamma K (W 0) Lc Lf))
        (fun i Z => torusYj K W H (js i) (torusJB K (W 0) Lf B + Z) B)

/-- The coarse-grained matrix `(K')^Λ = 1 - T̄ J^Λ` of the Gaussian step on the torus for
`K = D²W_0(1)` (08:77, Lemma l.fluctuation(vi); M1 `primeT`), acting in the same way on each component,
with the fine side `L_f`; the paper's when `L_f = b L_c`. -/
def torusKprime (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc Lf : ℕ+) :
    Link (Torus Lc) → Link (Torus Lc) → ℝ :=
  primeT K.params Lc Lf W0.kernel

/-- `P_j(B)` of the expansion (e.series) on the torus of side `L_c`, with the fine torus of side `L_f`:
for `j = 0` the quadratic term `P_0(B) = ½⟨B, (K')^Λ B⟩` (03:68; 08:90, "$Y_0(A,B)$ is the expression in
braces in~\eqref{e.linearstep}"), and for `j ≥ 1` ((e.cumulants) 08:97-102) the expression `torusCumSum`
minus its value at `B = 0`. The paper's `P_j` when `L_f = b L_c` (`K.fineSide Lc`; on the tori of a
flow, `L_f = F.side m`, `L_c = F.side (m+1)`, M1 `Flow.side_succ`). -/
def torusPj (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    {Lc : ℕ+} (Lf : ℕ+) (j : ℕ) (B : Field (Torus Lc) (Lie N)) : ℝ :=
  if j = 0 then (1 / 2) * ∑ f, ∑ f', torusKprime K (W 0) Lc Lf f f' * inner ℝ (B f) (B f')
  else torusCumSum K W H Lf j B - torusCumSum K W H Lf j (0 : Field (Torus Lc) (Lie N))

/-- The symmetric form `G'_{h,l}(B_1, …, B_l)` ((e.output) 08:104-109, "$P_j(B)=\sum_{h\ge0}\frac1{l!}\,
G'_{h,l}(B,\ldots,B)\big|_{l=j+2-2h}$ … and we let $G'_{0,2}=K'$ and $G'_{0,1}=0$"), `h ≥ 0`, `l ≥ 1`: the
mixed derivative at `t = 0` of `t ↦ P_j(Σ_i t_i B_i)`, `j = l - 2 + 2h`, with the fine side `L_f` of
`torusPj` (the paper's when `L_f = b L_c`). For a polynomial `P_j` (08:104) this is the symmetric
`l`-linear form whose diagonal is `l!` times the homogeneous part of degree `l`. The conventions are
included: for `(h, l) = (0, 2)` it is the polarisation `⟨B_1, (K')^Λ B_2⟩` of `P_0` (`(K')^Λ` is
symmetric), and for `(h, l) = (0, 1)` (where `l - 2 + 2h` is `0` in `ℕ`) it is the derivative of the
quadratic `P_0` at `0`, that is `0`. -/
def torusGprime (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (H : HaarChart N) {Lc : ℕ+} (Lf : ℕ+) (h l : ℕ) (Bs : Fin l → Field (Torus Lc) (Lie N)) : ℝ :=
  iteratedFDeriv ℝ l (fun t : Fin l → ℝ => torusPj K W H Lf (l + 2 * h - 2) (∑ i, t i • Bs i)) 0
    fun i => Pi.single i 1

/-- `G'_{h,l}(B, …, B)` ((e.output) 08:104-109) on the diagonal: the `l`-th derivative of
`t ↦ P_j(tB)` at `0`, `j = l - 2 + 2h`; it agrees with `torusGprime` at `B_1 = ⋯ = B_l = B` for a
polynomial `P_j`, conventions included (the paper's when `L_f = b L_c`). -/
def torusGprimeDiag (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (H : HaarChart N) {Lc : ℕ+} (Lf : ℕ+) (h l : ℕ) (B : Field (Torus Lc) (Lie N)) : ℝ :=
  iteratedDeriv l (fun t : ℝ => torusPj K W H Lf (l + 2 * h - 2) (t • B)) 0

end YMFlow
