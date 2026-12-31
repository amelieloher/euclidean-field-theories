/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7); nothing is copied from it.
-/
import YMFlowBridge.Defs.Read
import YM.RG.History
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The energy of a native representative, the functions `W` and `E`, and the cutoff `χ` (target T10)

paper/sections/A-correspondence.tex:160-164: "Let $\alpha W$ be the function obtained from~$\mathcal A$ when
$\upsilon(s)$ is replaced by $\nf12\lambda s^2$, the number $1_x(U)$ by~$1$, and $\Psi_{j,x}(U)$ by the sum of
$\Psi_{j,i}(\theta_xU)$ over all~$i$. ... We expand $|\Phi_q|^2$ into inner products of two transported
curvatures, and we write the average over the symmetries as a sum. Then $W(U)$ is a sum over~$x$ of functions
of $\theta_xU$ each of which depends on finitely many links. Let $a_X$ be the sum of those of them for which
$X$ is the set of these links."
A-correspondence.tex:168-172: "Let $\chi\colon[0,\infty)\to[0,1]$ be a smooth function with $\chi=1$ on
$[0,\nf14]$ and $\chi=0$ on $[\nf12,\infty)$. ... $E_X(U)\coloneqq\sum_iE_i(U)\prod_p\chi\big(\frac{|U(p)|^2}{4\tau^2}\big)$.
The product is over the plaquettes which touch~$X_i$. The sum is over the~$i$ such that $X$ is the set of links
whose end points have distance at most one from~$X_i$".

OpenAI's representative `u : Rep G s` (YM/RG/History.lean:165) has `u.eval U = exp(u.exponent U) * gas`,
`u.exponent = v |Λ| - path.inChannels clip p beta - activities.additive p`. Its path action is
`PathData.inChannels` (YM/RG/PathActions.lean:241), the average over the 384 signed permutations of `principal`.

Definitions:
* `repEnergy u k` — the Core energy `U ↦ -log u.eval(read U) + k` on the torus of side `s`; `repEnergyAt` the
  same after the transport `castField` from a torus of equal side.
* `chi` — the cutoff `χ(t) = smoothTransition(2 - 4t)`.
* `WKind`, `wTerm`, `wSupport`, `aX` — the terms of `W` at the origin of a cover field and their grouping by
  link support: `aX X V` is the sum of the terms whose support is exactly `X` (A-correspondence.tex:164).
* `wSite`, `Wtorus` — the per-site function `Σ_t wTerm t` and `W(U) = Σ_x wSite(θ_x U)` on a torus.
* `enlarge`, `ETerm`, `EX` — the cut-off regular activities `E_i · Π χ` grouped by enlarged support.
* `aCore`, `ECore` — the same read on Core fields.
* `principalRaw` — OpenAI's `principal` without clip and masks; `LocalFamily` — part (i) of Definition
  d.admissible term by term, before the grouping.

**Characterisation** (statements in `Statements/Admissible.lean`): `aCore` is a family `LocalTerms` whose sum on
the torus of the side of the representative is `Wtorus` (`T10_2a`), its second derivative satisfies part (ii)
(`T10_2b`); `ECore` gives part
(iii) (`T10_3a`, `T10_3b`); `repEnergy u k - (α Wtorus + Σ_X E_X)` is constant on small fields (`T10_4b`).
-/

noncomputable section

namespace Bridge

open YMFlow YM YM.Lattice YM.RG YM.Wilson

/-! ## The energy of a representative -/

/-- The Core energy of OpenAI's representative `u` on the torus of side `s`: `U ↦ -log u.eval(read U) + k`
(sections/02-construction.tex:38, "we write the density as $\exp(-H)$"; the additive constant `k` is the
logarithm of the normaliser). -/
def repEnergy {n : ℕ} {s : ℕ+} (u : Rep (G n) s) (k : ℝ) : Field (Torus s) (SU (n + 2)) → ℝ :=
  fun U => -Real.log (u.eval (read U)) + k

/-- `repEnergy` on a Core torus of side `L` equal to `s`. -/
def repEnergyAt {n : ℕ} {s : ℕ+} (u : Rep (G n) s) {L : ℕ+} (h : L = s) (k : ℝ) :
    Field (Torus L) (SU (n + 2)) → ℝ :=
  fun U => repEnergy u k (castField h U)

/-- The normaliser `∫ u.eval d(prior)` of a representative, against OpenAI's product Haar measure. -/
def repMass {n : ℕ} {s : ℕ+} (u : Rep (G n) s) : ℝ :=
  ∫ V, u.eval V ∂(prior (G n) s)

/-! ## The cutoff -/

/-- The cutoff `χ : ℝ → [0,1]`, smooth, `χ = 1` on `(-∞, 1/4]` and `χ = 0` on `[1/2, ∞)`
(A-correspondence.tex:168). -/
def chi (t : ℝ) : ℝ := Real.smoothTransition (2 - 4 * t)

/-- `χ = 1` on `(-∞, 1/4]`. -/
theorem chi_of_le {t : ℝ} (h : t ≤ 1 / 4) : chi t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `χ = 0` on `[1/2, ∞)`. -/
theorem chi_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : chi t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `0 ≤ χ ≤ 1`. -/
theorem chi_mem (t : ℝ) : 0 ≤ chi t ∧ chi t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- `χ` is smooth. -/
theorem contDiff_chi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chi :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-! ## The function `W` -/

variable {Gg : Gauge}

/-- The kinds of terms of the per-site function of `W` (A-correspondence.tex:160-164): the plaquette term
`λ ρ(U(p_q))`, a pair `(i, i')` of the row of orientation `q` (from `½|Φ_q|²`), and the atoms `Ψ₃`, `Ψ₄`, `Ψ₂`. -/
inductive WKind
  | plaq (q : PlaqAxes)
  | row (q : PlaqAxes) (i i' : ℕ)
  | cubic (k : ℕ)
  | quartic (k : ℕ)
  | loop (k : ℕ)

/-- The value of one term of `W` at the origin of the cover field `V`, after the signed permutation `s`
(A-correspondence.tex:162: `λρ(U(p_q)) + ½|Φ_q|² + Ψ₃ + Ψ₄ + α⁻¹Ψ₂`, each averaged over the 384 symmetries).
`λρ = λ chord²/2` because `chord² = 2 price` (OpenAI's `Gauge.chord_price`). -/
def wTerm (R : PathData Gg) (c : Clip) (α : ℝ) : Signed × WKind → CoverConfig Gg → ℝ
  | (s, .plaq q), V => (Fintype.card Signed : ℝ)⁻¹ *
      (c.direct * Gg.chord (faceValue (pull s 0 V) (0, q)) ^ 2 / 2)
  | (s, .row q i i'), V => (Fintype.card Signed : ℝ)⁻¹ *
      ((R.row q i).1 * (R.row q i').1 *
        inner ℝ ((R.row q i).2.eval (pull s 0 V)) ((R.row q i').2.eval (pull s 0 V)) / 2)
  | (s, .cubic k), V => (Fintype.card Signed : ℝ)⁻¹ *
      (R.cubic k).poly fun j => ((R.cubic k).leg j).eval (pull s 0 V)
  | (s, .quartic k), V => (Fintype.card Signed : ℝ)⁻¹ *
      (R.quartic k).poly fun j => ((R.quartic k).leg j).eval (pull s 0 V)
  | (s, .loop k), V => (Fintype.card Signed : ℝ)⁻¹ * α⁻¹ *
      (R.loop k).poly fun j => ((R.loop k).leg j).eval (pull s 0 V)

/-- The positive links of the cover with both end points in a finite set of points. -/
def linksIn (P : Finset Cover) : Finset (Edge Cover) := by
  classical
  exact (P ×ˢ (Finset.univ : Finset Axis)).filter fun e => e.1 + step e.2 ∈ P

/-- The points read by a term before the symmetry: the stencils of its slots (and the plaquette `p_q` at `0`). -/
def wStencil (R : PathData Gg) : WKind → Finset Cover
  | .plaq q => (visits 0 (square q.val.1 q.val.2)).toFinset
  | .row q i i' => (R.row q i).2.stencil ∪ (R.row q i').2.stencil
  | .cubic k => (R.cubic k).stencil
  | .quartic k => (R.quartic k).stencil
  | .loop k => (R.loop k).stencil

/-- The link support of a term (A-correspondence.tex:164, "the set of these links"): the links between visited
vertices, that is the positive links with both end points in the image under the signed permutation of the
vertices which the term visits (`wStencil`). This set contains every link which the term reads, because each step
of a walk and each side of a plaquette joins two visited vertices. It can contain more: for the detour
`+e₀, +e₁, -e₀` the link from `0` to `e₁` joins two visited vertices but is not read.
This is enough for part (i) of Definition d.admissible: `a_X` depends only on the links of `X` (it reads a subset);
the derivatives along links of `X` which are not read vanish, so `‖a_X‖_{C^j}` is the same as along the links
read; and the base points of the links of `X` are visited vertices, so `d(X)` is at most the length of the term
(sections/02-construction.tex:48). The grouping into the `a_X` differs from the grouping by links read, but `W`,
its second derivative and the bounds of part (i) do not depend on the grouping. -/
def wSupport (R : PathData Gg) (t : Signed × WKind) : Finset (Edge Cover) := by
  classical
  exact linksIn ((wStencil R t.2).image t.1.act)

/-- `a_X(V)`: the sum of the terms whose link support is exactly `X` (A-correspondence.tex:164). -/
def aX (R : PathData Gg) (c : Clip) (α : ℝ) (X : Finset (Edge Cover)) (V : CoverConfig Gg) : ℝ :=
  ∑' t : {t : Signed × WKind // wSupport R t = X}, wTerm R c α t.1 V

/-- The per-site function `Σ_t wTerm t` of a cover field (A-correspondence.tex:162). -/
def wSite (R : PathData Gg) (c : Clip) (α : ℝ) (V : CoverConfig Gg) : ℝ :=
  ∑' t : Signed × WKind, wTerm R c α t V

/-- `W(U) = Σ_{x ∈ Λ} wSite(θ_x U)` on a torus (A-correspondence.tex:162). -/
def Wtorus {s : ℕ+} (R : PathData Gg) (c : Clip) (α : ℝ) (U : Config Gg s) : ℝ :=
  ∑ x : Lattice.Site s, wSite R c α (expandAt x U)

/-- `a_X` on Core fields of `ℤ⁴`: the family `a_X` of part (i) of Definition d.admissible. -/
def aCore {n : ℕ} (R : PathData (G n)) (c : Clip) (α : ℝ) (X : Finset (Link ℤ))
    (V : Field ℤ (SU (n + 2))) : ℝ :=
  aX R c α X (read V)

/-- OpenAI's `PathData.principal` without the clip and the masks (A-correspondence.tex:160: "$\upsilon(s)$ is replaced
by $\nf12\lambda s^2$, the number $1_x(U)$ by~$1$"): every plaquette term is `λ chord²/2`, every square
`‖ℓ‖²/2` is kept, and every atom is unmasked. On a torus, `α W` is the average over the signed permutations of this
function (part of `T10_4r`). -/
def principalRaw {s : ℕ+} (R : PathData Gg) (c : Clip) (β : ℝ) (U : Config Gg s) : ℝ :=
  β * ((∑ f : Face (Per s), (c.direct * Gg.chord (faceValue U f) ^ 2 / 2 + ‖R.ell U f‖ ^ 2 / 2)) +
    ∑ x : Lattice.Site s, (∑' k, (R.cubic k).unmasked U x + ∑' k, (R.quartic k).unmasked U x)) +
  ∑ x : Lattice.Site s, ∑' k, (R.loop k).unmasked U x

/-- A family of terms `f_t` on fields of `ℤ⁴`, indexed by `t : T`, with supports `S_t`, which satisfies the
conditions of part (i) of Definition d.admissible term by term (sections/02-construction.tex:48): `f_t` depends
only on the links of `S_t`, is smooth in them and gauge invariant, and `Σ_t exp(c d(S_t)) ‖f_t‖_{C^j} ≤ C_j`.
Grouping the terms by their support gives a family `LocalTerms` (`T10_2c2`). -/
structure LocalFamily (N : ℕ) (c : ℝ) (Cj : ℕ → ℝ) {T : Type} (f : T → Field ℤ (SU N) → ℝ)
    (S : T → Finset (Link ℤ)) : Prop where
  /-- `f_t` reads only the links of `S_t`. -/
  dep : ∀ t, YMFlow.DependsOn (f t) (S t : Set (Link ℤ))
  /-- `f_t` is smooth in the links of `S_t`. -/
  smooth : ∀ t, IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) (S t)
  /-- `f_t` is gauge invariant. -/
  gauge : ∀ t, GaugeInv (f t)
  /-- `Σ_t exp(c d(S_t)) ‖f_t‖_{C^j} ≤ C_j`, the sum in `ℝ≥0∞`. -/
  summable : ∀ j, (∑' t, ENNReal.ofReal (Real.exp (c * dOrigin (S t))) * cNorm (f t) (S t) j) ≤
    ENNReal.ofReal (Cj j)

/-! ## The function `E` -/

/-- The links of the torus whose two end points have distance at most one from the set `S` of points
(A-correspondence.tex:172, "the set of links whose end points have distance at most one from~$X_i$"). -/
def enlarge {s : ℕ+} (S : Support s) : Finset (Edge (Lattice.Site s)) := by
  classical
  exact Finset.univ.filter fun e =>
    (∃ y ∈ S, separation e.1 y ≤ 1) ∧ ∃ y ∈ S, separation (e.1 + step e.2) y ≤ 1

/-- The cut-off regular activity `E_i(U) Π_p χ(|U(p)|² / t²)`, the product over the plaquettes which touch
`X_i` (A-correspondence.tex:170; `t = 2τ` is OpenAI's threshold `p.threshold`). -/
def ETerm {s : ℕ+} (A : Activities Gg s) (t : ℝ) (i : ℕ) (U : Config Gg s) : ℝ := by
  classical
  exact A.E i U * ∏ p ∈ (Finset.univ.filter fun p : Face (Per s) =>
      ¬ Disjoint (touched p) (A.reg i).support), chi (Gg.chord (faceValue U p) ^ 2 / t ^ 2)

/-- `E_X(U)`: the sum of the cut-off regular activities whose enlarged support is `X`
(A-correspondence.tex:170-172). -/
def EX {s : ℕ+} (A : Activities Gg s) (t : ℝ) (X : Finset (Edge (Lattice.Site s))) (U : Config Gg s) : ℝ :=
  ∑' i : {i : ℕ // enlarge (A.reg i).support = X}, ETerm A t i.1 U

/-- `E_X` on Core fields of the torus of side `s`. -/
def ECore {n : ℕ} {s : ℕ+} (A : Activities (G n) s) (t : ℝ) (X : Finset (Link (Torus s)))
    (U : Field (Torus s) (SU (n + 2))) : ℝ :=
  EX A t X (read U)

end Bridge
