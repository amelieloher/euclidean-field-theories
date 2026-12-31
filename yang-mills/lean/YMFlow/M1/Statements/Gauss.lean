module

public import YMFlow.M1.Defs.Torus
public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.FlowData

/-!
# Statements 4.9 and 4.11 of the working note for M1 (tests of the definitions)

`Fluctuation.Stmt` is Statement 4.9 (s:fluctuation, note:762-795) and `Analytic.Stmt` is Statement
4.11 (s:analytic, note:811-845). Constants in the order: `N`, `ε`, the
construction `K`, the parameters of the statement (`η`, `ν`), the existential constants, then the
kernels and momenta. The block parameters are those of `K` (`K.params`). These are statements, not
theorems: nothing here is proved.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexOrder
open Matrix

namespace YMFlow

/-- The kernel of `M = K + T̄*T̄` (note:613); its compression to the free links is `M`. -/
def Mker (p : BlockParams) (K : Kern) : Kern := fun e e' =>
  K e e' + ∑' f, p.TbKern f e * p.TbKern f e'

/-- The weighted norm of a kernel on a torus: the supremum over `e` of the larger of the weighted row
and column sums, with the distance of the torus (the torus version of `Kern.wnorm`). -/
def torusWnorm {L : ℕ+} (ν : ℝ) (K : Link (Torus L) → Link (Torus L) → ℝ) : ℝ≥0∞ :=
  ⨆ e, max (∑ e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞))
    (∑ e', ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖K e' e‖₊ : ℝ≥0∞))

namespace Fluctuation

/-- **The two-sided inverse** (note, Definition 4.1 and Statement 4.9(i)), stated once: `Γ` vanishes on
the links of the tree, and on the free links it is a left and a right inverse of the compression `M`
of `K + T̄*T̄`. The sums over `e'` run over all links; the terms with `e'` in the tree vanish. -/
def Inverse (p : BlockParams) (K : Kern) : Prop :=
  (∀ e e', inTree p.b e ∨ inTree p.b e' → K.gamma p e e' = 0) ∧
  (∀ e e'', ¬ inTree p.b e → ¬ inTree p.b e'' →
    ∑' e', Mker p K e e' * K.gamma p e' e'' = if e = e'' then 1 else 0) ∧
  (∀ e e'', ¬ inTree p.b e → ¬ inTree p.b e'' →
    ∑' e', K.gamma p e e' * Mker p K e' e'' = if e = e'' then 1 else 0)

/-- **The variational identities of the Gaussian step** (note, Definition 4.1, (e.linearstep),
(e.legendre), Statement 4.9(i)), stated once and for every loading, not only for the unit fields
used in the polarisations which define `K'` and `Γ`: for every square summable `B` the infimum
(e.linearstep) is attained exactly at `JB`, which vanishes on the tree, and equals `½⟨B,K'B⟩`; the
Legendre supremum `gammaSup g` is `⟨g,Γg⟩` for every square summable `g`; (e.square) holds; and
`K' = 1 - T̄J`. For a symmetric `K` of the class these are the statements behind the definitions
`Kern.prime`, `Kern.gamma`, `Kern.jmap`; they are not used to define them. -/
def Variational (p : BlockParams) (K : Kern) : Prop :=
  (∀ B, Memℓ2 B → FreeL2 p.b ((K.jmap p).act B) ∧
    stepEnergy p K B ((K.jmap p).act B) = stepInf p K B ∧
    ∀ A, FreeL2 p.b A → stepEnergy p K B A = stepInf p K B → A = (K.jmap p).act B) ∧
  (∀ B, Memℓ2 B → 2 * stepInf p K B = (K.prime p).pair B B) ∧
  (∀ g, Memℓ2 g → gammaSup p K g = (K.gamma p).pair g g) ∧
  (∀ A B, FreeL2 p.b A → Memℓ2 B →
    K.pair A A + l2sq (B - p.Tb A) =
      (Mker p K).pair (A - (K.jmap p).act B) (A - (K.jmap p).act B) + (K.prime p).pair B B) ∧
  K.prime p = fun f f' => Kern.idK f f' - ∑' e, p.TbKern f e * K.jmap p e f'

/-- Statement 4.9(i): the two-sided inverse, the variational identities, `c ≤ Γ ≤ C` on `ℓ²_𝒯`, the
decay of `Γ` and `J`, and the norm of `K'`. -/
def PartI (p : BlockParams) (c C : ℝ) (K : Kern) : Prop :=
  Inverse p K ∧ Variational p K ∧
  (∀ g, FreeL2 p.b g → c * l2sq g ≤ (K.gamma p).pair g g ∧ (K.gamma p).pair g g ≤ C * l2sq g) ∧
  (∀ e e', |K.gamma p e e'| ≤ C * Real.exp (-(c * ldist e e'))) ∧
  (∀ e f, |K.jmap p e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ p.b f.1)))) ∧
  (K.prime p).wnorm c ≤ ENNReal.ofReal C

/-- Statement 4.9(ii): (e.covstep) at real `k ≠ 0` of `[-π,π]⁴`, `K'` in the class with constants `c`
(in particular `K'` is symmetric), and the transfer of the cubic bound on the symbol. -/
def PartII (p : BlockParams) (η c C : ℝ) (K : Kern) : Prop :=
  (∀ k ∈ kbox, k ≠ 0 →
    (K.prime p).transInv k = piK k * (1 + conjSymbol p.b p.r 1 K.transInv k) * piK k) ∧
  InClass c c (K.prime p) ∧
  ((∀ k, mnorm (K.symbolK k - symbolK0 k) ≤ η⁻¹ * kEuc k ^ 3) →
    ∀ k, mnorm ((K.prime p).symbolK k - symbolK0 k) ≤ C * kEuc k ^ 3)

/-- A set `τ` of links is a spanning tree of every cell `by + {0,…,b-1}⁴`, translated by `bℤ⁴` (note,
Definition 4.1, the tree `𝒯`): its links have both end points in one cell, it is invariant under the
translations by `bℤ⁴`, and for every field `A` there is exactly one function `φ` which vanishes at
the corners `by` of the cells and has `∇φ = A` on `τ` (existence: no cycles; uniqueness: every
point is joined to the corner of its cell). -/
def CellTree (b : ℕ) (τ : Set (Link ℤ)) : Prop :=
  (∀ e ∈ τ, ∀ i, e.1 i / (b : ℤ) = e.tgt i / (b : ℤ)) ∧
  (∀ (y : Pt ℤ) (e : Link ℤ), (e.1 + coarseZ b y, e.2) ∈ τ ↔ e ∈ τ) ∧
  ∀ A : Field ℤ ℝ, ∃! φ : Pt ℤ → ℝ, (∀ y : Pt ℤ, φ (coarseZ b y) = 0) ∧ ∀ e ∈ τ, grad φ e = A e

/-- Statement 4.9(iii): `K'` does not depend on `ψ` (among the kernels `ψ'` for which `T̄` maps
gradients to gradients as in Axiom a.average(iv)) nor on the tree (the infimum (e.linearstep) over
the fields vanishing on any other cell tree is the same), `K'` is invariant under the point
symmetries if `K` is, and (e.pij) for finitely supported `B` at real `k ≠ 0` of `[-π,π]⁴`. -/
def PartIII (p : BlockParams) (K : Kern) : Prop :=
  (∀ ψ' : Link ℤ → ℝ,
    (∀ φ : Pt ℤ → ℝ, TbarM p.b p.r p.R₀ ψ' (grad φ) = grad fun y => φ (coarseZ p.b y)) →
      K.prime { p with ψ := ψ' } = K.prime p) ∧
  (∀ τ : Set (Link ℤ), CellTree p.b τ → ∀ B : Field ℤ ℝ, Memℓ2 B →
    (⨅ A : {A : Field ℤ ℝ // Memℓ2 A ∧ ∀ e ∈ τ, A e = 0}, stepEnergy p K B A.1) =
      stepInf p K B) ∧
  ((∀ σ, Kern.pull σ K = K) → ∀ σ, Kern.pull σ (K.prime p) = K.prime p) ∧
  ∀ (B : Link ℤ →₀ ℝ), ∀ k ∈ kbox, k ≠ 0 →
    piK k *ᵥ fourierField ((K.jmap p).act ⇑B) k =
      K.transInv k *ᵥ fourierField ((Tker p.b p.r).transpose.act ((K.prime p).act ⇑B)) k

/-- Statement 4.9(iv): `J∇φ = ∇φ̄` for `φ` of polynomial growth, `φ̄(x) = φ(y)` on the cell of `by`. -/
def PartIV (p : BlockParams) (K : Kern) : Prop :=
  ∀ φ : Pt ℤ → ℝ, GrowsPolyPt φ →
    (K.jmap p).act (grad φ) = grad fun x => φ fun α => x α / (p.b : ℤ)

/-- Statement 4.9(v): the bounds of (i) for the differences, with the factor `‖K - K̃‖_ν`, for every
`K̃` of the class (so `K̃` is symmetric) with the same `η`, `ν`. -/
def PartV (p : BlockParams) (η ν c C : ℝ) (K : Kern) : Prop :=
  ∀ K₂ : Kern, InClass η ν K₂ →
    (∀ e e', ENNReal.ofReal |K.gamma p e e' - K₂.gamma p e e'| ≤
      ENNReal.ofReal (C * Real.exp (-(c * ldist e e'))) * (K - K₂).wnorm ν) ∧
    (∀ e f, ENNReal.ofReal |K.jmap p e f - K₂.jmap p e f| ≤
      ENNReal.ofReal (C * Real.exp (-(c * pdist e.1 (coarseZ p.b f.1)))) * (K - K₂).wnorm ν) ∧
    (K.prime p - K₂.prime p).wnorm c ≤ ENNReal.ofReal C * (K - K₂).wnorm ν

/-- Statement 4.9(vi): on a pair of tori of sides `L_f = b L_c`, the compression `M^Λ` on the free
links is positive definite with `c|x|² ≤ ⟨x,(M^Λ)⁻¹x⟩ ≤ C|x|²` (so `Γ^Λ = (M^Λ)⁻¹` is a two-sided
inverse on the free links), the operators of the torus are the periodic kernels of those of `ℤ⁴`,
also at arbitrary lifts of the two links (the period sums `Σ_v Γ(e, e' + L_f v)` and
`Σ_v J(e, f + L_c v)`, used in Step 4 of 8.7), they satisfy (e.square) and the
bounds of (i) with the distances of the tori. -/
def PartVI (p : BlockParams) (c C : ℝ) (K : Kern) : Prop :=
  ∀ (Lc Lf : ℕ+) (h : (Lf : ℕ) = p.b * Lc),
    (stepMatT p Lc Lf K).PosDef ∧
    (∀ x : FreeT p.b Lf → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((stepMatT p Lc Lf K)⁻¹ *ᵥ x) ∧
      x ⬝ᵥ ((stepMatT p Lc Lf K)⁻¹ *ᵥ x) ≤ C * (x ⬝ᵥ x)) ∧
    gammaT p Lc Lf K = perKern Lf Lf (K.gamma p) ∧
    jmapT p Lc Lf K = perKern Lf Lc (K.jmap p) ∧
    (∀ e e' : Link ℤ,
      gammaT p Lc Lf K (projLink Lf e) (projLink Lf e') =
        ∑' v : Pt ℤ, K.gamma p e (e'.1 + (Lf : ℤ) • v, e'.2)) ∧
    (∀ e f : Link ℤ,
      jmapT p Lc Lf K (projLink Lf e) (projLink Lc f) =
        ∑' v : Pt ℤ, K.jmap p e (f.1 + (Lc : ℤ) • v, f.2)) ∧
    primeT p Lc Lf K = perKern Lc Lc (K.prime p) ∧
    (∀ (x : FreeT p.b Lf → ℝ) (B : Link (Torus Lc) → ℝ),
      x ⬝ᵥ (KMat p Lf K *ᵥ x) + (B - TbMat p Lc Lf *ᵥ x) ⬝ᵥ (B - TbMat p Lc Lf *ᵥ x) =
        (x - jFieldT p Lc Lf K B) ⬝ᵥ (stepMatT p Lc Lf K *ᵥ (x - jFieldT p Lc Lf K B)) +
          B ⬝ᵥ (Matrix.of (primeT p Lc Lf K) *ᵥ B)) ∧
    (∀ e e', |gammaT p Lc Lf K e e'| ≤ C * Real.exp (-(c * ldist e e'))) ∧
    (∀ e f, |jmapT p Lc Lf K e f| ≤ C * Real.exp (-(c * pdist e.1 (coarsePt h f.1)))) ∧
    torusWnorm c (primeT p Lc Lf K) ≤ ENNReal.ofReal C

/-- The conclusions of Statement 4.9 for one kernel `K` of the class. -/
def Body (p : BlockParams) (η ν c C : ℝ) (K : Kern) : Prop :=
  PartI p c C K ∧ PartII p η c C K ∧ PartIII p K ∧ PartIV p K ∧ PartV p η ν c C K ∧ PartVI p c C K

/-- **Statement 4.9** (s:fluctuation, note:762-795): for `0 < η ≤ 1` and `ν > 0` there are `c > 0` and
`C`, depending on the construction, `η` and `ν`, such that every `K` satisfying (e.class) (a symmetric
kernel, `InClass`) has the properties (i)-(vi). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ η ν : ℝ, 0 < η → η ≤ 1 → 0 < ν → ∃ c C : ℝ, 0 < c ∧
    ∀ Kf : Kern, InClass η ν Kf → Body K.params η ν c C Kf

end Fluctuation

namespace Analytic

/-- A matrix valued function is holomorphic on a set: each entry is complex differentiable there. -/
def HoloOn (f : (Dir → ℂ) → Matrix Dir Dir ℂ) (S : Set (Dir → ℂ)) : Prop :=
  ∀ i i', DifferentiableOn ℂ (fun k => f k i i') S

/-- The translate `k + 2π e_α`. -/
def shift2pi (α : Dir) (k : Dir → ℂ) : Dir → ℂ := k + (2 * Real.pi : ℂ) • Pi.single α 1

/-- `|z|²` for `z ∈ ℤ⁴` (Euclidean). -/
def zsq (z : Pt ℤ) : ℝ := ∑ α, ((z α : ℤ) : ℝ) ^ 2

/-- Part (o) at the scale `m`, for the block parameters `p` and the kernels `K_m` of `p`: real
`k ∈ [-π,π]⁴ \ {0}` lie in `𝒟_m`, `Ĝ_m(k)` is positive definite, (e.kcheck) holds, and `Ĝ_m(k)` is the
symbol of `G_m` in two forms: the alias sum of (e.conj) for `G_m = T^mG_0(T^*)^m + Σ_{j<m}T^j(T^*)^j`
(Statement 4.6), and, `Ĝ_m` being integrable on `[-π,π]⁴`, its Fourier integral is the kernel
`Gkern m`; `𝒟_m` and `Ĝ_m` are `2π`-periodic. -/
def PartO (p : BlockParams) (m : ℕ) : Prop :=
  (∀ k ∈ kbox, k ≠ 0 → InDm p.b m (realK k) ∧ (Ghat p.b p.r m (realK k)).PosDef ∧
    checkMat ((Kseq p m).symbolK k) (realK k) =
      kcheckRHS (Ghat p.b p.r m (realK k)) (hcheck (realK k)) ∧
    Ghat p.b p.r m (realK k) = (∑ j ∈ Finset.range m, conjSymbol p.b p.r j (fun _ => 1) k) +
      conjSymbol p.b p.r m (fun u => ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) k) ∧
  (∀ i i', MeasureTheory.IntegrableOn (fun k => Ghat p.b p.r m (realK k) i i') kbox) ∧
  covKernel (fun k => Ghat p.b p.r m (realK k)) = Gkern p.b p.r m ∧
  (∀ α k, InDm p.b m k ↔ InDm p.b m (shift2pi α k)) ∧
  (∀ α k, InDm p.b m k → Ghat p.b p.r m (shift2pi α k) = Ghat p.b p.r m k)

/-- Parts (a)-(d) at the scale `m` with the constants `w₀, ϱ, ν, C`. -/
def PartAD (p : BlockParams) (w₀ ρ ν C : ℝ) (m : ℕ) : Prop :=
  -- (a), with the non-vanishing of the denominators `D_z`, `z ≠ 0`, which makes `Ĝ^r_m` holomorphic
  (∀ k ∈ OmegaW w₀, InDm p.b m k ∨ Dz p.b m 0 k = 0) ∧
  (∀ k ∈ OmegaW w₀, ∀ z ∈ centredCube (p.b ^ m), z ≠ 0 → Dz p.b m z k ≠ 0) ∧
  HoloOn (Greg p.b p.r m) (OmegaW w₀) ∧
  (∀ k ∈ OmegaW w₀, mnorm (Greg p.b p.r m k) ≤ C) ∧
  (∀ k ∈ OmegaW w₀, ∀ j < m,
    mnorm (∑ z ∈ centredCube (p.b ^ j), tjz p.b p.r j z k) ≤ C * ((p.b : ℝ)⁻¹) ^ (2 * j)) ∧
  (∀ k ∈ OmegaW w₀, ∀ z ∈ centredCube (p.b ^ m), z ≠ 0 →
    mnorm ((Dz p.b m z k)⁻¹ • tjz p.b p.r m z k) ≤
      C * (zsq z)⁻¹ * ∏ α, (1 + |((z α : ℤ) : ℝ)|) ^ (-(2 * (p.r : ℝ)))) ∧
  -- (b)
  HoloOn (fun k => ellC p.b m ^ 2 • tjz p.b p.r m 0 k) (DeltaR 1) ∧
  DifferentiableOn ℂ (what0 p.b p.r m) (DeltaR 1) ∧ DifferentiableOn ℂ (Pm p.b m) (DeltaR 1) ∧
  (∀ k ∈ DeltaR 1, mnorm (ellC p.b m ^ 2 • tjz p.b p.r m 0 k - 1) ≤ C * ‖k‖ ^ 2 ∧
    ‖what0 p.b p.r m k - 1‖ ≤ C * ‖k‖ ^ 2 ∧ ‖Pm p.b m k‖ ≤ C * ‖k‖ ^ 2 ∧
    ‖Pm p.b m k - qform k‖ ≤ C * ‖k‖ ^ 4) ∧
  -- (c), with the non-vanishing of `ŵ_m(k_0)`, of `det(ℓ_m² t_{m,0})` and of the denominator of
  -- (e.kcheck), which give a meaning to `den`, `Ǩ^Δ_m` and the right side of (e.kcheck)
  HoloOn (Mmat p.b p.r m) (DeltaR ρ) ∧
  (∀ k ∈ DeltaR ρ, what0 p.b p.r m k ≠ 0 ∧ IsUnit (ellC p.b m ^ 2 • tjz p.b p.r m 0 k).det ∧
    (InDm p.b m k → hcheck k ⬝ᵥ ((Ghat p.b p.r m k)⁻¹ *ᵥ hcheck k) ≠ 0)) ∧
  (∀ k ∈ DeltaR ρ, IsUnit (Mmat p.b p.r m k).det ∧ opNorm (Mmat p.b p.r m k)⁻¹ ≤ 2 ∧
    ‖denF p.b p.r m k - 1‖ ≤ 1 / 2 ∧ mnorm (KDelta p.b p.r m k) ≤ C) ∧
  HoloOn (KDelta p.b p.r m) (DeltaR ρ) ∧
  (∀ k ∈ DeltaR ρ, InDm p.b m k → IsUnit (Ghat p.b p.r m k).det →
    KDelta p.b p.r m k = kcheckRHS (Ghat p.b p.r m k) (hcheck k)) ∧
  -- (d)
  (∃ Kc Kh : (Dir → ℂ) → Matrix Dir Dir ℂ,
    HoloOn Kc (stripS (4 * ν)) ∧ HoloOn Kh (stripS (4 * ν)) ∧
    (∀ k ∈ stripS (4 * ν), mnorm (Kc k) ≤ C ∧ mnorm (Kh k) ≤ C) ∧
    (∀ α, ∀ k ∈ stripS (4 * ν), Kh (shift2pi α k) = Kh k) ∧
    ∀ k : Dir → ℝ, Kh (realK k) = (Kseq p m).symbolK k ∧
      Kc (realK k) = checkMat ((Kseq p m).symbolK k) (realK k))

/-- **Statement 4.11** (s:analytic, note:811-845): the quotient form of `σ`, part (o) for every `m`,
and constants `w₀, ϱ, ν ∈ (0,1]` and `C`, independent of `m`, for (a)-(d), and for every
`a ∈ (0,1]` a width `w(a) ∈ (0, w₀]`, independent of `m`, for (e). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  (∀ (ℓ : ℕ), Odd ℓ → ∀ (z : ℤ) (w : ℂ),
    Complex.sin ((w + 2 * Real.pi * z) / (2 * ℓ)) ≠ 0 →
      sigmaA ℓ z w = Complex.sin (w / 2) / (ℓ * Complex.sin ((w + 2 * Real.pi * z) / (2 * ℓ)))) ∧
  (∀ m, PartO K.params m) ∧
  ∃ w₀ ρ ν C : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < ν ∧ ν ≤ 1 ∧
    (∀ m, PartAD K.params w₀ ρ ν C m) ∧
    ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ wa : ℝ, 0 < wa ∧ wa ≤ w₀ ∧ ∀ m, ∀ k ∈ awayA a ∩ stripS wa,
      InDm K.params.b m k ∧ mnorm (Ghat K.params.b K.params.r m k) ≤ C * a⁻¹ ^ 2

end Analytic

end YMFlow
