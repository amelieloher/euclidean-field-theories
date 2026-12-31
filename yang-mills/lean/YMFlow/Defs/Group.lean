/-
The three lemmas `det_tangent`, `derivative_det_exp` and `det_exp_smul` are adapted from the helper file
`formal/SpecialUnitary.lean` of the authors' repository (lemmas `det_tangent`, `derivative`,
`constant_det` there), with `Fin N` in place of `Fin (n+2)`.
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order

/-!
# The group `SU(N)`, its Haar measure, its Lie algebra and the exponential map

sections/02-construction.tex:8: "For $V\in\SU$ let $|V|\coloneqq(2\rho(V))^{\nf12}$. This is the
Hilbert--Schmidt norm of $V-1$ divided by~$\sqrt N$. The Lie algebra of $\SU$ carries the inner
product $-N^{-1}\re\tr(XY)$."
sections/01-results.tex:7: "$\rho(V)\coloneqq1-\frac1N\re\tr V$"; sections/01-results.tex:9: "$\mathrm dU_e$ is the Haar
probability measure".

`SU N` is Mathlib's `Matrix.specialUnitaryGroup (Fin N) ℂ` with the topology of a subspace of the
matrices. The Lie algebra `Lie N` is a type synonym of the real subspace of traceless
skew-Hermitian matrices with its own inner product. Every statement of the library assumes
`2 ≤ N`; the definitions are total in `N`, and the divisions by `N` below are by zero only for
`N = 0`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow

/-- `SU(N)`, the group of unitary `N × N` complex matrices of determinant one (the paper's macro `\SU`,
`macros.tex:8`). -/
abbrev SU (N : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin N) ℂ)

variable {N : ℕ}

/-- `ρ(V) = 1 - N⁻¹ Re tr V` (sections/01-results.tex:7). -/
def rho (V : SU N) : ℝ := 1 - ((V : Matrix (Fin N) (Fin N) ℂ).trace).re / N

/-- `|V| = (2ρ(V))^{1/2}` (sections/02-construction.tex:8). -/
def absSU (V : SU N) : ℝ := Real.sqrt (2 * rho V)

/-! ## Topology, Borel sets and Haar measure -/

/-- The Borel sets of `SU(N)`, on which the Haar measure lives (sections/01-results.tex:9). -/
instance : MeasurableSpace (SU N) := borel _
/-- The measurable sets of `SU(N)` are its Borel sets. -/
instance : BorelSpace (SU N) := ⟨rfl⟩

/-- `SU(N)` is compact: every entry of a unitary matrix has absolute value at most one, and
`SU(N)` is the intersection of the closed sets `unitary` and `{det = 1}`. -/
theorem isCompact_specialUnitaryGroup (N : ℕ) :
    IsCompact (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N =>
      Metric.closedBall (0 : ℂ) 1 : Set (Matrix (Fin N) (Fin N) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hS : (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) =
      (unitary (Matrix (Fin N) (Fin N) ℂ) : Set (Matrix (Fin N) (Fin N) ℂ)) ∩
        {A : Matrix (Fin N) (Fin N) ℂ | A.det = 1} :=
    Set.ext fun _ => Matrix.mem_specialUnitaryGroup_iff
  have hdet : Continuous fun A : Matrix (Fin N) (Fin N) ℂ => A.det := continuous_id.matrix_det
  refine hK.of_isClosed_subset ?_ fun A hA => ?_
  · rw [hS]
    exact (isClosed_unitary (R := Matrix (Fin N) (Fin N) ℂ)).inter
      (isClosed_eq hdet continuous_const)
  · have hU := (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
    exact fun i _ j _ => mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hU i j)

/-- The conjugate transpose is continuous on `SU(N)`. -/
instance : ContinuousStar (SU N) where
  continuous_star := continuous_induced_rng.mpr continuous_subtype_val.star

/-- The inverse, the conjugate transpose, is continuous on `SU(N)`. -/
instance : ContinuousInv (SU N) where
  continuous_inv := continuous_star

/-- `SU(N)` is a topological group. -/
instance instTopGroupSU : IsTopologicalGroup (SU N) where

/-- `SU(N)` is a compact space. -/
instance instCompactSU : CompactSpace (SU N) :=
  isCompact_iff_compactSpace.mp (isCompact_specialUnitaryGroup N)

/-- `SU(N)` is second countable (a subspace of `Fin N → Fin N → ℂ`). Needed for the Borel sets of
products of copies of `SU(N)`. -/
instance instSecondCountableSU : SecondCountableTopology (SU N) := by
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology
    (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ))

/-- The Haar probability measure of `SU(N)` (sections/01-results.tex:9): Mathlib's Haar measure normalised
by giving the whole group, the compact set `⊤`, mass one. -/
def haarSU (N : ℕ) : MeasureTheory.Measure (SU N) := MeasureTheory.Measure.haarMeasure ⊤

/-! ## The Lie algebra (sections/02-construction.tex:8) -/

/-- The traceless skew-Hermitian matrices, as a real subspace: the Lie algebra of `SU(N)`
(sections/02-construction.tex:8). -/
def lieSub (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := {X | star X = -X ∧ X.trace = 0}
  add_mem' := by
    rintro X Y ⟨hX, tX⟩ ⟨hY, tY⟩
    exact ⟨by rw [star_add, hX, hY, neg_add], by rw [trace_add, tX, tY, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro c X ⟨hX, tX⟩
    refine ⟨?_, ?_⟩
    · rw [star_smul, hX, smul_neg, star_trivial]
    · rw [trace_smul, tX, smul_zero]

/-- The Lie algebra `𝔰𝔲(N)` (sections/02-construction.tex:8). A type synonym, so that only the instances below apply
to it. -/
def Lie (N : ℕ) : Type := ↥(lieSub N)

/-- The addition of the Lie algebra, that of matrices. -/
instance : AddCommGroup (Lie N) := inferInstanceAs (AddCommGroup ↥(lieSub N))
/-- The multiplication by real numbers of the Lie algebra, that of matrices. -/
instance : Module ℝ (Lie N) := inferInstanceAs (Module ℝ ↥(lieSub N))

/-- The matrix of an element of the Lie algebra (auxiliary; no counterpart in the paper). -/
def Lie.mat (X : Lie N) : Matrix (Fin N) (Fin N) ℂ := (X : ↥(lieSub N)).1

/-- The inner product `-N⁻¹ Re tr(XY)` (sections/02-construction.tex:8). -/
def lieInner (X Y : Lie N) : ℝ := -((X.mat * Y.mat).trace).re / N

open scoped ComplexOrder in
/-- For a skew-Hermitian matrix `X`, `-tr(X X) = tr(Xᴴ X)` has nonnegative real part and zero
imaginary part, and it vanishes only for `X = 0`. -/
theorem neg_trace_sq_skew {X : Matrix (Fin N) (Fin N) ℂ} (hX : star X = -X) :
    0 ≤ (-(X * X).trace).re ∧ (-(X * X).trace).im = 0 ∧ ((-(X * X).trace).re = 0 → X = 0) := by
  have h1 : -(X * X).trace = (Xᴴ * X).trace := by
    have : Xᴴ = -X := hX
    rw [this, Matrix.neg_mul, Matrix.trace_neg]
  have h2 : 0 ≤ (Xᴴ * X).trace := (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  rw [h1]
  obtain ⟨h3, h4⟩ := Complex.nonneg_iff.mp h2
  refine ⟨h3, h4.symm, fun h => ?_⟩
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext h (h4.symm))

/-- The inner product `-N⁻¹ Re tr(XY)` of sections/02-construction.tex:8 as an inner product
structure: symmetry is `tr(XY) = tr(YX)`, positivity and definiteness are `neg_trace_sq_skew`. -/
@[implicit_reducible]
def lieCore : InnerProductSpace.Core ℝ (Lie N) where
  inner := lieInner
  conj_inner_symm X Y := by
    simp only [conj_trivial, lieInner, Matrix.trace_mul_comm Y.mat X.mat]
  re_inner_nonneg X := by
    have hX : star X.mat = -X.mat := (X : ↥(lieSub N)).2.1
    have := (neg_trace_sq_skew hX).1
    simp only [RCLike.re_to_real, lieInner]
    exact div_nonneg this (Nat.cast_nonneg N)
  add_left X Y Z := by
    simp only [lieInner]
    have : (X + Y).mat = X.mat + Y.mat := rfl
    rw [this, Matrix.add_mul, Matrix.trace_add, Complex.add_re, neg_add, add_div]
  smul_left X Y r := by
    simp only [lieInner, conj_trivial]
    have : (r • X).mat = r • X.mat := rfl
    rw [this, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    ring
  definite X hX := by
    have hX' : -((X.mat * X.mat).trace).re / N = 0 := hX
    have hs : star X.mat = -X.mat := (X : ↥(lieSub N)).2.1
    have hm : X.mat = 0 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h
        ext i
        exact i.elim0
      · refine (neg_trace_sq_skew hs).2.2 ?_
        rcases div_eq_zero_iff.mp hX' with h'' | h''
        · simpa using h''
        · exact absurd h'' (Nat.cast_ne_zero.mpr h.ne')
    exact Subtype.ext hm

/-- The norm `|X| = ⟨X, X⟩^{1/2}` of the Lie algebra, given by the inner product `lieCore`. -/
instance : NormedAddCommGroup (Lie N) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Lie N) _ _ _ lieCore
/-- The Lie algebra with the inner product `-N⁻¹ Re tr(XY)`. -/
instance : InnerProductSpace ℝ (Lie N) := InnerProductSpace.ofCore lieCore.toCore

/-- The Lie algebra has finite dimension. -/
instance : FiniteDimensional ℝ (Lie N) := inferInstanceAs (FiniteDimensional ℝ ↥(lieSub N))

/-! ## The exponential map

`exp X ∈ SU(N)` for `X ∈ 𝔰𝔲(N)`: unitary because `X` is skew-Hermitian
(`exp_mem_unitary_of_mem_skewAdjoint`), determinant one because `t ↦ det (exp (t X))` has
derivative `tr X · det (exp (t X)) = 0` (Jacobi's formula at `t = 0` and the group property). -/

section Det

open NormedSpace Finset
open scoped Matrix.Norms.Frobenius

/-- A permutation other than the identity moves some point other than `i`. -/
private lemma moved_twice {α : Type} (σ : Equiv.Perm α) (h : σ ≠ 1) (i : α) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! fix
  apply h
  ext j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hn
    exact hn (σ.injective (fix _ hn))
  exact fix j hj

/-- Jacobi's formula at the identity (adapted from `formal/SpecialUnitary.lean`). -/
private lemma det_tangent {f : ℝ → Matrix (Fin N) (Fin N) ℂ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hf : HasDerivAt f X 0) (h0 : f 0 = 1) : HasDerivAt (fun t => (f t).det) X.trace 0 := by
  let term (σ : Equiv.Perm (Fin N)) (t : ℝ) :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, f t (σ i) i
  have der (i j : Fin N) : HasDerivAt (fun t => f t i j) (X i j) 0 :=
    (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt _ hf
  have summand (σ : Equiv.Perm (Fin N)) :
      HasDerivAt (term σ) (if σ = 1 then X.trace else 0) 0 := by
    have mul := HasDerivAt.fun_finsetProd (u := univ) (f := fun i t => f t (σ i) i)
      (f' := fun i => X (σ i) i) (fun i _ => der (σ i) i)
    have h := mul.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
    unfold term
    by_cases id : σ = 1
    · subst σ
      simpa [h0, Matrix.trace, Matrix.one_apply] using h
    · have off (i : Fin N) : (∏ j ∈ univ.erase i, f 0 (σ j) j) = 0 := by
        obtain ⟨j, hj, hσ⟩ := moved_twice σ id i
        exact prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ _⟩) (by simp [h0, one_apply, hσ])
      simpa [id, off] using h
  have total := HasDerivAt.fun_sum (u := univ) (fun σ _ => summand σ)
  simp only [sum_ite_eq', mem_univ, if_true] at total
  refine total.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact Matrix.det_apply' (f t)

/-- The derivative of `t ↦ det (exp (t X))` at `0` is `tr X` (adapted from
`formal/SpecialUnitary.lean`). -/
private lemma derivative_det_exp (X : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t : ℝ => (exp (t • X)).det) X.trace 0 :=
  det_tangent (f := fun t : ℝ => exp (t • X))
    (by simpa using! hasDerivAt_exp_smul_const X (0 : ℝ)) (by simp)

/-- `det (exp (t X)) = 1` for a traceless matrix `X` (adapted from `formal/SpecialUnitary.lean`). -/
theorem det_exp_smul (X : Matrix (Fin N) (Fin N) ℂ) (hx : X.trace = 0) (t : ℝ) :
    (exp (t • X)).det = 1 := by
  let f (z : ℝ) := (exp (z • X)).det
  have atZero : HasDerivAt f (0 : ℂ) 0 := by rw [← hx]; exact derivative_det_exp X
  have all (r : ℝ) : HasDerivAt f 0 r := by
    have shift : HasDerivAt (fun x : ℝ => x - r) 1 r := (hasDerivAt_id' r).sub_const r
    have along : HasDerivAt f 0 (r - r) := by simpa using atZero
    have g := (along.scomp (h := fun x : ℝ => x - r) r shift).const_mul (f r)
    rw [smul_zero, mul_zero] at g
    apply g.congr_of_eventuallyEq
    filter_upwards with x
    change (exp (x • X)).det = (exp (r • X)).det * (exp ((x - r) • X)).det
    rw [← Matrix.det_mul]
    apply congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A.det)
    calc
      _ = exp (r • X + (x - r) • X) := by rw [← add_smul, add_sub_cancel]
      _ = _ := exp_add_of_commute (((Commute.refl X).smul_left r).smul_right (x - r))
  have eq := is_const_of_deriv_eq_zero (f := f) (fun x => (all x).differentiableAt)
    (fun x => (all x).deriv) t 0
  simpa [f] using eq

/-- `exp X ∈ SU(N)` for `X` in the Lie algebra. -/
theorem exp_mem_SU (X : Lie N) :
    NormedSpace.exp X.mat ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  have hs : star X.mat = -X.mat := (X : ↥(lieSub N)).2.1
  have ht : X.mat.trace = 0 := (X : ↥(lieSub N)).2.2
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hs)
  · simpa using det_exp_smul X.mat ht 1

end Det

/-- The exponential map `𝔰𝔲(N) → SU(N)`, with its proof of membership (no default value)
(sections/02-construction.tex:26, 60; sections/07-large.tex:20, "$\exp(A)U$ is the field with the links $\exp(A_e)U_e$"). -/
def expSU (X : Lie N) : SU N := ⟨NormedSpace.exp X.mat, exp_mem_SU X⟩

end YMFlow
