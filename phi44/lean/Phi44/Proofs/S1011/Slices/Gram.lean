module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.Order.ProjIcc

/-!
# The Gram operator for the slice moment problem

The bounded Hankel form gives multiplication by the variable as a self-adjoint
contraction. The scalar spectral measure is obtained by Riesz–Markov.
-/

noncomputable section

open Polynomial ComplexConjugate Finset

namespace Phi44.Proofs.Poisson

/-- The moment functional `L(p) = ∑_k p_k h_k` of a real sequence `h` on complex polynomials;
`L(r^k) = h_k` (`paper/phi44.tex:3167`). -/
def hankelFun (h : ℕ → ℝ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum fun k => LinearMap.mulLeft ℂ (h k : ℂ)

theorem hankelFun_monomial (h : ℕ → ℝ) (n : ℕ) (a : ℂ) :
    hankelFun h (monomial n a) = (h n : ℂ) * a := by
  simp [hankelFun, Polynomial.lsum, sum_monomial_index]

theorem hankelFun_X_pow (h : ℕ → ℝ) (n : ℕ) : hankelFun h (X ^ n) = (h n : ℂ) := by
  rw [← monomial_one_right_eq_X_pow, hankelFun_monomial, mul_one]

/-- Complex conjugation of the coefficients of a polynomial. -/
def pconj : ℂ[X] →+* ℂ[X] := Polynomial.mapRingHom (starRingEnd ℂ)

theorem pconj_monomial (n : ℕ) (a : ℂ) : pconj (monomial n a) = monomial n (conj a) := by
  simp [pconj]

@[simp] theorem pconj_X : pconj X = X := by simp [pconj]

theorem pconj_pconj (p : ℂ[X]) : pconj (pconj p) = p := by
  ext n
  simp [pconj, coeff_map]

theorem hankelFun_pconj (h : ℕ → ℝ) (p : ℂ[X]) :
    hankelFun h (pconj p) = conj (hankelFun h p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial n a => rw [pconj_monomial, hankelFun_monomial, hankelFun_monomial, map_mul,
      Complex.conj_ofReal]

/-- The Gram form `⟨f, g⟩ = L(f̄ g)`, with `⟨r^i, r^l⟩ = h_{i+l}`. -/
def gram (h : ℕ → ℝ) (f g : ℂ[X]) : ℂ := hankelFun h (pconj f * g)

theorem gram_conj_symm (h : ℕ → ℝ) (f g : ℂ[X]) : conj (gram h g f) = gram h f g := by
  rw [gram, gram, ← hankelFun_pconj, pconj.map_mul, pconj_pconj, mul_comm]

theorem gram_add_left (h : ℕ → ℝ) (f₁ f₂ g : ℂ[X]) :
    gram h (f₁ + f₂) g = gram h f₁ g + gram h f₂ g := by
  rw [gram, gram, gram, map_add, add_mul, map_add]

theorem gram_smul_left (h : ℕ → ℝ) (c : ℂ) (f g : ℂ[X]) :
    gram h (c • f) g = conj c * gram h f g := by
  rw [gram, gram, smul_eq_C_mul, pconj.map_mul, mul_assoc]
  simp only [pconj, coe_mapRingHom, Polynomial.map_C]
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Multiplication by `r` is symmetric for the Gram form. -/
theorem gram_X_left (h : ℕ → ℝ) (f g : ℂ[X]) : gram h (X * f) g = gram h f (X * g) := by
  rw [gram, gram, pconj.map_mul, pconj_X]
  ring_nf

/-- The double-sum formula `L(r^j f̄ g) = ∑_{a,b<N} f̄_a g_b h_{a+b+j}`. -/
theorem hankelFun_X_pow_mul (h : ℕ → ℝ) (j : ℕ) (f g : ℂ[X]) {N : ℕ} (hf : f.natDegree < N)
    (hg : g.natDegree < N) :
    hankelFun h (X ^ j * (pconj f * g)) =
      ∑ a ∈ range N, ∑ b ∈ range N, conj (f.coeff a) * g.coeff b * (h (a + b + j) : ℂ) := by
  conv_lhs => rw [as_sum_range' f N hf, as_sum_range' g N hg]
  simp only [map_sum, pconj_monomial, Finset.sum_mul, Finset.mul_sum, ← monomial_one_right_eq_X_pow,
    monomial_mul_monomial, hankelFun_monomial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show j + (a + b) = a + b + j by ring]
  ring

/-- A positive semidefinite real Hankel matrix gives a nonnegative quadratic form. -/
theorem hankel_quad_nonneg {N : ℕ} (k : ℕ → ℝ)
    (hk : (Matrix.of fun i l : Fin N => k ((i : ℕ) + l)).PosSemidef) (x : Fin N → ℝ) :
    0 ≤ ∑ a, ∑ b, x a * x b * k ((a : ℕ) + b) := by
  have h := hk.dotProduct_mulVec_nonneg x
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum] at h
  refine h.trans_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  ring

/-- Positivity of `L(r^j f̄ f)` from positive semidefinite Hankel matrices `(h_{i+l+j})`. -/
theorem re_hankelFun_nonneg (h : ℕ → ℝ) (j : ℕ)
    (hk : ∀ M : ℕ, (Matrix.of fun i l : Fin M => h ((i : ℕ) + l + j)).PosSemidef) (f : ℂ[X]) :
    0 ≤ (hankelFun h (X ^ j * (pconj f * f))).re := by
  set N := f.natDegree + 1
  rw [hankelFun_X_pow_mul h j f f (Nat.lt_succ_self _) (Nat.lt_succ_self _)]
  have e : ∀ a b, (conj (f.coeff a) * f.coeff b * (h (a + b + j) : ℂ)).re =
      (f.coeff a).re * (f.coeff b).re * h (a + b + j) +
        (f.coeff a).im * (f.coeff b).im * h (a + b + j) := by
    intro a b
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp only [Complex.re_sum, e, Finset.sum_add_distrib]
  simp only [Finset.sum_range]
  exact add_nonneg (hankel_quad_nonneg (fun n => h (n + j)) (hk N) _)
    (hankel_quad_nonneg (fun n => h (n + j)) (hk N) _)

end Phi44.Proofs.Poisson

open Polynomial ComplexConjugate Finset
open scoped InnerProductSpace

namespace Phi44.Proofs.Poisson

/-- Admissible Hankel data of `paper/phi44.tex:3167`: a real sequence `h` all of whose Hankel
matrices `(h_{i+l})_{0 ≤ i,l < M}` are positive semidefinite, with `|h_l| ≤ h_0`. -/
structure HankelSeq where
  /-- The coefficients `h_l`, `l ≥ 0`. -/
  h : ℕ → ℝ
  /-- The Hankel matrices are positive semidefinite. -/
  psd : ∀ M : ℕ, (Matrix.of fun i l : Fin M => h ((i : ℕ) + l)).PosSemidef
  /-- The coefficients are bounded by `h_0`. -/
  bdd : ∀ l, |h l| ≤ h 0

/-- The complex polynomials carrying the Gram form of `H` (a type synonym of `ℂ[X]`). -/
def GramSpace (_H : HankelSeq) : Type := ℂ[X]

namespace GramSpace

variable (H : HankelSeq)

instance : AddCommGroup (GramSpace H) := inferInstanceAs (AddCommGroup ℂ[X])
instance : Module ℂ (GramSpace H) := inferInstanceAs (Module ℂ ℂ[X])

/-- A polynomial as an element of the Gram space. -/
def ofPoly : ℂ[X] →ₗ[ℂ] GramSpace H := LinearMap.id

/-- The polynomial underlying an element of the Gram space. -/
def toPoly : GramSpace H →ₗ[ℂ] ℂ[X] := LinearMap.id

@[simp] theorem toPoly_ofPoly (p : ℂ[X]) : toPoly H (ofPoly H p) = p := rfl

/-- The Gram form as a pre-inner product structure. -/
@[reducible] def core : PreInnerProductSpace.Core ℂ (GramSpace H) where
  inner f g := gram H.h (toPoly H f) (toPoly H g)
  conj_inner_symm f g := gram_conj_symm H.h _ _
  re_inner_nonneg f := by
    have := re_hankelFun_nonneg H.h 0 (by simpa using H.psd) (toPoly H f)
    simpa [gram] using this
  add_left f₁ f₂ g := gram_add_left H.h _ _ _
  smul_left f g c := gram_smul_left H.h c _ _

instance : SeminormedAddCommGroup (GramSpace H) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ _ _ (core H)

instance : InnerProductSpace ℂ (GramSpace H) := InnerProductSpace.ofCore (core H)

theorem inner_def (f g : GramSpace H) : ⟪f, g⟫_ℂ = gram H.h (toPoly H f) (toPoly H g) := rfl

theorem norm_sq_eq (f : GramSpace H) : ‖f‖ ^ 2 = (gram H.h (toPoly H f) (toPoly H f)).re := by
  rw [@norm_sq_eq_re_inner ℂ, inner_def]
  rfl

end GramSpace

/-- A nonnegative log-convex bounded sequence is nonincreasing at its first step:
`a_{n+1}² ≤ a_n a_{n+2}` and `a_n ≤ B` give `a_1 ≤ a_0`. -/
theorem logConvex_bdd_le {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n)
    (hc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) {B : ℝ} (hB : ∀ n, a n ≤ B) : a 1 ≤ a 0 := by
  by_contra hlt'
  have hlt := not_le.mp hlt'
  rcases (h0 0).lt_or_eq with ha0 | ha0
  · set r := a 1 / a 0 with hr
    have hr1 : 1 < r := by rw [hr, lt_div_iff₀ ha0, one_mul]; exact hlt
    have key : ∀ n, 0 < a n ∧ r * a n ≤ a (n + 1) := by
      intro n
      induction n with
      | zero => exact ⟨ha0, by rw [hr, div_mul_cancel₀ _ ha0.ne']⟩
      | succ n ih =>
        obtain ⟨hp, hle⟩ := ih
        have hp1 : 0 < a (n + 1) := lt_of_lt_of_le (by nlinarith) hle
        refine ⟨hp1, ?_⟩
        have h1 : r * a (n + 1) * a n ≤ a (n + 1) * a (n + 1) := by
          have := mul_le_mul_of_nonneg_left hle hp1.le
          nlinarith
        have h2 := hc n
        have h3 : r * a (n + 1) * a n ≤ a (n + 2) * a n := by nlinarith
        exact le_of_mul_le_mul_right h3 hp
    have grow : ∀ n, r ^ n * a 0 ≤ a n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := (key n).2
        have hr0 : 0 ≤ r := by linarith
        calc r ^ (n + 1) * a 0 = r * (r ^ n * a 0) := by ring
          _ ≤ r * a n := mul_le_mul_of_nonneg_left ih hr0
          _ ≤ a (n + 1) := this
    obtain ⟨n, hn⟩ := exists_nat_gt (B / (a 0 * (r - 1)))
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) n
    have hpos : 0 < a 0 * (r - 1) := mul_pos ha0 (by linarith)
    have h1 : B < n * (a 0 * (r - 1)) := by rwa [div_lt_iff₀ hpos] at hn
    have h2 : (1 + n * (r - 1)) * a 0 ≤ r ^ n * a 0 := by
      have := mul_le_mul_of_nonneg_right hbern ha0.le
      simpa using this
    have := (grow n).trans (hB n)
    nlinarith
  · have := hc 0
    rw [← ha0, zero_mul] at this
    have h1 : a 1 = 0 := by nlinarith [h0 1]
    linarith

namespace GramSpace

variable (H : HankelSeq)

theorem gram_X_pow_mul_self (n : ℕ) (p : ℂ[X]) :
    gram H.h (X ^ n * p) (X ^ n * p) = hankelFun H.h (X ^ (2 * n) * (pconj p * p)) := by
  rw [gram, pconj.map_mul, map_pow, pconj_X]
  congr 1
  ring

/-- `‖r^n f‖² ≤ h_0 (∑_a |f_a|)²`: the powers have bounded norm on each polynomial. -/
theorem norm_X_pow_mul_sq_le (n : ℕ) (p : ℂ[X]) :
    ‖ofPoly H (X ^ n * p)‖ ^ 2 ≤
      H.h 0 * (∑ a ∈ range (p.natDegree + 1), ‖p.coeff a‖) ^ 2 := by
  rw [norm_sq_eq, toPoly_ofPoly, gram_X_pow_mul_self,
    hankelFun_X_pow_mul H.h (2 * n) p p (Nat.lt_succ_self _) (Nat.lt_succ_self _)]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  have := H.bdd (a + b + 2 * n)
  have h1 : 0 ≤ ‖p.coeff a‖ * ‖p.coeff b‖ := by positivity
  nlinarith

/-- `‖r^{n+1} f‖² ≤ ‖r^n f‖ ‖r^{n+2} f‖` (Cauchy–Schwarz for the Gram form). -/
theorem norm_X_pow_succ_sq_le (n : ℕ) (p : ℂ[X]) :
    ‖ofPoly H (X ^ (n + 1) * p)‖ ^ 2 ≤
      ‖ofPoly H (X ^ n * p)‖ * ‖ofPoly H (X ^ (n + 2) * p)‖ := by
  have e : ‖ofPoly H (X ^ (n + 1) * p)‖ ^ 2 =
      RCLike.re ⟪ofPoly H (X ^ n * p), ofPoly H (X ^ (n + 2) * p)⟫_ℂ := by
    rw [@norm_sq_eq_re_inner ℂ, inner_def, inner_def, toPoly_ofPoly, toPoly_ofPoly,
      show X ^ (n + 1) * p = X * (X ^ n * p) by ring, gram_X_left,
      show X * (X * (X ^ n * p)) = X ^ (n + 2) * p by ring]
    rfl
  rw [e]
  exact re_inner_le_norm _ _

/-- Multiplication by `r` is a contraction for the Gram seminorm. -/
theorem norm_X_mul_le (p : ℂ[X]) : ‖ofPoly H (X * p)‖ ≤ ‖ofPoly H p‖ := by
  set S := ∑ a ∈ range (p.natDegree + 1), ‖p.coeff a‖
  have := logConvex_bdd_le (a := fun n => ‖ofPoly H (X ^ n * p)‖) (fun n => norm_nonneg _)
    (norm_X_pow_succ_sq_le H · p) (B := Real.sqrt (H.h 0 * S ^ 2))
    (fun n => (le_abs_self _).trans (Real.abs_le_sqrt (norm_X_pow_mul_sq_le H n p)))
  simpa using this

/-- Multiplication by `r` on the Gram space. -/
def mulXLin : GramSpace H →ₗ[ℂ] GramSpace H :=
  ofPoly H ∘ₗ LinearMap.mulLeft ℂ (X : ℂ[X]) ∘ₗ toPoly H

/-- Multiplication by `r` as a continuous linear contraction of the Gram space. -/
def mulX : GramSpace H →L[ℂ] GramSpace H :=
  (mulXLin H).mkContinuous 1 fun f => by
    rw [one_mul]
    exact norm_X_mul_le H (toPoly H f)

theorem mulX_ofPoly (p : ℂ[X]) : mulX H (ofPoly H p) = ofPoly H (X * p) := rfl

theorem inner_mulX_left (f g : GramSpace H) : ⟪mulX H f, g⟫_ℂ = ⟪f, mulX H g⟫_ℂ := by
  rw [inner_def, inner_def]
  exact gram_X_left H.h _ _

end GramSpace

open GramSpace UniformSpace

/-- The Hilbert space of `paper/phi44.tex:3167`: the completion of the polynomials modulo the null
vectors of the Gram form `⟨r^i, r^l⟩ = h_{i+l}`. -/
abbrev GramHilbert (H : HankelSeq) : Type := Completion (GramSpace H)

/-- Multiplication by `r`, extended to the completion. -/
def gramOp (H : HankelSeq) : GramHilbert H →L[ℂ] GramHilbert H := (mulX H).completion

/-- The constant polynomial `1` in the completion. -/
def gramVec (H : HankelSeq) : GramHilbert H := ((ofPoly H 1 : GramSpace H) : GramHilbert H)

variable (H : HankelSeq)

theorem gramOp_coe (f : GramSpace H) : gramOp H f = (mulX H f : GramHilbert H) :=
  ContinuousLinearMap.completion_apply_coe _ _

theorem gramOp_pow_coe (m : ℕ) (p : ℂ[X]) :
    (gramOp H ^ m) (ofPoly H p : GramHilbert H) = (ofPoly H (X ^ m * p) : GramHilbert H) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    change (gramOp H ^ m) (gramOp H (ofPoly H p : GramHilbert H)) = _
    rw [gramOp_coe, mulX_ofPoly, ih]
    congr 2
    ring

/-- The moments: `⟨1, T^m 1⟩ = h_m`. -/
theorem inner_gramVec_pow (m : ℕ) : ⟪gramVec H, (gramOp H ^ m) (gramVec H)⟫_ℂ = (H.h m : ℂ) := by
  rw [gramVec, gramOp_pow_coe, Completion.inner_coe, inner_def, toPoly_ofPoly, toPoly_ofPoly,
    gram, map_one, one_mul, mul_one, hankelFun_X_pow]

theorem gramOp_isSymmetric : (gramOp H : GramHilbert H →ₗ[ℂ] GramHilbert H).IsSymmetric := by
  intro x y
  refine Completion.induction_on₂ x y
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a b => ?_
  change ⟪gramOp H a, (b : GramHilbert H)⟫_ℂ = ⟪(a : GramHilbert H), gramOp H b⟫_ℂ
  rw [gramOp_coe, gramOp_coe, Completion.inner_coe, Completion.inner_coe, inner_mulX_left]

/-- Multiplication by `r` is self-adjoint on the completion. -/
theorem isSelfAdjoint_gramOp : IsSelfAdjoint (gramOp H) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (gramOp_isSymmetric H)

/-- Multiplication by `r` is a contraction on the completion. -/
theorem norm_gramOp_le : ‖gramOp H‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  refine Completion.induction_on x
    (isClosed_le (by fun_prop) (by fun_prop)) fun a => ?_
  rw [gramOp_coe, Completion.norm_coe, Completion.norm_coe, one_mul]
  exact norm_X_mul_le H (toPoly H a)

/-- On axes (shifted Hankel matrices positive semidefinite) multiplication by `r` is positive. -/
theorem gramOp_isPositive
    (hk : ∀ M : ℕ, (Matrix.of fun i l : Fin M => H.h ((i : ℕ) + l + 1)).PosSemidef) :
    (gramOp H).IsPositive := by
  refine ⟨gramOp_isSymmetric H, fun x => ?_⟩
  refine Completion.induction_on x
    (isClosed_le continuous_const (by unfold ContinuousLinearMap.reApplyInnerSelf; fun_prop))
    fun a => ?_
  rw [ContinuousLinearMap.reApplyInnerSelf, gramOp_coe, Completion.inner_coe, inner_def]
  have := re_hankelFun_nonneg H.h 1 hk (toPoly H a)
  rw [pow_one] at this
  have hmul : toPoly H (mulX H a) = X * toPoly H a := rfl
  rw [hmul]
  change 0 ≤ (gram H.h (X * toPoly H a) (toPoly H a)).re
  rw [gram, pconj.map_mul, pconj_X]
  convert this using 3
  ring

end Phi44.Proofs.Poisson

open MeasureTheory Set
open scoped InnerProductSpace CompactlySupported

namespace Phi44.Proofs.Poisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Scalar spectral measure.** If the real spectrum of `T` lies in `[a, b]` (we apply it to
self-adjoint `T`, for which `cfc` is the continuous functional calculus), then for
every vector `ξ` there is a finite measure `ν` on `ℝ` with `ν([a,b]ᶜ) = 0` and
`∫ f dν = Re ⟨ξ, f(T) ξ⟩` for every continuous `f : ℝ → ℝ`. -/
theorem exists_spectralMeasure (T : E →L[ℂ] E) {a b : ℝ} (hab : a ≤ b)
    (hspec : spectrum ℝ T ⊆ Icc a b) (ξ : E) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Icc a b)ᶜ = 0 ∧
      ∀ f : ℝ → ℝ, Continuous f → ∫ r, f r ∂ν = RCLike.re ⟪ξ, cfc f T ξ⟫_ℂ := by
  let ext : C_c(Icc a b, ℝ) → ℝ → ℝ := fun F => IccExtend hab F
  have hext : ∀ F, Continuous (ext F) := fun F => F.continuous.Icc_extend'
  let Λ₀ : C_c(Icc a b, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => RCLike.re ⟪ξ, cfc (ext F) T ξ⟫_ℂ
      map_add' := fun F G => by
        have e : ext (F + G) = fun x => ext F x + ext G x := rfl
        rw [e, cfc_add T (ext F) (ext G) (hext F).continuousOn (hext G).continuousOn,
          add_apply, inner_add_right, map_add]
      map_smul' := fun c F => by
        have e : ext (c • F) = fun x => c • ext F x := rfl
        rw [e, cfc_smul c (ext F) T (hext F).continuousOn, smul_apply,
          RCLike.real_smul_eq_coe_smul (K := ℂ) c, inner_smul_real_right]
        simp }
  have hpos : ∀ F, 0 ≤ F → 0 ≤ Λ₀ F := by
    intro F hF
    have h0 : 0 ≤ cfc (ext F) T := cfc_nonneg fun x _ => hF _
    rw [ContinuousLinearMap.nonneg_iff_isPositive] at h0
    exact h0.re_inner_nonneg_right ξ
  let Λ : C_c(Icc a b, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ₀ hpos
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let ν₀ := RealRMK.rieszMeasure Λ
  have hfin : IsFiniteMeasure ν₀ := by
    refine ⟨lt_of_le_of_lt (RealRMK.rieszMeasure_le_of_eq_one Λ
      (f := CompactlySupportedContinuousMap.continuousMapEquiv (ContinuousMap.const _ 1))
      (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)) ENNReal.ofReal_lt_top⟩
  refine ⟨ν₀.map Subtype.val, Measure.isFiniteMeasure_map _ _, ?_, fun f hf => ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
    convert measure_empty (μ := ν₀)
    ext x
    simp
  · rw [integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]
    let F : C_c(Icc a b, ℝ) :=
      CompactlySupportedContinuousMap.continuousMapEquiv ⟨fun x => f x, by fun_prop⟩
    have := RealRMK.integral_rieszMeasure Λ F
    refine this.trans ?_
    change RCLike.re ⟪ξ, cfc (ext F) T ξ⟫_ℂ = _
    congr 3
    refine cfc_congr fun x hx => ?_
    exact IccExtend_of_mem hab _ (hspec hx)

/-- The real spectrum of a contraction lies in `[-1, 1]`. -/
theorem spectrum_subset_Icc_of_norm_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) (hT : ‖T‖ ≤ 1) :
    spectrum ℝ T ⊆ Icc (-1) 1 := by
  intro x hx
  have h1 := spectrum.subset_closedBall_norm_mul T hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
  have h2 : ‖T‖ * ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
    (mul_le_mul hT ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact abs_le.mp (h1.trans h2)

/-- The real spectrum of `gramOp` lies in `[-1, 1]`. -/
theorem spectrum_gramOp_subset (H : HankelSeq) : spectrum ℝ (gramOp H) ⊆ Icc (-1) 1 :=
  spectrum_subset_Icc_of_norm_le_one (gramOp H) (norm_gramOp_le H)

/-- On axes the real spectrum of `gramOp` lies in `[0, 1]`. -/
theorem spectrum_gramOp_subset_axial (H : HankelSeq)
    (hk : ∀ M : ℕ, (Matrix.of fun i l : Fin M => H.h ((i : ℕ) + l + 1)).PosSemidef) :
    spectrum ℝ (gramOp H) ⊆ Icc 0 1 := by
  intro x hx
  have h0 : 0 ≤ gramOp H := ContinuousLinearMap.nonneg_iff_isPositive.mpr (gramOp_isPositive H hk)
  exact ⟨spectrum_nonneg_of_nonneg h0 hx, (spectrum_gramOp_subset H hx).2⟩

/-- The moments of a spectral measure of `gramOp` at `1` are the `h_l`. -/
theorem integral_pow_of_spectral (H : HankelSeq) {ν : Measure ℝ}
    (hν : ∀ f : ℝ → ℝ, Continuous f →
      ∫ r, f r ∂ν = RCLike.re ⟪gramVec H, cfc f (gramOp H) (gramVec H)⟫_ℂ) (l : ℕ) :
    ∫ r, r ^ l ∂ν = H.h l := by
  rw [hν _ (continuous_pow l), cfc_pow_id (R := ℝ) (gramOp H) l (isSelfAdjoint_gramOp H),
    inner_gramVec_pow]
  simp

/-- A bounded real Hankel sequence is represented on `[-1,1]`. Positivity of the
shifted form puts the spectrum in `[0,1]` and hence removes negative mass. -/
public theorem exists_moment_measure (a : ℕ → ℝ) (hb : ∀ n, |a n| ≤ a 0)
    (hp : ∀ N : ℕ, (Matrix.of fun i j : Fin N => a ((i : ℕ) + j)).PosSemidef) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Icc (-1) 1)ᶜ = 0 ∧
      (∀ n : ℕ, ∫ r, r ^ n ∂ν = a n) ∧
      ((∀ N : ℕ, (Matrix.of fun i j : Fin N => a ((i : ℕ) + j + 1)).PosSemidef) →
        ν (Iio 0) = 0) := by
  let H : HankelSeq := ⟨a, hp, hb⟩
  by_cases hs : ∀ N : ℕ, (Matrix.of fun i j : Fin N => a ((i : ℕ) + j + 1)).PosSemidef
  · obtain ⟨ν, hfin, hsupp, hν⟩ :=
      exists_spectralMeasure (gramOp H) zero_le_one (spectrum_gramOp_subset_axial H hs) (gramVec H)
    exact ⟨ν, hfin, measure_mono_null (by
      intro r hr hr'
      exact hr ⟨le_trans (by norm_num) hr'.1, hr'.2⟩) hsupp,
      integral_pow_of_spectral H hν, fun _ =>
        measure_mono_null (t := (Icc (0 : ℝ) 1)ᶜ)
          (fun _ hr hr' => (not_lt_of_ge hr'.1) hr) hsupp⟩
  · obtain ⟨ν, hfin, hsupp, hν⟩ :=
      exists_spectralMeasure (gramOp H) (by norm_num) (spectrum_gramOp_subset H) (gramVec H)
    exact ⟨ν, hfin, hsupp, integral_pow_of_spectral H hν, fun h => (hs h).elim⟩

end Phi44.Proofs.Poisson
