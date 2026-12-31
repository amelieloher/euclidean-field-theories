module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Ring
import Phi44.Proofs.S8a.StepA.GaussianIBP

/-! Variance-scaled Hermite polynomials and their Gaussian inner products,
as used in Lemma 8.7, paper lines 1911–1921. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal ContDiff

namespace Phi44.Proofs.StepWick

/-- Hermite polynomials with variance parameter, evaluated in a commutative ring. -/
@[expose] public def hermite {R : Type*} [CommRing R] (a : R) : ℕ → R → R
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => x * hermite a (n + 1) x - (n + 1 : ℕ) * a * hermite a n x

public theorem hermite_two {R : Type*} [CommRing R] (a x : R) :
    hermite a 2 x = x ^ 2 - a := by
  norm_num [hermite, pow_two]

public theorem hermite_three {R : Type*} [CommRing R] (a x : R) :
    hermite a 3 x = x ^ 3 - 3 * a * x := by
  norm_num [hermite]
  ring

public theorem hermite_four {R : Type*} [CommRing R] (a x : R) :
    hermite a 4 x = x ^ 4 - 6 * a * x ^ 2 + 3 * a ^ 2 := by
  norm_num [hermite]
  ring

public theorem hermite_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a x : R) (n : ℕ) : f (hermite a n x) = hermite (f a) n (f x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hermite]
  | one => rfl
  | more n h₀ h₁ => simp only [hermite, map_sub, map_mul, map_natCast, h₀, h₁]

public theorem hermite_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {D : E →L[ℝ] ℝ} {x : E} (hu : HasFDerivAt u D x) (a : ℝ) (n : ℕ) :
    HasFDerivAt (fun z => hermite a (n + 1) (u z)) ((((n + 1 : ℕ) : ℝ) * hermite a n (u x)) • D) x := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [hermite] using hu
  | one =>
    change HasFDerivAt (fun z => hermite a 2 (u z)) ((2 * u x) • D) x
    simpa only [hermite_two, Nat.cast_ofNat, Nat.reduceSub, pow_one, nsmul_eq_mul] using (hu.pow 2).sub_const a
  | more n h₀ h₁ =>
    change HasFDerivAt
      (fun z => u z * hermite a (n + 2) (u z) - ((n + 2 : ℕ) : ℝ) * a * hermite a (n + 1) (u z)) _ x
    convert (hu.fun_mul h₁).sub (h₀.const_mul (((n + 2 : ℕ) : ℝ) * a)) using 1
    ext v
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one, hermite]
    ring

public theorem hermite_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (a : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun z => hermite a n (u z)) := by
  induction n using Nat.twoStepInduction with
  | zero => exact contDiff_const
  | one => exact hu
  | more n h₀ h₁ => exact (hu.mul h₁).sub (contDiff_const.mul h₀)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The Gaussian on the field space with its product norm. -/
@[expose] public noncomputable def centered (C : Matrix I I ℝ) : Measure (I → ℝ) :=
  (multivariateGaussian 0 C).map WithLp.ofLp

public instance centered_isGaussian (C : Matrix I I ℝ) : IsGaussian (centered C) :=
  isGaussian_map_equiv (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ))

public theorem memLp_mul_all {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ}
    (hf : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp f p μ)
    (hg : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp g p μ)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp (fun z => f z * g z) p μ := by
  have hp2 := ENNReal.mul_ne_top hp (show (2 : ℝ≥0∞) ≠ ⊤ from ENNReal.ofNat_ne_top)
  let : ENNReal.HolderTriple (p * 2) (p * 2) p :=
    ⟨by rw [ENNReal.mul_inv (Or.inr ENNReal.ofNat_ne_top) (Or.inl hp),
      ← div_eq_mul_inv, ENNReal.add_halves]⟩
  exact (hf _ hp2).mul (hg _ hp2)

public theorem hermite_memLp {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp f p μ) (a : ℝ) (n : ℕ) :
    ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp (fun z => hermite a n (f z)) p μ := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun _ _ => memLp_const _
  | one => exact hf
  | more n h₀ h₁ => exact fun p hp => (memLp_mul_all hf h₁ p hp).sub ((h₀ p hp).const_mul _)

@[expose] public noncomputable def row (u : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, u i • ContinuousLinearMap.proj i

omit [DecidableEq I] in
public theorem row_apply (u x : I → ℝ) : row u x = u ⬝ᵥ x := by
  simp only [row, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]

/-- Covariance of two linear observables under the centered Gaussian. -/
@[expose] public noncomputable def pairing (C : Matrix I I ℝ) (u v : I → ℝ) : ℝ :=
  u ⬝ᵥ (C *ᵥ v)

omit [DecidableEq I] in
private theorem pairing_comm (C : Matrix I I ℝ) (hC : C.IsSymm) (u v : I → ℝ) :
    pairing C u v = pairing C v u := by
  unfold pairing
  rw [← dotProduct_transpose_mulVec, hC.eq, dotProduct_comm]

private theorem ibp (C : Matrix I I ℝ) (hC : C.PosDef)
    (u : I → ℝ) (F : (I → ℝ) → ℝ) (hF : Differentiable ℝ F)
    (h₀ : Integrable F (centered C))
    (h₁ : Integrable (fun x => fderiv ℝ F x (C *ᵥ u)) (centered C))
    (h₂ : Integrable (fun x => row u x * F x) (centered C)) :
    ∫ x, row u x * F x ∂centered C = ∫ x, fderiv ℝ F x (C *ᵥ u) ∂centered C := by
  have eq (x : I → ℝ) : (C *ᵥ u) ⬝ᵥ (C⁻¹ *ᵥ x) = row u x := by
    rw [row_apply, dotProduct_comm (C *ᵥ u), ← dotProduct_transpose_mulVec C u (C⁻¹ *ᵥ x),
      hC.posSemidef.isHermitian.isSymm.eq, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit), one_mulVec]
  unfold centered at h₀ h₁ h₂ ⊢
  simpa only [eq] using (stepA_gaussian_ibp hC F hF (C *ᵥ u) h₀ h₁ (by simpa only [eq] using h₂)).symm

private theorem hermite_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {D : E →L[ℝ] ℝ} {x : E} (hu : HasFDerivAt u D x) (a : ℝ) (n : ℕ) :
    HasFDerivAt (fun z => hermite a n (u z)) (((n : ℝ) * hermite a (n - 1) (u x)) • D) x := by
  cases n with
  | zero => simpa only [Nat.cast_zero, zero_mul, zero_smul, hermite] using (hasFDerivAt_const (1 : ℝ) x)
  | succ n => exact hermite_hasFDerivAt hu a n

private theorem hermite_raise (a x : ℝ) (n : ℕ) :
    hermite a (n + 1) x = x * hermite a n x - n * a * hermite a (n - 1) x := by
  cases n <;> simp only [hermite]
  · simp
  · rfl

private theorem inner_recurrence (C : Matrix I I ℝ) (hC : C.PosDef)
    (u v : I → ℝ) (n m : ℕ) :
    let U := fun k x => hermite (pairing C u u) k (row u x)
    let V := fun k x => hermite (pairing C v v) k (row v x)
    (∫ x, U (n + 1) x * V m x ∂centered C) =
      (m : ℝ) * pairing C u v * (∫ x, U n x * V (m - 1) x ∂centered C) := by
  dsimp only
  let U := fun k x => hermite (pairing C u u) k (row u x)
  let V := fun k x => hermite (pairing C v v) k (row v x)
  let μ := centered C
  have hU (k : ℕ) := hermite_memLp (fun p hp => IsGaussian.memLp_dual μ (row u) p hp) (pairing C u u) k
  have hV (k : ℕ) := hermite_memLp (fun p hp => IsGaussian.memLp_dual μ (row v) p hp) (pairing C v v) k
  have hUV (k l : ℕ) : Integrable (fun x => U k x * V l x) μ :=
    ((hU k 2 (by simp)).integrable_mul (hV l 2 (by simp)))
  have hrow : Integrable (fun x => row u x * (U n x * V m x)) μ := by
    exact (IsGaussian.memLp_dual μ (row u) 2 (by simp)).integrable_mul
      (memLp_mul_all (hU n) (hV m) 2 (by simp))
  have hc := pairing_comm C hC.posSemidef.isHermitian.isSymm u v
  have hd (x : I → ℝ) :
      fderiv ℝ (fun x => U n x * V m x) x (C *ᵥ u) =
        ((n : ℝ) * pairing C u u) * (U (n - 1) x * V m x) +
        ((m : ℝ) * pairing C u v) * (U n x * V (m - 1) x) := by
    rw [((hermite_derivative (row u).hasFDerivAt (pairing C u u) n).fun_mul
      (hermite_derivative (row v).hasFDerivAt (pairing C v v) m)).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, row_apply, smul_eq_mul, pairing]
    rw [show v ⬝ᵥ (C *ᵥ u) = u ⬝ᵥ (C *ᵥ v) from hc.symm]
    simp only [U, V, row_apply, pairing]
    ring
  have hi₀ := (hUV (n - 1) m).const_mul ((n : ℝ) * pairing C u u)
  have hi₁ := (hUV n (m - 1)).const_mul ((m : ℝ) * pairing C u v)
  have hparts := ibp C hC u (fun x => U n x * V m x)
    (fun x => ((hermite_derivative (row u).hasFDerivAt (pairing C u u) n).fun_mul
      (hermite_derivative (row v).hasFDerivAt (pairing C v v) m)).differentiableAt)
    (hUV n m) (by
      have hh := hi₀.add hi₁
      change Integrable (fun x => ((n : ℝ) * pairing C u u) * (U (n - 1) x * V m x) +
        ((m : ℝ) * pairing C u v) * (U n x * V (m - 1) x)) μ at hh
      simpa only [hd] using hh) hrow
  simp only [hd] at hparts
  have hsum : (∫ x, ((n : ℝ) * pairing C u u) * (U (n - 1) x * V m x) +
          ((m : ℝ) * pairing C u v) * (U n x * V (m - 1) x) ∂μ) = _ := integral_add hi₀ hi₁
  change (∫ x, row u x * (U n x * V m x) ∂μ) = _ at hparts
  rw [hsum] at hparts
  simp only [integral_const_mul] at hparts
  change (∫ x, U (n + 1) x * V m x ∂μ) = _
  have hshift (x : I → ℝ) : U (n + 1) x * V m x =
      row u x * (U n x * V m x) - ((n : ℝ) * pairing C u u) * (U (n - 1) x * V m x) := by
    simp only [U, hermite_raise]
    ring
  simp only [hshift, integral_sub hrow hi₀, integral_const_mul]
  linarith only [hparts]

/-- Wick orthogonality for two linear observables, allowing the two rows to coincide. -/
public theorem hermite_inner (C : Matrix I I ℝ) (hC : C.PosDef) (u v : I → ℝ) (n m : ℕ) :
    (∫ x, hermite (pairing C u u) n (row u x) * hermite (pairing C v v) m (row v x) ∂centered C) =
      if n = m then (n.factorial : ℝ) * pairing C u v ^ n else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [hermite]
    | succ m =>
      have hh := inner_recurrence C hC v u m 0
      simpa only [Nat.zero_ne_add_one, ite_false, mul_comm, Nat.cast_zero, zero_mul, mul_zero] using hh
  | succ n ih =>
    rw [inner_recurrence C hC u v n m]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.succ.injEq, ih]
      by_cases h : n = m
      · subst m
        simp only [ite_true, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        ring
      · simp only [h, ite_false, mul_zero]

end Phi44.Proofs.StepWick
