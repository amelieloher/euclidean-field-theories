module

public import Phi44.Proofs.Foundations.GPPS.Expand.Quartic
import Phi44.Proofs.Foundations.GPPS.Expand.Taylor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Quartic domination of finite-volume interaction and monomial factors. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GPPSExpand

variable {I : Type*}

/-- Evaluation with the ghost spin pinned to one. -/
@[expose] def pinned (φ : I → ℝ) (i : Option I) : ℝ := i.elim 1 φ

theorem continuous_pinned (i : Option I) : Continuous (fun φ : I → ℝ => pinned φ i) := by
  cases i with
  | none => exact continuous_const
  | some i => exact continuous_apply i

variable [Fintype I]

private theorem pinned_sq_le (φ : I → ℝ) (i : Option I) :
    pinned φ i ^ 2 ≤ 1 + ∑ j, φ j ^ 2 := by
  classical
  cases i with
  | none =>
    have h : 0 ≤ ∑ j, φ j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change (1 : ℝ) ^ 2 ≤ _
    linarith only [h]
  | some i =>
    have h : φ i ^ 2 ≤ ∑ j, φ j ^ 2 :=
      Finset.single_le_sum (f := fun j => φ j ^ 2) (fun j _ => sq_nonneg (φ j))
        (Finset.mem_univ i)
    change φ i ^ 2 ≤ _
    linarith only [h]

private theorem abs_pinned_mul_le (φ : I → ℝ) (i j : Option I) :
    |pinned φ i * pinned φ j| ≤ 1 + ∑ k, φ k ^ 2 := by
  rw [abs_mul]
  have hi := pinned_sq_le φ i
  have hj := pinned_sq_le φ j
  rw [← sq_abs (pinned φ i)] at hi
  rw [← sq_abs (pinned φ j)] at hj
  nlinarith only [hi, hj, sq_nonneg (|pinned φ i| - |pinned φ j|)]

omit [Fintype I] in
/-- The factor for one oriented representative of an unordered bond. -/
@[expose] def interaction {E : Type*} (l r : E → Option I) (K : E → ℝ) (e : E) (φ : I → ℝ) : ℝ :=
  K e * (pinned φ (l e) * pinned φ (r e))

omit [Fintype I] in
theorem continuous_interaction {E : Type*} (l r : E → Option I) (K : E → ℝ) (e : E) :
    Continuous (interaction l r K e) :=
  continuous_const.mul ((continuous_pinned _).mul (continuous_pinned _))

/-- The additive log density of the independent reference spins. -/
@[expose] def referenceLog (g lam : ℝ) (φ : I → ℝ) : ℝ := ∑ i, logDensity g lam (φ i)

/-- The product moment in the finite set of ordinary coordinates. -/
@[expose] def spinPower (A : I → ℕ) (φ : I → ℝ) : ℝ := ∏ i, φ i ^ A i

theorem continuous_referenceLog (g lam : ℝ) : Continuous (referenceLog (I := I) g lam) := by
  unfold referenceLog logDensity
  fun_prop

theorem continuous_spinPower (A : I → ℕ) : Continuous (spinPower A) := by
  unfold spinPower
  fun_prop

private theorem norm_spinPower_le (A : I → ℕ) (φ : I → ℝ) :
    ‖spinPower A φ‖ ≤ Real.exp (∑ i, (A i : ℝ) * φ i ^ 2) := by
  rw [spinPower, Real.norm_eq_abs, Finset.abs_prod, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_exp_sq _) _

theorem integrable_absolute_interaction {E : Type*} [Fintype E] {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (l r : E → Option I) (K : E → ℝ) (A : I → ℕ) :
    Integrable (fun φ => ‖Real.exp (referenceLog g lam φ) * spinPower A φ‖ *
      Real.exp (∑ e, |interaction l r K e φ|)) := by
  let C := ∑ e, |K e|
  have hp : Integrable (fun φ : I → ℝ =>
      ∏ i, Real.exp (logDensity g lam (φ i) + (C + A i) * φ i ^ 2)) :=
    Integrable.fintype_prod (μ := fun _ => volume) fun i =>
      integrable_quadratic_tilt hg lam (C + A i)
  refine (hp.const_mul (Real.exp C)).mono' ?_ (Filter.Eventually.of_forall fun φ => ?_)
  · exact (((Real.continuous_exp.comp (continuous_referenceLog g lam)).mul
      (continuous_spinPower A)).norm.mul (Real.continuous_exp.comp
        (continuous_finsetSum Finset.univ fun e _ => (continuous_interaction l r K e).abs))).aestronglyMeasurable
  have hK : ∑ e, |interaction l r K e φ| ≤ C * (1 + ∑ i, φ i ^ 2) := by
    dsimp only [C]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [interaction, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_pinned_mul_le φ _ _) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (referenceLog g lam φ) * Real.exp (∑ i, (A i : ℝ) * φ i ^ 2) *
          Real.exp (∑ e, |interaction l r K e φ|) := by
      gcongr
      simpa only [Real.norm_eq_abs] using norm_spinPower_le A φ
    _ ≤ Real.exp (referenceLog g lam φ) * Real.exp (∑ i, (A i : ℝ) * φ i ^ 2) *
          Real.exp (C * (1 + ∑ i, φ i ^ 2)) := by gcongr
    _ = _ := by
      rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [referenceLog, mul_add, mul_one, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      ring

/-- The absolutely dominated Taylor series integrated against unnormalized reference weights. -/
theorem hasSum_volume_interaction {E : Type*} [Fintype E] {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (l r : E → Option I) (K : E → ℝ) (A : I → ℕ) :
    HasSum (fun n : E → ℕ => ∫ φ, (Real.exp (referenceLog g lam φ) * spinPower A φ) *
      ∏ e, interaction l r K e φ ^ n e / (n e).factorial)
      (∫ φ, Real.exp (referenceLog g lam φ + ∑ e, interaction l r K e φ) * spinPower A φ) := by
  have hm : Measurable (fun φ => Real.exp (referenceLog g lam φ) * spinPower A φ) :=
    ((Real.continuous_exp.comp (continuous_referenceLog (I := I) g lam)).mul
    (continuous_spinPower A)).measurable
  have h := hasSum_integral_exp_bonds hm (fun e => (continuous_interaction l r K e).measurable)
    (integrable_absolute_interaction hg lam l r K A)
  simp only [Real.exp_add]
  simpa only [mul_right_comm] using h

/-- The spin monomial is integrable against the full unnormalized density. -/
theorem integrable_volume_interaction {E : Type*} [Fintype E] {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (l r : E → Option I) (K : E → ℝ) (A : I → ℕ) :
    Integrable (fun φ => Real.exp (referenceLog g lam φ + ∑ e, interaction l r K e φ) *
      spinPower A φ) := by
  have hc : Continuous (fun φ => Real.exp (referenceLog g lam φ +
      ∑ e, interaction l r K e φ) * spinPower A φ) := (Real.continuous_exp.comp ((continuous_referenceLog (I := I) g lam).add
    (continuous_finsetSum Finset.univ fun e _ => continuous_interaction l r K e))).mul (continuous_spinPower A)
  refine (integrable_absolute_interaction hg lam l r K A).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun φ => ?_)
  rw [Real.exp_add, mul_right_comm, norm_mul]
  rw [Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  gcongr with e _
  exact le_abs_self (interaction l r K e φ)

variable [DecidableEq I]

/-- The number of endpoints at one ordinary vertex in a finite bond expansion. -/
@[expose] def endpointCount {E : Type*} [Fintype E] (l r : E → Option I)
    (n : E → ℕ) (i : I) : ℕ :=
  ∑ e, ((if some i = l e then n e else 0) + (if some i = r e then n e else 0))

private theorem pinned_pow_prod (φ : I → ℝ) (j : Option I) (k : ℕ) :
    pinned φ j ^ k = ∏ i : I, φ i ^ (if some i = j then k else 0) := by
  classical
  cases j with
  | none => simp [pinned]
  | some i =>
    rw [Finset.prod_eq_single i]
    · simp [pinned]
    · intro j _ hj
      simp [hj]
    · simp

private theorem taylor_monomial {E : Type*} [Fintype E]
    (l r : E → Option I) (K : E → ℝ) (A : I → ℕ) (n : E → ℕ) (φ : I → ℝ) :
    spinPower A φ * (∏ e, interaction l r K e φ ^ n e / (n e).factorial) =
      (∏ e, K e ^ n e / (n e).factorial) *
        ∏ i, φ i ^ (endpointCount l r n i + A i) := by
  classical
  have he (e : E) : interaction l r K e φ ^ n e / (n e).factorial =
      (K e ^ n e / (n e).factorial) *
        ∏ i, φ i ^ ((if some i = l e then n e else 0) + (if some i = r e then n e else 0)) := by
    rw [interaction, mul_pow, mul_pow, mul_div_right_comm]
    simp_rw [pow_add]
    rw [Finset.prod_mul_distrib, ← pinned_pow_prod, ← pinned_pow_prod]
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset I))]
  simp only [endpointCount, pow_add, Finset.prod_mul_distrib, spinPower, Finset.prod_pow_eq_pow_sum,
    Finset.sum_add_distrib]
  ring

/-- The one-site partition function used to convert raw integrals to reference moments. -/
@[expose] def singlePartition (g lam : ℝ) : ℝ := ∫ s, Real.exp (logDensity g lam s)

theorem singlePartition_pos {g : ℝ} (hg : 0 < g) (lam : ℝ) :
    0 < singlePartition g lam := integral_exp_pos (integrable_single_density hg lam)

private theorem integral_single_raw {g : ℝ} (hg : 0 < g) (lam : ℝ) (k : ℕ) :
    (∫ s, Real.exp (logDensity g lam s) * s ^ k) = singlePartition g lam * GPPS.singleMoment g lam k := by
  rw [GPPS.singleMoment, singleLaw_eq_tilted hg, integral_tilted, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun s => ?_
  simp only [smul_eq_mul]
  change _ = singlePartition g lam * (Real.exp (logDensity g lam s) / singlePartition g lam * s ^ k)
  field_simp [(singlePartition_pos hg lam).ne']

/-- The Taylor coefficients after integrating out each ordinary spin. -/
theorem hasSum_volume_moments {E : Type*} [Fintype E] {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (l r : E → Option I) (K : E → ℝ) (A : I → ℕ) :
    HasSum (fun n : E → ℕ => (∏ e, K e ^ n e / (n e).factorial) *
      ∏ i, GPPS.singleMoment g lam (endpointCount l r n i + A i))
      ((∫ φ, Real.exp (referenceLog g lam φ + ∑ e, interaction l r K e φ) * spinPower A φ) /
        (singlePartition g lam ^ Fintype.card I)) := by
  have h := (hasSum_volume_interaction hg lam l r K A).div_const
    (singlePartition g lam ^ Fintype.card I)
  convert h using 1
  funext n
  symm
  let B := ∏ e, K e ^ n e / ((n e).factorial : ℝ)
  let k := fun i => endpointCount l r n i + A i
  have hf (φ : I → ℝ) : (Real.exp (referenceLog g lam φ) * spinPower A φ) *
      (∏ e, interaction l r K e φ ^ n e / (n e).factorial) =
        B * (∏ i, Real.exp (logDensity g lam (φ i)) * φ i ^ k i) := by
    rw [mul_assoc, taylor_monomial, referenceLog, Real.exp_sum, Finset.prod_mul_distrib]
    dsimp only [B, k]
    ring
  simp_rw [hf, integral_const_mul,
    integral_fintype_prod_volume_eq_prod (fun i s => Real.exp (logDensity g lam s) * s ^ k i),
    integral_single_raw hg lam,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  change B * (singlePartition g lam ^ Fintype.card I * ∏ i, GPPS.singleMoment g lam (k i)) /
      singlePartition g lam ^ Fintype.card I = B * ∏ i, GPPS.singleMoment g lam (k i)
  field_simp [(singlePartition_pos hg lam).ne']

end Phi44.Proofs.GPPSExpand
