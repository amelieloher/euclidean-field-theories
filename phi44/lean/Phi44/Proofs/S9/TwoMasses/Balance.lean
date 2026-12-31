module

public import Phi44.Proofs.S9.TwoMasses.Taylor
public import Phi44.Proofs.S9.TwoMasses.Fluctuations
public import Phi44.Proofs.S9.TwoMasses.GaussianCurvature
import Phi44.Proofs.S8b.Shoot.EntryReference
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Ring

/-! The curvature comparison with the spatial average, paper lines 2834–2839. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix ContDiff ProbabilityTheory

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}

private theorem card_cast (N : ℕ) [NeZero N] :
    (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 4 := by
  simp [TorusSite, ZMod.card]

private theorem mean_centered_sum (φ : TorusField N) :
    ∑ x, (φ x - twoMassesFieldMean φ) = 0 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_cast,
    twoMassesFieldMean, twoMassesSpinSum, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hn),
    one_mul, sub_self]

private theorem mean_abs_integrable {μ : Measure (TorusField N)} [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    Integrable (fun φ => |twoMassesFieldMean φ|) μ := by
  have hi (x : TorusSite N) : MemLp (fun φ : TorusField N => φ x) 2 μ :=
    hμ.mono (measurable_pi_apply x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ => norm_le_pi_norm φ x)
  have hs : MemLp (twoMassesSpinSum (N := N)) 2 μ := memLp_finsetSum _ fun i _ => hi i
  exact ((hs.const_mul ((N : ℝ) ^ 4)⁻¹).integrable (by norm_num)).abs

private theorem curvature_integrable {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]
    (hH : IsRegularEnergy H) : Integrable (twoMassesCurvature H 1) μ := by
  obtain ⟨C, hC⟩ := hH.2.2.2 2 le_rfl
  have hh := hH.1.continuous_iteratedFDeriv (m := 2) (by norm_num)
  have hcont : Continuous (twoMassesCurvature H 1) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => TorusField N) ℝ ![1, 1]).continuous.comp hh
  refine (integrable_const (C * ‖(1 : TorusField N)‖ ^ 2)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  unfold twoMassesCurvature
  refine ((iteratedFDeriv ℝ 2 H z).le_opNorm _).trans ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_two]
  exact mul_le_mul_of_nonneg_right (hC z) (sq_nonneg _)

/-- The reference-site second moments are its covariance diagonal entries. -/
public theorem twoMasses_ref_square_integral {b m : ℕ} [NeZero b] {ν t : ℝ}
    (hC : (refCov b m N ν t).PosDef) (x : TorusSite N) :
    Integrable (fun φ => φ x ^ 2) (refLaw b m N ν t) ∧
      ∫ φ, φ x ^ 2 ∂refLaw b m N ν t = refCov b m N ν t 0 0 := by
  let μ := refLaw b m N ν t
  let f : TorusField N → ℝ := fun φ => φ x
  let d := (refCov b m N ν t) 0 0
  have hd : 0 ≤ d := hC.posSemidef.diag_nonneg
  have hf : μ.map f = gaussianReal 0 d.toNNReal := shooting_refLaw_coordinate b N m hC x
  have hf' : Measurable f := measurable_pi_apply x
  have h2 : (∫ v, v ^ 2 ∂gaussianReal 0 d.toNNReal) = d := by
    have hh := variance_fun_id_gaussianReal (μ := 0) (v := d.toNNReal)
    rw [variance_eq_integral (X := fun v : ℝ => v) measurable_id.aemeasurable, integral_id_gaussianReal] at hh
    simpa only [sub_zero, Real.coe_toNNReal _ hd] using hh
  refine ⟨?_, ?_⟩
  · have hi : Integrable (fun v : ℝ => v ^ 2) (μ.map f) := by
      rw [hf]
      exact (memLp_id_gaussianReal 2).integrable_sq
    exact (integrable_map_measure (by fun_prop : Measurable (fun v : ℝ => v ^ 2)).aestronglyMeasurable
      hf'.aemeasurable).1 hi
  · change (∫ φ, f φ ^ 2 ∂μ) = d
    rw [← integral_map hf'.aemeasurable (by fun_prop : Measurable (fun v : ℝ => v ^ 2)).aestronglyMeasurable,
      hf, h2]

private theorem compare_ref (hH : IsRegularEnergy H) {μ : Measure (TorusField N)}
    [IsProbabilityMeasure μ] {r E D : ℝ} (hr : 0 < r) (hE : 0 ≤ E)
    (h4 : ∀ z xs, |derivEntry 4 H z xs| ≤ E * env r 1 xs)
    (hD : ∀ x, Integrable (fun φ => φ x ^ 2) μ ∧ ∫ φ, φ x ^ 2 ∂μ ≤ D) :
    twoMassesCurvature H 1 0 ≤
      (∫ z, twoMassesCurvature H 1 z ∂μ) + (N : ℝ) ^ 4 * (E * convexExpMass r ^ 4 * D) := by
  let F := twoMassesCurvature H 1
  let K := E * convexExpMass r ^ 4
  have hpoint (z : TorusField N) : F 0 ≤ F z + K * ∑ x, z x ^ 2 := by
    have h := twoMasses_curvature_quadratic hr hE hH.1 0 z (twoMasses_third_at_zero hH.1 hH.2.1 z) h4
    rw [zero_add] at h
    linarith only [neg_le_of_abs_le h]
  have hI : Integrable (fun z : TorusField N => ∑ x, z x ^ 2) μ :=
    integrable_finsetSum _ fun x _ => (hD x).1
  have h := integral_mono (integrable_const (F 0))
    ((curvature_integrable hH).add (hI.const_mul K)) hpoint
  simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at h
  rw [integral_add (curvature_integrable hH) (hI.const_mul K), integral_const_mul,
    integral_finsetSum _ (fun x _ => (hD x).1)] at h
  refine h.trans (add_le_add_right ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => (hD x).2)
    (show 0 ≤ K by positivity)).trans_eq ?_) _)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_cast, K]
  ring

private theorem compare_level (hH : IsRegularEnergy H) {μ : Measure (TorusField N)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {r E₃ E₄ B : ℝ} (hr : 0 < r)
    (hE₃ : 0 ≤ E₃) (hE₄ : 0 ≤ E₄)
    (h3 : ∀ z xs, |derivEntry 3 H z xs| ≤ E₃ * env r 1 xs)
    (h4 : ∀ z xs, |derivEntry 4 H z xs| ≤ E₄ * env r 1 xs)
    (hB : ∀ x, Integrable (fun φ => (φ x - twoMassesFieldMean φ) ^ 2) μ ∧
      ∫ φ, (φ x - twoMassesFieldMean φ) ^ 2 ∂μ ≤ B) :
    (∫ z, twoMassesCurvature H 1 z ∂μ) ≤ twoMassesCurvature H 1 0 +
      (N : ℝ) ^ 4 * (E₄ * convexExpMass r ^ 4 * B +
        E₃ * convexExpMass r ^ 3 * ∫ z, |twoMassesFieldMean z| ∂μ) := by
  let F := twoMassesCurvature H 1
  let V := (N : ℝ) ^ 4
  let K := E₄ * convexExpMass r ^ 4
  let J := E₃ * convexExpMass r ^ 3 * V
  have hp (z : TorusField N) : F z ≤ F 0 + K * ∑ x, (z x - twoMassesFieldMean z) ^ 2 +
      J * |twoMassesFieldMean z| := by
    let a := twoMassesFieldMean z
    let v : TorusField N := fun x => z x - a
    have hsum : ∑ x, v x = 0 := mean_centered_sum z
    have hcan := twoMasses_third_zeroSum hH.1 hH.2.2.1 a v hsum
    have h₄ := twoMasses_curvature_quadratic hr hE₄ hH.1 (fun _ => a) v hcan h4
    have h₃ := twoMasses_curvature_constant hr hE₃ hH.1 a h3
    have he : (fun _ => a) + v = z := by
      funext x
      change a + (z x - a) = z x
      ring
    rw [he] at h₄
    change F z ≤ F 0 + K * ∑ x, v x ^ 2 + J * |a|
    exact le_of_sub_nonpos (by linarith only [le_of_abs_le h₄, le_of_abs_le h₃])
  have hi : Integrable (fun z : TorusField N => ∑ x, (z x - twoMassesFieldMean z) ^ 2) μ :=
    integrable_finsetSum _ fun x _ => (hB x).1
  have hm := (mean_abs_integrable hμ).const_mul J
  have h₀ : Integrable (fun z : TorusField N =>
      F 0 + K * ∑ x, (z x - twoMassesFieldMean z) ^ 2) μ :=
    (integrable_const (F 0)).add (hi.const_mul K)
  have hh := integral_mono (curvature_integrable hH) (h₀.add hm) hp
  simp only [Pi.add_apply] at hh
  rw [integral_add h₀ hm, integral_add (integrable_const (F 0)) (hi.const_mul K),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun x _ => (hB x).1)] at hh
  have hsum : (∑ x, ∫ z, (z x - twoMassesFieldMean z) ^ 2 ∂μ) ≤ ∑ _ : TorusSite N, B :=
    Finset.sum_le_sum fun x _ => (hB x).2
  have hle := add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hsum (show 0 ≤ K by positivity)) (F 0))
    (J * ∫ z, |twoMassesFieldMean z| ∂μ)
  refine (hh.trans hle).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cast, K, J, V]
  ring

/-- The nonnegative expected squared score bounds the negative reference
curvature in terms of the mean absolute coarse field. -/
public theorem twoMasses_curvature_balance (hH : IsRegularEnergy H) (hD : HasGibbsDensity H)
    (hμ : MemLp id 2 (gibbsLaw H)) {ρ : Measure (TorusField N)} [IsProbabilityMeasure ρ]
    {r E₃ E₄ B D : ℝ} (hr : 0 < r) (hE₃ : 0 ≤ E₃) (hE₄ : 0 ≤ E₄)
    (h3 : ∀ z xs, |derivEntry 3 H z xs| ≤ E₃ * env r 1 xs)
    (h4 : ∀ z xs, |derivEntry 4 H z xs| ≤ E₄ * env r 1 xs)
    (hB : ∀ x, Integrable (fun φ => (φ x - twoMassesFieldMean φ) ^ 2) (gibbsLaw H) ∧
      ∫ φ, (φ x - twoMassesFieldMean φ) ^ 2 ∂gibbsLaw H ≤ B)
    (hR : ∀ x, Integrable (fun φ => φ x ^ 2) ρ ∧ ∫ φ, φ x ^ 2 ∂ρ ≤ D) :
    0 ≤ (∫ z, twoMassesCurvature H 1 z ∂ρ) +
      (N : ℝ) ^ 4 * (E₄ * convexExpMass r ^ 4 * (B + D) +
        E₃ * convexExpMass r ^ 3 * ∫ z, |twoMassesFieldMean z| ∂gibbsLaw H) := by
  let : IsProbabilityMeasure (gibbsLaw H) := hD.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hH.2.2.2 2 le_rfl
  have hs := twoMasses_score_identity (hH.1.of_le (by norm_num)) hD hμ hC 1
  have h₀ : 0 ≤ ∫ z, twoMassesCurvature H 1 z ∂gibbsLaw H := by
    rw [hs]
    exact integral_nonneg fun _ => sq_nonneg _
  have href := compare_ref hH hr hE₄ h4 hR
  have hlev := compare_level hH hμ hr hE₃ hE₄ h3 h4 hB
  have hsum := h₀.trans (hlev.trans (add_le_add_left href _))
  convert hsum using 1
  ring

end Phi44.Proofs
