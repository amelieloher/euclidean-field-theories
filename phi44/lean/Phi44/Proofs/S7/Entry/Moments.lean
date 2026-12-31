module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian domination and differentiation for the centered spin moments of
paper lines 924–926. -/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs.Entry

@[expose] public noncomputable def centeredKernel (A B z : ℝ) : ℝ :=
  Real.exp (-(z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4))

@[expose] public noncomputable def centeredMoment (k : ℕ) (A B : ℝ) : ℝ :=
  ∫ z : ℝ, z ^ k * centeredKernel A B z

private noncomputable def gaussianMajorant (k : ℕ) (z : ℝ) : ℝ :=
  |z| ^ k * Real.exp (-(1 / 6) * z ^ 2)

private theorem gaussianMajorant_integrable (k : ℕ) : Integrable (gaussianMajorant k) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 6)
    (show (-1 : ℝ) < (k : ℝ) from lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k))
  have he : gaussianMajorant k = fun z =>
      ‖z ^ (k : ℝ) * Real.exp (-(1 / 6) * z ^ 2)‖ := by
    funext z
    rw [gaussianMajorant, Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_nonneg (Real.exp_pos _).le]
  rw [he]
  exact hi.norm

private theorem centeredKernel_pos (A B z : ℝ) : 0 < centeredKernel A B z :=
  Real.exp_pos _

private theorem centeredKernel_le {A B z : ℝ}
    (h : z ^ 2 / 6 ≤ z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4) :
    centeredKernel A B z ≤ Real.exp (-(1 / 6) * z ^ 2) := by
  rw [centeredKernel, Real.exp_le_exp]
  linarith only [h]

public theorem centeredMoment_integrable (k : ℕ) {A B : ℝ}
    (h : ∀ z, z ^ 2 / 6 ≤ z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4) :
    Integrable (fun z : ℝ => z ^ k * centeredKernel A B z) := by
  refine (gaussianMajorant_integrable k).mono' (by unfold centeredKernel; fun_prop) ?_
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (centeredKernel_pos _ _ _)]
  exact mul_le_mul_of_nonneg_left (centeredKernel_le (h z)) (by positivity)

public theorem centeredMoment_bound (k : ℕ) :
    ∃ C ≥ 0, ∀ {A B : ℝ} (_ : ∀ z, z ^ 2 / 6 ≤ z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4),
      |centeredMoment k A B| ≤ C := by
  refine ⟨∫ z, gaussianMajorant k z, integral_nonneg (fun z => by unfold gaussianMajorant; positivity), ?_⟩
  intro A B h
  unfold centeredMoment
  refine abs_integral_le_integral_abs.trans
    (integral_mono (centeredMoment_integrable k h).abs (gaussianMajorant_integrable k) fun z => ?_)
  rw [abs_mul, abs_pow, abs_of_pos (centeredKernel_pos _ _ _)]
  exact mul_le_mul_of_nonneg_left (centeredKernel_le (h z)) (by positivity)

public theorem centeredMoment_zero_lower {A B : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1)
    (h : ∀ z, z ^ 2 / 6 ≤ z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4) :
    2 * Real.exp (-3) ≤ centeredMoment 0 A B := by
  let I := Set.Icc (-1 : ℝ) 1
  have hi : Integrable (centeredKernel A B) := by
    simpa only [pow_zero, one_mul] using centeredMoment_integrable 0 h
  have hiC : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; simp [I]⟩
  let := hiC
  have hlower : ∀ᵐ z ∂(volume.restrict I), Real.exp (-3) ≤ centeredKernel A B z := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with z hz
    have hz' : |z| ≤ 1 := abs_le.mpr hz
    have hz2 : z ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hz', abs_nonneg z]
    have hpow (k : ℕ) : |z ^ k| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg z) hz'
    have hm (r : ℝ) (hr : |r| ≤ 1) (k : ℕ) : r * z ^ k ≤ 1 := by
      calc
        _ ≤ |r * z ^ k| := le_abs_self _
        _ = |r| * |z ^ k| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hr (hpow k) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul _
    rw [centeredKernel, Real.exp_le_exp]
    linarith only [hz2, hm A hA 3, hm B hB 4]
  calc
    _ = ∫ _ : ℝ, Real.exp (-3) ∂(volume.restrict I) := by
      rw [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Icc]
      norm_num [I, smul_eq_mul]
    _ ≤ ∫ z, centeredKernel A B z ∂(volume.restrict I) :=
      integral_mono_ae (integrable_const _) hi.restrict hlower
    _ ≤ _ := by
      unfold centeredMoment
      simp only [pow_zero, one_mul]
      exact integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun _ => (centeredKernel_pos ..).le) hi

public theorem hasDerivAt_centeredMoment (k : ℕ) {A B A' B' : ℝ → ℝ} {M : ℝ}
    (hA : ∀ u, HasDerivAt A (A' u) u) (hB : ∀ u, HasDerivAt B (B' u) u)
    (hbound : ∀ u, |A' u| ≤ M ∧ |B' u| ≤ M)
    (h : ∀ u z, z ^ 2 / 6 ≤ z ^ 2 / 2 + A u * z ^ 3 + B u * z ^ 4) (u : ℝ) :
    HasDerivAt (fun v => centeredMoment k (A v) (B v))
      (-A' u * centeredMoment (k + 3) (A u) (B u) -
        B' u * centeredMoment (k + 4) (A u) (B u)) u := by
  let F (v z : ℝ) := z ^ k * centeredKernel (A v) (B v) z
  let F' (v z : ℝ) := (-A' v) * F v z * z ^ 3 - B' v * F v z * z ^ 4
  let majorant (z : ℝ) := M * gaussianMajorant (k + 3) z + M * gaussianMajorant (k + 4) z
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbound u).1
  have hm : Integrable majorant :=
    ((gaussianMajorant_integrable (k + 3)).const_mul M).add
      ((gaussianMajorant_integrable (k + 4)).const_mul M)
  have hpoint (v z : ℝ) :
      F' v z = (-A' v) * (z ^ (k + 3) * centeredKernel (A v) (B v) z) -
        B' v * (z ^ (k + 4) * centeredKernel (A v) (B v) z) := by
    dsimp only [F', F]
    rw [pow_add, pow_add]
    ring
  have hk (v z : ℝ) : 0 ≤ centeredKernel (A v) (B v) z := (centeredKernel_pos _ _ _).le
  have hb (v z : ℝ) : ‖F' v z‖ ≤ majorant z := by
    rw [hpoint, Real.norm_eq_abs]
    refine (abs_sub ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_mul, abs_pow, abs_of_pos (centeredKernel_pos _ _ _)]
      exact mul_le_mul (hbound v).1
        (mul_le_mul_of_nonneg_left (centeredKernel_le (h v z)) (by positivity))
        (mul_nonneg (pow_nonneg (abs_nonneg _) _) (hk _ _)) hM
    · rw [abs_mul, abs_mul, abs_pow, abs_of_pos (centeredKernel_pos _ _ _)]
      exact mul_le_mul (hbound v).2
        (mul_le_mul_of_nonneg_left (centeredKernel_le (h v z)) (by positivity))
        (mul_nonneg (pow_nonneg (abs_nonneg _) _) (hk _ _)) hM
  have hd (v z : ℝ) : HasDerivAt (F · z) (F' v z) v := by
    have hh := ((((hA v).mul_const (z ^ 3)).const_add (z ^ 2 / 2)).add
      ((hB v).mul_const (z ^ 4))).neg.exp.const_mul (z ^ k)
    convert hh using 1
    · ext x
      simp only [F, centeredKernel, Pi.add_apply, Pi.neg_apply]
    · simp only [F', F, centeredKernel, Pi.add_apply, Pi.neg_apply]
      ring
  have hmeas (v : ℝ) : AEStronglyMeasurable (F v) volume := by
    dsimp only [F, centeredKernel]
    fun_prop
  have hmeas' : AEStronglyMeasurable (F' u) volume := by
    dsimp only [F', F, centeredKernel]
    fun_prop
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (by simp : Set.univ ∈ 𝓝 u) (Eventually.of_forall hmeas)
    (centeredMoment_integrable k (h u)) hmeas'
    (Eventually.of_forall fun z v _ => hb v z) hm
    (Eventually.of_forall fun z v _ => hd v z)).2
  have hi3 := centeredMoment_integrable (k + 3) (h u)
  have hi4 := centeredMoment_integrable (k + 4) (h u)
  simp_rw [hpoint] at hD
  rw [integral_sub (hi3.const_mul _) (hi4.const_mul _), integral_const_mul, integral_const_mul] at hD
  exact hD

end Phi44.Proofs.Entry
