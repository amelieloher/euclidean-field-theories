module

public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Sec09a.LocalTest.MixedMoments
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The three-particle semigroup pairing for the test

The uniform bound in Step 2 of the proof of Lemma 9.10. The left and right data consist
of a free eighth-time heat kernel and two unit disk indicators. Their squared norms
are uniformly bounded under translation.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

/-- The nonnegative data in the pairing with the three-particle kernel. -/
@[expose] public noncomputable def heatDiskData (a b : Plane) (x : Fin 3 → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel (1 / 8) (x 0 - a)) *
    (Metric.closedBall b 1).indicator 1 (x 1) * (Metric.closedBall b 1).indicator 1 (x 2)

public theorem measurable_heatDiskData (a b : Plane) : Measurable (heatDiskData a b) := by
  have hp : Measurable (fun x : Fin 3 → Plane => ENNReal.ofReal (heatKernel (1 / 8) (x 0 - a))) := by
    unfold heatKernel
    fun_prop
  have hD : Measurable ((Metric.closedBall b 1).indicator (1 : Plane → ℝ≥0∞)) :=
    measurable_one.indicator Metric.isClosed_closedBall.measurableSet
  exact (hp.mul (hD.comp (measurable_pi_apply 1))).mul (hD.comp (measurable_pi_apply 2))

private noncomputable def heatDiskSqBound : ℝ := (2 * Real.pi * (1 / 8))⁻¹ * Real.pi ^ 2

private theorem heatDiskSqBound_pos : 0 < heatDiskSqBound := by unfold heatDiskSqBound; positivity

private theorem heatDiskData_sq_bound (a b : Plane) :
    (∫⁻ x, heatDiskData a b x ^ 2) ≤ ENNReal.ofReal heatDiskSqBound := by
  let p := fun x : Plane => ENNReal.ofReal (heatKernel (1 / 8) (x - a))
  let D := (Metric.closedBall b 1).indicator (1 : Plane → ℝ≥0∞)
  let K : ℝ := (2 * Real.pi * (1 / 8))⁻¹
  have hp : Measurable p := by dsimp [p]; unfold heatKernel; fun_prop
  have hD : Measurable D := measurable_one.indicator Metric.isClosed_closedBall.measurableSet
  have hF (x : Fin 3 → Plane) :
      heatDiskData a b x ^ 2 = ∏ i : Fin 3, (![p, D, D] i (x i)) ^ 2 := by
    rw [Fin.prod_univ_three]
    change (p (x 0) * D (x 1) * D (x 2)) ^ 2 = p (x 0) ^ 2 * D (x 1) ^ 2 * D (x 2) ^ 2
    rw [mul_pow, mul_pow]
  have hgm (i : Fin 3) : Measurable (fun x => (![p, D, D] i x) ^ 2) := by
    fin_cases i
    · exact hp.pow_const 2
    · exact hD.pow_const 2
    · exact hD.pow_const 2
  have hFp := lintegral_fin_prod (fun _ : Fin 3 => (volume : Measure Plane))
    (fun i x => (![p, D, D] i x) ^ 2) hgm
  rw [volume_pi, lintegral_congr hF, hFp, Fin.prod_univ_three]
  change ((∫⁻ x, p x ^ 2) * ∫⁻ x, D x ^ 2) * (∫⁻ x, D x ^ 2) ≤ _
  have hDD : (∫⁻ x, D x ^ 2) = ENNReal.ofReal Real.pi := by
    have he (x : Plane) : D x ^ 2 = D x := by
      by_cases hx : x ∈ Metric.closedBall b (1 : ℝ)
      · simp only [D, indicator_of_mem hx, Pi.one_apply, one_pow]
      · simp only [D, indicator_of_notMem hx, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    simp only [he, D]
    rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    simp only [Pi.one_apply]
    rw [lintegral_one, Measure.restrict_apply_univ,
      EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one, one_pow, one_mul]
  have hp_le (x : Plane) : p x ≤ ENNReal.ofReal K := by
    apply ENNReal.ofReal_le_ofReal
    unfold heatKernel
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  have hp_one : ∫⁻ x, p x = 1 := by
    simp only [p, sub_eq_add_neg]
    exact (lintegral_add_right_eq_self (μ := volume)
      (fun z : Plane => ENNReal.ofReal (heatKernel (1 / 8) z)) (-a)).trans
        (resolvent_lintegral_heatKernel (by norm_num))
  have hpp : (∫⁻ x, p x ^ 2) ≤ ENNReal.ofReal K := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal K * p x := lintegral_mono fun x => by
        rw [pow_two]
        exact mul_le_mul_left (hp_le x) _
      _ = _ := by rw [lintegral_const_mul _ hp, hp_one, mul_one]
  rw [hDD]
  refine (mul_le_mul_left (mul_le_mul_left hpp _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ K),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ K * Real.pi)]
  congr 1
  unfold heatDiskSqBound K
  ring

private theorem lintegral_mul_bound {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f g : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x * g x ∂μ) ≤ (∫⁻ x, f x ^ 2 ∂μ) + (∫⁻ x, g x ^ 2 ∂μ) := by
  have hp (x : E) : f x * g x ≤ f x ^ 2 + g x ^ 2 := by
    rw [pow_two, pow_two]
    rcases le_total (f x) (g x) with h | h
    · exact (mul_le_mul_left h _).trans le_add_self
    · exact (mul_le_mul_right h _).trans le_self_add
  refine (lintegral_mono hp).trans_eq ?_
  exact lintegral_add_left (hf.pow_const 2) _

/-- The pairing in Step 2 of the proof of Lemma 9.10 is bounded uniformly in the four centres, with
the corresponding choice of drift in the free heat kernels. -/
public theorem testMoment_pairing_bound (hSemigroup : Moments.partSemigroup.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (d v : ℝ), Window Cw d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ (α : Fin 3 → Plane) (a b a' b' : Plane),
        (∫⁻ x, heatDiskData a b x * ∫⁻ y,
          feynmanKacKernel (pairSumPotential η d v l) α (1 / 4) x y * heatDiskData a' b' y) ≤
          ENNReal.ofReal B := by
  obtain ⟨C, hC, hS⟩ := hSemigroup η Cw hCw
  refine ⟨heatDiskSqBound + C ^ 2 * heatDiskSqBound, by positivity [heatDiskSqBound_pos], ?_⟩
  intro d v hw l hl hdl α a b a' b'
  let F := heatDiskData a b
  let G := heatDiskData a' b'
  let K := feynmanKacKernel (pairSumPotential η d v l) α (1 / 4)
  let H := fun x => ∫⁻ y, K x y * G y
  have hg : (∫⁻ x, H x ^ 2) ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ y, G y ^ 2 :=
    hS d v hw l hl hdl (1 / 4) (by norm_num) (by norm_num) 3 (.inr rfl) α
      G (measurable_heatDiskData a' b')
  change (∫⁻ x, F x * H x) ≤ _
  refine (lintegral_mul_bound (g := H) (measurable_heatDiskData a b)).trans ?_
  calc
    _ ≤ ENNReal.ofReal heatDiskSqBound + ENNReal.ofReal (C ^ 2) * ENNReal.ofReal heatDiskSqBound :=
      add_le_add (heatDiskData_sq_bound a b) (hg.trans (mul_le_mul_right (heatDiskData_sq_bound a' b') _))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (sq_nonneg C), ← ENNReal.ofReal_add heatDiskSqBound_pos.le
        (mul_nonneg (sq_nonneg C) heatDiskSqBound_pos.le)]

end KPZ.LocalTest
