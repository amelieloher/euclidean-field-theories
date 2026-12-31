module

public import YMFlow.M1.Defs.Event
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import YMFlow.M1.Statements.Facts
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart09

public section

open MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.SU

variable {N : ℕ}

theorem isFiniteMeasure_haarSU : IsFiniteMeasure (haarSU N) := by
  unfold haarSU
  infer_instance

theorem expSU_injOn (H : HaarChart N) {X Y : Lie N} (hX : X ∈ ball (0 : Lie N) H.r)
    (hY : Y ∈ ball (0 : Lie N) H.r) (h : expSU X = expSU Y) : X = Y := by
  rw [← H.inv_left X hX, ← H.inv_left Y hY, h]

theorem haar_expSU_closedBall (H : HaarChart N) (hd : Module.finrank ℝ (Lie N) = N ^ 2 - 1)
    {cJ : ℝ} (hJ : ∀ X : Lie N, ‖X‖ ≤ H.r / 2 → cJ ≤ H.J X) (A : Lie N) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : ‖A‖ + ρ ≤ H.r / 2) :
    ENNReal.ofReal (cJ * (ρ ^ (N ^ 2 - 1) * (volume (ball (0 : Lie N) 1)).toReal)) ≤
      haarSU N (expSU '' closedBall A ρ) := by
  haveI := isFiniteMeasure_haarSU (N := N)
  have hr := H.r_pos
  set K : Set (Lie N) := closedBall A ρ with hK
  have hKn : ∀ X ∈ K, ‖X‖ ≤ H.r / 2 := by
    intro X hX
    rw [hK, mem_closedBall, dist_eq_norm] at hX
    calc ‖X‖ = ‖(X - A) + A‖ := by simp
      _ ≤ ‖X - A‖ + ‖A‖ := norm_add_le _ _
      _ ≤ H.r / 2 := by linarith
  have hKsub : K ⊆ ball (0 : Lie N) H.r := fun X hX => by
    rw [mem_ball, dist_zero_right]; linarith [hKn X hX]
  have hKc : IsCompact K := isCompact_closedBall A ρ
  have hSc : IsCompact (expSU '' K) := hKc.image Lib.SUChart.continuous_expSU
  have hSm : MeasurableSet (expSU '' K) := hSc.isClosed.measurableSet
  let f : SU N → ℝ := (expSU '' K).indicator 1
  have hfi : Integrable f (haarSU N) := (integrable_const (1 : ℝ)).indicator hSm
  have hf0 : ∀ V, V ∉ expSU '' ball (0 : Lie N) H.r → f V = 0 := by
    intro V hV
    refine Set.indicator_of_notMem (fun hmem => hV ?_) _
    exact image_mono hKsub hmem
  have hcv := H.changeVariables f hfi hf0
  have hL : ∫ V, f V ∂(haarSU N) = (haarSU N).real (expSU '' K) := integral_indicator_one hSm
  have hR : ∀ X ∈ ball (0 : Lie N) H.r, f (expSU X) * H.J X = K.indicator H.J X := by
    intro X hX
    by_cases hXK : X ∈ K
    · have : expSU X ∈ expSU '' K := ⟨X, hXK, rfl⟩
      simp [f, this, hXK]
    · have : expSU X ∉ expSU '' K := by
        rintro ⟨Y, hY, hYX⟩
        exact hXK (expSU_injOn H (hKsub hY) hX hYX ▸ hY)
      simp [f, this, hXK]
  rw [hL, setIntegral_congr_fun measurableSet_ball hR, setIntegral_indicator measurableSet_closedBall,
    Set.inter_eq_right.mpr hKsub] at hcv
  have hint : IntegrableOn H.J K volume :=
    (H.J_smooth.continuousOn.mono hKsub).integrableOn_compact hKc
  have hge := setIntegral_ge_of_const_le (μ := volume) (c := cJ) measurableSet_closedBall
    measure_closedBall_lt_top.ne (fun X hX => hJ X (hKn X hX)) hint
  have hvol : volume.real K = ρ ^ (N ^ 2 - 1) * (volume (ball (0 : Lie N) 1)).toReal := by
    rw [measureReal_def, hK, Measure.addHaar_closedBall volume A hρ, hd, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hρ _)]
  rw [hvol] at hge
  rw [smul_eq_mul, mul_comm] at hge
  exact ENNReal.ofReal_le_of_le_toReal (by simpa [measureReal_def] using hge.trans_eq hcv.symm)

theorem haar_small (hN : 0 < N) (H : HaarChart N) (hd : Module.finrank ℝ (Lie N) = N ^ 2 - 1) :
    ∃ c : ℝ, 0 < c ∧
      (∀ (A : Lie N) (r : ℝ), ‖A‖ ≤ c → 0 < r → r ≤ c →
        ENNReal.ofReal (c * r ^ (N ^ 2 - 1)) ≤ haarSU N (expSU '' ball A r)) ∧
      ∀ r : ℝ, 0 < r → r ≤ 2 → ENNReal.ofReal (c * r ^ (N ^ 2 - 1)) ≤ haarSU N {V | absSU V ≤ r} := by
  obtain ⟨cJ, C, hcJ, hb⟩ := H.bounds
  have hJ : ∀ X : Lie N, ‖X‖ ≤ H.r / 2 → cJ ≤ H.J X := fun X hX => (hb X hX).1
  have hr := H.r_pos
  set v : ℝ := (volume (ball (0 : Lie N) 1)).toReal with hvdef
  have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  set d : ℕ := N ^ 2 - 1 with hddef
  set r₁ : ℝ := min H.r 1 with hr₁
  have hr₁0 : 0 < r₁ := lt_min hr one_pos
  have hr₁H : r₁ ≤ H.r := min_le_left _ _
  have hr₁1 : r₁ ≤ 1 := min_le_right _ _
  set c' : ℝ := cJ * v with hc'
  have hc'0 : 0 < c' := mul_pos hcJ hv
  set c : ℝ := min (min (r₁ / 4) (c' / 2 ^ d)) (c' * (r₁ / 4) ^ d) with hcdef
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hc1 : c ≤ r₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ c' / 2 ^ d := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ c' * (r₁ / 4) ^ d := min_le_right _ _
  refine ⟨c, hc0, fun A r hA hr0 hrc => ?_, fun r hr0 hr2 => ?_⟩
  · have hAr : ‖A‖ + r / 2 ≤ H.r / 2 := by linarith
    have h1 := haar_expSU_closedBall H hd hJ A (by positivity : 0 ≤ r / 2) hAr
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h1.trans (measure_mono ?_))
    · rw [div_pow]
      have : c * r ^ d ≤ c' / 2 ^ d * r ^ d := mul_le_mul_of_nonneg_right hc2 (by positivity)
      calc c * r ^ d ≤ c' / 2 ^ d * r ^ d := this
        _ = cJ * (r ^ d / 2 ^ d * v) := by rw [hc']; field_simp
    · exact image_mono (closedBall_subset_ball (half_lt_self hr0))
  · set ρ : ℝ := min r (r₁ / 2) with hρ
    have hρ0 : 0 < ρ := lt_min hr0 (by positivity)
    have hρr : ρ ≤ r := min_le_left _ _
    have hρ1 : ρ ≤ r₁ / 2 := min_le_right _ _
    have hρlow : r₁ * r / 4 ≤ ρ := by
      refine le_min ?_ ?_ <;> nlinarith
    have hA0 : ‖(0 : Lie N)‖ + ρ ≤ H.r / 2 := by rw [norm_zero]; linarith
    have h1 := haar_expSU_closedBall H hd hJ 0 hρ0.le hA0
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h1.trans (measure_mono ?_))
    · have h2 : (r₁ * r / 4) ^ d ≤ ρ ^ d := pow_le_pow_left₀ (by positivity) hρlow d
      have h3 : (r₁ * r / 4) ^ d = (r₁ / 4) ^ d * r ^ d := by rw [← mul_pow]; ring_nf
      calc c * r ^ d ≤ c' * (r₁ / 4) ^ d * r ^ d := mul_le_mul_of_nonneg_right hc3 (by positivity)
        _ = c' * (r₁ * r / 4) ^ d := by rw [h3]; ring
        _ ≤ c' * ρ ^ d := mul_le_mul_of_nonneg_left h2 hc'0.le
        _ = cJ * (ρ ^ d * v) := by rw [hc']; ring
    · rintro _ ⟨X, hX, rfl⟩
      rw [mem_closedBall, dist_zero_right] at hX
      exact (Lib.SUChart.absSU_expSU_le hN X).trans (hX.trans hρr)

end YMFlow.M1.SU
