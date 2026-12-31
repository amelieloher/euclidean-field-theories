module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Window
import KPZ.Proofs.Closed.CutsJoinsPartBounds
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Sec09a.AfterNewMax.Cut
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Lemma 9.16: the join through one point, with an exponential error

From the proof of Lemma 9.16: "The join (8.14) through `x̂` loses more than `h` with
probability at most `Ce^{-h}`", with Lemma 8.7 (`Foundations.CutsJoins.partIdentity` and `partBounds`), `k = 1`, cuts `0, s₁, t`, at an arbitrary point `X ω`
(the join holds almost surely for all points at once).

`join_event`: `P[𝔉°_{0,t}(0,0) < 𝔉°_{0,s₁}(0,X) + 𝔉°_{s₁,t}(X,0) - 1/6 - ε] ≤ C e^{-ε}`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.AfterNewMax

theorem join_event (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (W : Type) [MeasurableSpace W] (M : Measure W) [IsProbabilityMeasure M]
      (ζ : NoiseSpace ⊤ → W → ℝ), IsRegularWhiteNoise ⊤ ζ M →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ s₁ t : ℝ, 2 ≤ s₁ → s₁ + 2 ≤ t →
    ∀ (X : W → Plane) (ε : ℝ), 0 ≤ ε →
      M {w | freeHeight η d v ζ 0 t 0 0 w < freeHeight η d v ζ 0 s₁ 0 (X w) w +
          freeHeight η d v ζ s₁ t (X w) 0 w - 1 / 6 - ε} ≤ ENNReal.ofReal (C * Real.exp (-ε)) := by
  obtain ⟨C, hC, Hb⟩ := cutsJoins_partBounds η Cw hCw
  refine ⟨C, hC, ?_⟩
  intro W _ M _ ζ hζ d v hw s₁ t hs₁ hst X ε hε
  have hd := hw.d_pos
  have hv := hw.v_pos
  set r := cutTimes3 s₁ t with hrdef
  have hr := cutTimes3_spacing hs₁ hst
  have hbd := (Hb d v hw.toWindow ⊤ (by simp) le_top W M ζ hζ 1 le_rfl r hr 0 0).2 ε hε
  have hid := (cutsJoins_partIdentity η d v ⊤ hd hv le_top W M ζ hζ 1 le_rfl r hr 0 0).2.2.2
  refine le_trans (measure_mono_ae ?_) (le_trans hbd (le_of_eq ?_))
  · filter_upwards [hid] with w hw1 hmem
    have hmem' : freeHeight η d v ζ 0 t 0 0 w < freeHeight η d v ζ 0 s₁ 0 (X w) w +
          freeHeight η d v ζ s₁ t (X w) 0 w - 1 / 6 - ε := hmem
    have hj := hw1 (fun _ => X w)
    show ε < |_|
    by_contra hnot
    push Not at hnot
    have habs := (abs_le.1 hnot).1
    have hs0 : (0 : ℝ) < s₁ - 0 := by linarith
    have hts : (0 : ℝ) < t - s₁ := by linarith
    have ht0 : (0 : ℝ) < t - 0 := by linarith
    have hHs := KPZ.Foundations.HeightHeat.kernel_pos hs0 (X w - 0)
    have hHt := KPZ.Foundations.HeightHeat.kernel_pos hts (0 - X w)
    have hH0 := KPZ.Foundations.HeightHeat.kernel_pos ht0 ((0 : Plane) - 0)
    have hb : bridgeCutDensity r 0 0 (fun _ : Fin 1 => X w) =
        heatKernel (s₁ - 0) (X w - 0) * heatKernel (t - s₁) (0 - X w) /
          heatKernel (t - 0) ((0 : Plane) - 0) := by
      have hsnoc : ∀ z : Fin 1 → Plane, (Fin.snoc z (0 : Plane) : Fin 2 → Plane) 1 = 0 :=
        fun z => by simp [Fin.snoc]
      unfold bridgeCutDensity
      simp [Fin.prod_univ_two, cutPositions, hrdef, cutTimes3_one, cutTimes3_two, cutTimes3_zero,
        hsnoc]
    have hlog : Real.log (bridgeCutDensity r 0 0 (fun _ : Fin 1 => X w)) =
        Real.log (heatKernel (s₁ - 0) (X w - 0)) + Real.log (heatKernel (t - s₁) (0 - X w)) -
          Real.log (heatKernel (t - 0) ((0 : Plane) - 0)) := by
      rw [hb, Real.log_div (by positivity) hH0.ne', Real.log_mul hHs.ne' hHt.ne']
    rw [hlog] at hj
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hj
    simp [cutPositions, Fin.snoc, hrdef, cutTimes3_zero, cutTimes3_one, cutTimes3_two] at hj
    have e5 : (Fin.cons (0 : Plane) (Fin.snoc (fun _ : Fin 1 => X w) (0 : Plane) : Fin 2 → Plane) :
        Fin 3 → Plane) 2 = 0 := rfl
    rw [e5] at hj
    simp only [hrdef, cutTimes3_zero, cutTimes3_last] at habs
    unfold freeHeight at hmem'
    simp only [sub_zero, zero_sub] at hmem'
    linarith
  · simp

end KPZ.AfterNewMax
