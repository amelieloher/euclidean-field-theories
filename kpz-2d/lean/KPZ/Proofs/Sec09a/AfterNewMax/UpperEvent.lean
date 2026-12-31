module

import KPZ.Proofs.Common.TwoEndedHeight
public import KPZ.Defs.Sec09a.Setting
import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Closed.BoxUpper
import KPZ.Proofs.Foundations.Probability.MeasurableArgmax
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Sec09a.AfterNewMax.Square
import KPZ.Proofs.Sec09a.AfterNewMax.Cut
import KPZ.Proofs.Sec09a.AfterNewMax.PathBound
import KPZ.Proofs.Sec09a.AfterNewMax.SecondPiece
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Lemma 9.16: the upper bound on `𝔉°_t(0,0)` in terms of the first piece

Source: the proof of Lemma 9.16: "Let `X` be the maximiser of `𝔉°_{0,t-s}(0,·)` on
the disk …; … with probability at least `0.85`,
`𝔉°_{0,t}(0,0) ≤ 𝔉°_{0,t-s}(0,X) + γ̄ s + C₁h + 2h`". Here the disk is replaced by the closed square
`closedSquare 0 (2D√(sh))`, of area `4D²sh`; the maximiser is a measurable one
(`Foundations.MeasurableArgmax` (i)); the three exceptional events are the path leaving the square
(`outside_square`), the box event (`KPZ.boxUpper`, transferred by `shift_exceed_prob`) and the cut
event (`sampled_cut_bound`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.AfterNewMax

theorem isCompact_closedSquare_zero (a : ℝ) : IsCompact (closedSquare (0 : Plane) a) := by
  have hset : closedSquare (0 : Plane) a =
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph ⁻¹'
        (Set.Icc (fun _ : Fin 2 => -(a / 2)) (fun _ : Fin 2 => a / 2)) := by
    ext x
    simp only [closedSquare, Set.mem_ofPred_eq, PiLp.zero_apply, sub_zero, Set.mem_preimage,
      Set.mem_Icc, Pi.le_def]
    refine Iff.trans (forall_congr' fun j => abs_le) ?_
    exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun h j => ⟨h.1 j, h.2 j⟩⟩
  rw [hset, Homeomorph.isCompact_preimage]
  exact isCompact_Icc

theorem exists_D {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ D : ℝ, 1 ≤ D ∧ 2 * (C * Real.exp (-c * D ^ 2)) ≤ 1 / 8 := by
  refine ⟨max 1 (Real.sqrt (Real.log (16 * C) / c)), le_max_left _ _, ?_⟩
  set D := max 1 (Real.sqrt (Real.log (16 * C) / c))
  have h1 : Real.log (16 * C) / c ≤ D ^ 2 := by
    calc _ ≤ Real.sqrt (Real.log (16 * C) / c) ^ 2 := by
          by_cases h : 0 ≤ Real.log (16 * C) / c
          · rw [Real.sq_sqrt h]
          · push Not at h
            nlinarith [sq_nonneg (Real.sqrt (Real.log (16 * C) / c))]
      _ ≤ D ^ 2 := by
          gcongr
          exact le_max_right _ _
  have h2 : Real.log (16 * C) ≤ c * D ^ 2 := by
    have := (div_le_iff₀ hc).1 h1
    linarith
  have h3 : Real.exp (-c * D ^ 2) ≤ (16 * C)⁻¹ := by
    rw [← Real.exp_log (show (0 : ℝ) < (16 * C)⁻¹ by positivity), Real.log_inv]
    exact Real.exp_le_exp.2 (by linarith)
  calc 2 * (C * Real.exp (-c * D ^ 2)) ≤ 2 * (C * (16 * C)⁻¹) := by gcongr
    _ = 1 / 8 := by field_simp; ring

theorem exists_z {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ z : ℝ, 0 ≤ z ∧ C * Real.exp (-(c * z)) ≤ 1 / 8 := by
  refine ⟨max 0 (Real.log (8 * C) / c), le_max_left _ _, ?_⟩
  set z := max 0 (Real.log (8 * C) / c)
  have h1 : Real.log (8 * C) / c ≤ z := le_max_right _ _
  have h2 : Real.log (8 * C) ≤ c * z := by
    have := (div_le_iff₀ hc).1 h1
    linarith
  have h3 : Real.exp (-(c * z)) ≤ (8 * C)⁻¹ := by
    rw [← Real.exp_log (show (0 : ℝ) < (8 * C)⁻¹ by positivity), Real.log_inv]
    exact Real.exp_le_exp.2 (by linarith)
  calc C * Real.exp (-(c * z)) ≤ C * (8 * C)⁻¹ := by gcongr
    _ = 1 / 8 := by field_simp

theorem log_heatKernel_nonpos {τ : ℝ} (hτ : 1 ≤ 2 * Real.pi * τ) (x : Plane) :
    Real.log (heatKernel τ x) ≤ 0 := by
  have hτ0 : 0 < τ := by
    by_contra h
    push Not at h
    nlinarith [Real.pi_pos]
  refine Real.log_nonpos (KPZ.Foundations.HeightHeat.kernel_pos hτ0 x).le ?_
  unfold heatKernel
  have h1 : Real.exp (-‖x‖ ^ 2 / (2 * τ)) ≤ 1 := Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
  exact (mul_le_of_le_one_right (inv_nonneg.2 (by positivity)) h1).trans
    (inv_le_one_of_one_le₀ hτ)

theorem continuous_freeHeight_right {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {s t : ℝ} (hst : s + 2 ≤ t)
    (x : Plane) (ω : Ω) : Continuous fun y : Plane => freeHeight η d v ξ s t x y ω := by
  have H := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2.2.2 ω
  have hp : Continuous fun y : Plane => ((x, y) : Plane × Plane) :=
    continuous_const.prodMk continuous_id
  have h1 : Continuous fun y : Plane => twoEndedHeight η d v ξ s t x y ω := by
    have h2 := H.comp hp
    exact h2
  have ht : 0 < t - s := by linarith
  refine h1.add (Continuous.log (by unfold heatKernel; fun_prop) fun y => ?_)
  exact (KPZ.Foundations.HeightHeat.kernel_pos ht _).ne'

theorem measurable_freeHeight_left {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {s t : ℝ} (hst : s + 2 ≤ t)
    (x y : Plane) : Measurable fun ω => freeHeight η d v ξ s t x y ω :=
  ((Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2.1 x y).add
    measurable_const

theorem measurable_freeHeight_of {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {s t : ℝ} (hst : s + 2 ≤ t)
    {X Y : Ω → Plane} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω => freeHeight η d v ξ s t (X ω) (Y ω) ω := by
  have h1 := (KPZ.measurable_twoEndedHeight_endpoints η hξ hd hv s t hst).comp
    ((hX.prodMk hY).prodMk measurable_id)
  exact h1.add (Real.measurable_log.comp (by unfold heatKernel; fun_prop))

end KPZ.AfterNewMax
