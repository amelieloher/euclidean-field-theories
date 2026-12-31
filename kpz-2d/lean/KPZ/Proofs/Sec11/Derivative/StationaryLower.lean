module

import KPZ.Proofs.Sec11.LimitHeights.Spatial
public import KPZ.Proofs.Sec11.Derivative.GaussianRemoval
import KPZ.Proofs.Sec11.Derivative.StationaryStart
import KPZ.Proofs.Foundations.Measurability.Mass
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The inverse-ratio bound for stationary removal with a Gaussian probe -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- The nonnormalized mass is measurable in the environment. -/
public theorem measurable_initialMass {η : Mollifier} {Cw : ℝ} (S : StationaryScale η Cw)
    (s u : ℝ) (y : Plane) {I : Set ℝ} (hI : MeasurableSet I)
    {H : S.Ω → Height} (hH : Measurable H) {G : Path → ℝ≥0∞} (hG : Measurable G) :
    Measurable (initialMass η S.d S.v S.ξ I s u y H G) := by
  let V (p : S.Ω × Plane) := ((p.2, y), p.1)
  have hV : Measurable V := (measurable_snd.prodMk measurable_const).prodMk measurable_fst
  have hl : 0 < S.side := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le S.side_ge
  have hk : Measurable (fun p : S.Ω × Plane => ENNReal.ofReal (heatKernel (u - s) (y - p.2))) := by
    unfold heatKernel
    fun_prop
  have hm := (Foundations.Measurability.measurable_inner η
    S.window.d_pos S.window.v_pos.le hl S.white.measurable_uncurry hI s u hG).comp hV
  have hh : Measurable (fun p : S.Ω × Plane => H p.1 p.2) :=
    continuous_eval.measurable.comp ((hH.comp measurable_fst).prodMk measurable_snd)
  exact ((hk.mul hm).mul hh.exp.ennreal_ofReal).lintegral_prod_right'

/-- The removed mass of a midpoint Gaussian or of the constant factor is at
most a factor k larger, except on a set of probability at most C / k. -/
public theorem initialMass_removal_lower_tail (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : StationaryScale η Cw) (s t : ℝ), s + 2 ≤ t →
      ∀ (y : Plane) (g : Plane → ℝ≥0∞), Measurable g →
      (g = 1 ∨ ∃ q : Plane, g = fun x => ENNReal.ofReal (Real.exp (-(‖x - q‖ ^ 2) / 2))) →
      ∀ k : ℝ≥0∞, k ≠ 0 → k ≠ ⊤ →
      let H := fun ω => center S.side (S.H s ω)
      let M := initialMass η S.d S.v S.ξ (Icc s t) s (t + 1) y H (fun X => g (X (s + 1)))
      let N := initialMass η S.d S.v S.ξ (Icc s t \ Icc s (s + 2)) s (t + 1) y H
        (fun X => g (X (s + 1)))
      S.P {ω | k * M ω < N ω} ≤ ENNReal.ofReal C / k := by
  obtain ⟨C, hC, hrem⟩ := initialMass_removal_moments η Cw hCw 1 one_pos
  refine ⟨C, hC, ?_⟩
  intro S s t hst y g hg hg' k hk hkt
  let H := fun ω => center S.side (S.H s ω)
  let G (X : Path) := g (X (s + 1))
  let M := initialMass η S.d S.v S.ξ (Icc s t) s (t + 1) y H G
  let N := initialMass η S.d S.v S.ξ (Icc s t \ Icc s (s + 2)) s (t + 1) y H G
  obtain ⟨hf, hi⟩ := hrem S s t hst y g hg hg'
  change (∀ᵐ ω ∂S.P, M ω ≠ 0 ∧ M ω ≠ ⊤ ∧ N ω ≠ 0 ∧ N ω ≠ ⊤) at hf
  let V (ω : S.Ω) := (M ω / N ω)⁻¹
  have hG : Measurable G := hg.comp (ContinuousMap.measurable_eval _)
  have hM : Measurable M := measurable_initialMass S s (t + 1) y measurableSet_Icc
    (LimitHeights.centered_measurable S s) hG
  have hN : Measurable N := measurable_initialMass S s (t + 1) y
    (measurableSet_Icc.diff measurableSet_Icc) (LimitHeights.centered_measurable S s) hG
  have hV : Measurable V := (hM.div hN).inv
  have hI : (∫⁻ ω, V ω ∂S.P) ≤ ENNReal.ofReal C := by
    refine (lintegral_mono fun ω => ?_).trans hi
    change V ω ≤ (M ω / N ω) ^ (2 : ℝ) + (M ω / N ω) ^ (-1 : ℝ)
    rw [ENNReal.rpow_neg_one]
    exact le_add_left le_rfl
  change S.P {ω | k * M ω < N ω} ≤ _
  refine (measure_mono_ae (t := {ω | k ≤ V ω}) ?_).trans
    ((meas_ge_le_lintegral_div (μ := S.P) hV.aemeasurable hk hkt).trans
      (by gcongr))
  filter_upwards [hf] with ω ⟨hm, hmt, hn, hnt⟩ ho
  change k ≤ (M ω / N ω)⁻¹
  calc
    k ≤ N ω / M ω := (ENNReal.le_div_iff_mul_le (.inl hm) (.inl hmt)).2 ho.le
    _ = (M ω / N ω)⁻¹ := (ENNReal.inv_div (.inl hnt) (.inl hn)).symm

end KPZ.DerivativeProof
