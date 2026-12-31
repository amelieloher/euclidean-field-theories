module

import KPZ.Proofs.Sec11.LimitHeights.Spatial
public import KPZ.Proofs.Sec11.Derivative.StartMass
import KPZ.Proofs.Sec11.Derivative.RemovedMass
import KPZ.Proofs.Sec11.Derivative.StationaryStart
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! # The mass after removing two initial noise units

Both the one-unit and two-unit smoothed starts use the same shifted free
kernel, with the original duration. Endpoints of the active set are null.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

open Foundations

/-- The clamped initial mass is the same when the removed interval is taken
open or closed at the cut. -/
public theorem initialMass_cut_eq {η : Mollifier} {Cw : ℝ} (S : StationaryScale η Cw)
    {s t b : ℝ} (hb : b ≤ s) (y : Plane) (G : Path → ℝ≥0∞) (ω : S.Ω) :
    initialMass η S.d S.v S.ξ (Icc s t \ Icc s (s + 2)) b (t + 1) y
        (fun ω' => center S.side (S.H s ω')) G ω =
      initialMass η S.d S.v S.ξ (Icc (s + 2) t) b (t + 1) y
        (fun ω' => center S.side (S.H s ω')) G ω := by
  have he : Icc s t \ Icc s (s + 2) = Ioc (s + 2) t := by
    ext z
    simp only [Set.mem_sdiff, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨hs, ht⟩, h⟩
      exact ⟨lt_of_not_ge (fun hz => h ⟨hs, hz⟩), ht⟩
    · rintro ⟨hs, ht⟩
      exact ⟨⟨by linarith, ht⟩, fun h => (not_le_of_gt hs) h.2⟩
  have hsub : Icc (s + 2) t ⊆ Icc b (t + 1) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsub' := (Ioc_subset_Icc_self : Ioc (s + 2) t ⊆ Icc (s + 2) t).trans hsub
  simp only [initialMass, he, inter_eq_left.mpr hsub, inter_eq_left.mpr hsub']
  refine lintegral_congr fun x => ?_
  congr 2
  refine lintegral_congr fun X => ?_
  rw [Additivity.weight_eq_of_ae η S.window.d_pos S.window.v_pos.le (LimitHeights.side_pos S)
    measurableSet_Ioc measurableSet_Icc measure_Ioc_lt_top measure_Icc_lt_top Ioc_ae_eq_Icc]

private theorem ae_shifted_transition {η : Mollifier} {Cw : ℝ} (S : StationaryScale η Cw)
    {s t : ℝ} (hst : s + 2 ≤ t) :
    ∀ᵐ ω ∂S.P, ∀ x y, transitionKernel η S.d S.v S.ξ (Icc (s + 2) t) (s + 1) (t + 1) x y ω =
      ENNReal.ofReal (Real.exp (freeHeight η S.d S.v S.ξ (s + 1) (t + 1) x y ω)) := by
  have h := (twoEndedConvex η S.d S.v S.side S.window.d_pos S.window.v_pos.le
    (LimitHeights.cutoff_le_side S) S.Ω S.P S.ξ S.white.toIsWhiteNoise (s + 1) (t + 1) (by
      linarith)).1
  filter_upwards [h] with ω hω x y
  have hm : transitionKernel η S.d S.v S.ξ (Icc (s + 2) t) (s + 1) (t + 1) x y ω =
      ENNReal.ofReal (heatKernel (t + 1 - (s + 1)) (y - x)) *
        twoEndedMass η S.d S.v S.ξ (s + 1) (t + 1) x y ω := by
    simp only [transitionKernel, twoEndedMass, mass, ProbabilityTheory.Kernel.const_apply,
      lintegral_dirac]
    ring_nf
  rw [hm, hω x y, freeHeight, Real.exp_add, Real.exp_log (HeightHeat.kernel_pos (by linarith) _),
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- Reading at the end of the free segment yields the shifted two-ended
kernel, with smoothing time equal to the elapsed free time. -/
public theorem ae_removed_initialMass_readout {η : Mollifier} {Cw : ℝ} (S : StationaryScale η Cw)
    {s t b : ℝ} (hb : b ≤ s) (hst : s + 2 ≤ t) (y : Plane)
    (g : Plane → ℝ≥0∞) (hg : Measurable g) :
    ∀ᵐ ω ∂S.P,
      initialMass η S.d S.v S.ξ (Icc (s + 2) t) b (t + 1) y
          (fun ω' => center S.side (S.H s ω')) (fun X => g (X (s + 1))) ω =
        ∫⁻ z, g z * ENNReal.ofReal (Real.exp
          (freeHeight η S.d S.v S.ξ (s + 1) (t + 1) z y ω +
            smoothedHeight (s + 1 - b) (center S.side (S.H s ω)) z)) := by
  filter_upwards [ae_shifted_transition S hst, centered_start_support S s] with ω hk hper
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic (LimitHeights.side_pos S) S.side_lt
    (h := center S.side (S.H s ω)) hper.1
  rw [initialMass_removed_smoothed (η := η) S.window.d_pos S.window.v_pos.le (LimitHeights.side_pos
    S)
    S.white.measurable_uncurry measurableSet_Icc (by linarith : b < s + 1)
    (by linarith : s + 1 < t + 1) (Icc_subset_Icc (by linarith) (by linarith))
    y (fun ω' => center S.side (S.H s ω')) ω
    (fun z => (le_abs_self _).trans (hC z)) g hg]
  refine lintegral_congr fun z => ?_
  rw [hk z y, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

end KPZ.DerivativeProof
