module

import KPZ.Proofs.Sec11.LimitHeights.Spatial
import KPZ.Proofs.Sec11.Kernels.Scale
public import KPZ.Proofs.Sec11.Derivative.StartMass
public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Sec11.Derivative.TimeShift
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Sec08.StationaryRemoval

/-! # The inserted Gaussian and the two-unit stationary removal

The ratio estimate applies uniformly to the center of the
Gaussian, which is inserted one unit after the start.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

open Foundations

private theorem shift_Icc (s t : ℝ) :
    (fun q : ℝ => q + s) ⁻¹' Icc s t = Icc 0 (t - s) := by
  ext q
  simp only [mem_preimage, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem shift_cut (s t : ℝ) :
    (fun q : ℝ => q + s) ⁻¹' (Icc s t \ Icc s (s + 2)) =
      Icc 0 (t - s) \ Icc 0 2 := by
  rw [preimage_sdiff, shift_Icc, shift_Icc, add_sub_cancel_left]

/-- The positive and negative moments control a stationary removal with an insertion
at its midpoint. The same bound applies to the constant factor. -/
public theorem initialMass_removal_moments (η : Mollifier) (Cw : ℝ)
    (hCw : 1 ≤ Cw) (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : StationaryScale η Cw) (s t : ℝ), s + 2 ≤ t →
      ∀ (y : Plane) (g : Plane → ℝ≥0∞), Measurable g →
      (g = 1 ∨ ∃ q : Plane, g = fun x => ENNReal.ofReal (Real.exp (-(‖x - q‖ ^ 2) / 2))) →
      let H := fun ω => center S.side (S.H s ω)
      let M := initialMass η S.d S.v S.ξ (Icc s t) s (t + 1) y H (fun X => g (X (s + 1)))
      let N := initialMass η S.d S.v S.ξ (Icc s t \ Icc s (s + 2)) s (t + 1) y H
        (fun X => g (X (s + 1)))
      (∀ᵐ ω ∂S.P, M ω ≠ 0 ∧ M ω ≠ ⊤ ∧ N ω ≠ 0 ∧ N ω ≠ ⊤) ∧
        ∫⁻ ω, ((M ω / N ω) ^ (2 : ℝ) + (M ω / N ω) ^ (-p)) ∂S.P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hrem⟩ := removal_partStationary η Cw hCw p hp
  refine ⟨C, hC, ?_⟩
  intro S s t hst y g hg hg'
  let H := fun ω => center S.side (S.H s ω)
  let ξ₀ := Future.shiftNoiseToZero S.ξ s
  let I := Icc s t
  let J := Icc s t \ Icc s (s + 2)
  let G (X : Path) := g (X (s + 1))
  let G₀ (X : Path) := g (X 1)
  let u := t + 1
  let r := t - s
  have hsu : s < u := by dsimp [u]; linarith
  have hr : 2 ≤ r := by dsimp [r]; linarith
  have hu : 0 < u - s := sub_pos.mpr hsu
  have hl : 0 < S.side := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le S.side_ge
  have hd := S.window.d_pos
  have hv := S.window.v_pos.le
  have hdl := KernelEstimates.cutoff_le_side S.toKernelScale
  have hH : Measurable H := LimitHeights.centered_measurable S s
  have hper := (centered_start_support S s).mono fun _ h => h.1
  obtain ⟨κ, hκ, hκeq⟩ := maximiserMeasurable.2.2.2 (u - s) hu S.side hl S.side_lt y
  let ν := (κ ×ₖ Kernel.const Height (Measure.dirac y)).comap H hH
  have hν : ∀ᵐ ω ∂S.P, ν ω = (maximiser (u - s) (H ω) y).prod (Measure.dirac y) :=
    hper.mono fun ω hω => by
      change IsPeriodic S.side (H ω) at hω
      simp only [ν, Kernel.comap_apply, Kernel.prod_apply, Kernel.const_apply, hκeq _ hω]
  have hG₀ : G₀ = 1 ∨ ∃ (a : ℝ) (q : Plane), (a = 2 / 2 ∨ 3 * 2 / 2 ≤ a) ∧
      G₀ = fun X => ENNReal.ofReal (Real.exp (-(‖X a - q‖ ^ 2) / 2)) := by
    rcases hg' with rfl | ⟨q, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨1, q, Or.inl (by norm_num), rfl⟩
  have htime : u - s = r + 1 := by dsimp [u, r]; ring
  have hν₀ := hν
  rw [htime] at hν₀
  obtain ⟨hfin, hm⟩ := hrem S.d S.v S.window.toWindow S.side S.side_ge hdl S.side_lt S.Ω S.P ξ₀
    (shifted_start_white S s) S.μ S.stationaryMeasure H hH hper (centered_start_center_law S s)
    (centered_start_indep S s) r 1 2 zero_lt_two hr le_rfl le_rfl y (Icc 0 r) measurableSet_Icc
    Subset.rfl ν inferInstance hν₀ G₀ hG₀
  let M₀ := pathMass η S.d S.v ξ₀ (Icc 0 r) 0 (r + 1) ν G₀
  let N₀ := pathMass η S.d S.v ξ₀ (Icc 0 r \ Icc 0 2) 0 (r + 1) ν G₀
  let M := initialMass η S.d S.v S.ξ I s u y H G
  let N := initialMass η S.d S.v S.ξ J s u y H G
  let B (ω : S.Ω) := ENNReal.ofReal (Real.exp (smoothedHeight (u - s) (H ω) y))
  have hs₁ : s + 1 ∈ Icc s u := ⟨by linarith, by dsimp [u]; linarith⟩
  have he (A : Set ℝ) (hA : MeasurableSet A) :
      pathMass η S.d S.v ξ₀ ((fun q => q + s) ⁻¹' A) 0 (r + 1) ν G₀ =
        pathMass η S.d S.v S.ξ A s u ν G := by
    have hh := pathMass_shift_bivariate (η := η) hd hv hl S.white.measurable_uncurry hA hsu
      hs₁ hs₁ ν (g ∘ Prod.snd) (hg.comp measurable_snd)
    simpa only [htime, add_sub_cancel_left, G, G₀, ξ₀, Function.comp_apply] using hh
  have heI : pathMass η S.d S.v S.ξ I s u ν G = M₀ := by
    rw [← he I measurableSet_Icc]
    exact congrArg (fun A => pathMass η S.d S.v ξ₀ A 0 (r + 1) ν G₀) (shift_Icc s t)
  have heJ : pathMass η S.d S.v S.ξ J s u ν G = N₀ := by
    rw [← he J (measurableSet_Icc.diff measurableSet_Icc)]
    exact congrArg (fun A => pathMass η S.d S.v ξ₀ A 0 (r + 1) ν G₀) (shift_cut s t)
  have hG : Measurable G := hg.comp (ContinuousMap.measurable_eval _)
  have hMN : ∀ᵐ ω ∂S.P, M ω = B ω * M₀ ω ∧ N ω = B ω * N₀ ω := by
    filter_upwards [hν] with ω hω
    exact ⟨(initialMass_eq_pathMass hd hv hl S.white.measurable_uncurry measurableSet_Icc
      hsu y H ν ω hω hG).trans (congrArg (B ω * ·) (congrFun heI ω)),
      (initialMass_eq_pathMass hd hv hl S.white.measurable_uncurry
        (measurableSet_Icc.diff measurableSet_Icc) hsu y H ν ω hω hG).trans
        (congrArg (B ω * ·) (congrFun heJ ω))⟩
  have hB (ω : S.Ω) : B ω ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  change (∀ᵐ ω ∂S.P, M ω ≠ 0 ∧ M ω ≠ ⊤ ∧ N ω ≠ 0 ∧ N ω ≠ ⊤) ∧
    ∫⁻ ω, ((M ω / N ω) ^ (2 : ℝ) + (M ω / N ω) ^ (-p)) ∂S.P ≤ ENNReal.ofReal C
  constructor
  · filter_upwards [hMN, hfin] with ω ⟨hM, hN⟩ ⟨hm₀, hmt, hn₀, hnt⟩
    rw [hM, hN]
    exact ⟨mul_ne_zero (hB ω) hm₀, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmt,
      mul_ne_zero (hB ω) hn₀, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnt⟩
  · refine (lintegral_congr_ae ?_).trans_le hm
    filter_upwards [hMN] with ω ⟨hM, hN⟩
    change (M ω / N ω) ^ (2 : ℝ) + (M ω / N ω) ^ (-p) =
      (M₀ ω / N₀ ω) ^ (2 : ℝ) + (M₀ ω / N₀ ω) ^ (-p)
    rw [hM, hN, ENNReal.mul_div_mul_left _ _ (hB ω) ENNReal.ofReal_ne_top]

end KPZ.DerivativeProof
