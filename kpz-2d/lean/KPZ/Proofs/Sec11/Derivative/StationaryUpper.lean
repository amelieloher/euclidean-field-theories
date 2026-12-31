module

import KPZ.Proofs.Sec11.LimitHeights.Spatial
import KPZ.Proofs.Sec11.Kernels.Scale
public import KPZ.Proofs.Sec11.Derivative.StartMass
public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Sec11.Derivative.MassAlgebra
import KPZ.Proofs.Sec11.Derivative.Removal
import KPZ.Proofs.Sec11.Derivative.TimeShift
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Sec08.StationaryRemoval

/-! # Upper bounds for restricted stationary masses after removal -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

open Foundations

/-- Conditional Markov for a bounded factor of two positions. If the factor
vanishes on the free path law, both masses vanish and the strict upper-tail
event is empty. -/
public theorem initialMass_removal_upper_tail {η : Mollifier} {Cw : ℝ}
    (hCw : 1 ≤ Cw) (S : StationaryScale η Cw) {s t a : ℝ}
    (ha : 0 < a) (hat : s + a ≤ t) (ha₂ : a ≤ 2) (y : Plane)
    {r r' : ℝ} (hr : r ∈ Icc s (t + 1)) (hr' : r' ∈ Icc s (t + 1))
    (g : Plane × Plane → ℝ≥0∞) (hg : Measurable g) (hg₁ : ∀ z, g z ≤ 1)
    {k : ℝ≥0∞} (hk : k ≠ 0) (hkt : k ≠ ⊤) :
    let H := fun ω => center S.side (S.H s ω)
    let M := initialMass η S.d S.v S.ξ (Icc s t) s (t + 1) y H (fun X => g (X r, X r'))
    let N := initialMass η S.d S.v S.ξ (Icc s t \ Icc s (s + a)) s (t + 1) y H
      (fun X => g (X r, X r'))
    S.P {ω | k * N ω < M ω} ≤ k⁻¹ := by
  let H := fun ω => center S.side (S.H s ω)
  let ξ₀ := Future.shiftNoiseToZero S.ξ s
  let u := t + 1
  let d := t - s
  let I := Icc s t
  let J := Icc s t \ Icc s (s + a)
  let G (X : Path) := g (X r, X r')
  let G₀ (X : Path) := g (X (r - s), X (r' - s))
  let M := initialMass η S.d S.v S.ξ I s u y H G
  let N := initialMass η S.d S.v S.ξ J s u y H G
  change S.P {ω | k * N ω < M ω} ≤ _
  have hsu : s < u := by dsimp [u]; linarith
  have hd : a ≤ d := by dsimp [d]; linarith
  have hu : 0 < u - s := sub_pos.mpr hsu
  have hdu : u - s = d + 1 := by dsimp [u, d]; ring
  have hl : 0 < S.side := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le S.side_ge
  have hcut := KernelEstimates.cutoff_le_side S.toKernelScale
  have hD := S.window.d_pos
  have hV := S.window.v_pos.le
  have hH : Measurable H := LimitHeights.centered_measurable S s
  have hper : ∀ᵐ ω ∂S.P, IsPeriodic S.side (H ω) :=
    (centered_start_support S s).mono fun _ h => h.1
  have hG : Measurable G :=
    hg.comp ((ContinuousMap.measurable_eval r).prodMk (ContinuousMap.measurable_eval r'))
  have hG₀ : Measurable G₀ :=
    hg.comp ((ContinuousMap.measurable_eval _).prodMk (ContinuousMap.measurable_eval _))
  have hmeI : MeasurableSet I := measurableSet_Icc
  have hmeJ : MeasurableSet J := hmeI.diff measurableSet_Icc
  have hzeroI (ω : S.Ω) := initialMass_eq_zero_iff_free (η := η) (H := H) (ω := ω)
    (y := y) hD hV hl S.white.measurable_uncurry hmeI hsu G hG
  have hzeroJ (ω : S.Ω) := initialMass_eq_zero_iff_free (η := η) (H := H) (ω := ω)
    (y := y) hD hV hl S.white.measurable_uncurry hmeJ hsu G hG
  by_cases hfree : ∀ᵐ x ∂(volume : Measure Plane), ∀ᵐ X ∂bridge s u x y, G X = 0
  · have hM : ∀ ω, M ω = 0 := fun ω => (hzeroI ω).2 hfree
    simp only [hM, not_lt_zero, ofPred_false, measure_empty]
    exact bot_le
  have hMpos (ω : S.Ω) : M ω ≠ 0 := fun h => hfree ((hzeroI ω).1 h)
  have hNpos (ω : S.Ω) : N ω ≠ 0 := fun h => hfree ((hzeroJ ω).1 h)
  obtain ⟨κ, hκ, hκeq⟩ := maximiserMeasurable.2.2.2 (u - s) hu S.side hl S.side_lt y
  let ν := (κ ×ₖ Kernel.const Height (Measure.dirac y)).comap H hH
  have hν : ∀ᵐ ω ∂S.P, ν ω = (maximiser (u - s) (H ω) y).prod (Measure.dirac y) :=
    hper.mono fun ω hω => by
      simp only [ν, Kernel.comap_apply, Kernel.prod_apply, Kernel.const_apply, hκeq _ hω]
  have hν₀ := hν
  rw [hdu] at hν₀
  let I₀ := Icc (0 : ℝ) d
  let J₀ := I₀ \ Icc 0 a
  have heI : (fun q : ℝ => q + s) ⁻¹' I = I₀ := by
    ext z
    simp only [I, I₀, mem_preimage, mem_Icc, d]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  have heJ : (fun q : ℝ => q + s) ⁻¹' J = J₀ := by
    rw [show J = I \ Icc s (s + a) from rfl, preimage_sdiff, heI]
    congr 1
    ext z
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  let M₀ := pathMass η S.d S.v ξ₀ I₀ 0 (d + 1) ν G₀
  let N₀ := pathMass η S.d S.v ξ₀ J₀ 0 (d + 1) ν G₀
  let B (ω : S.Ω) := ENNReal.ofReal (Real.exp (smoothedHeight (u - s) (H ω) y))
  have hsI := pathMass_shift_bivariate (η := η) hD hV hl S.white.measurable_uncurry hmeI hsu
    hr hr' ν g hg
  have hsJ := pathMass_shift_bivariate (η := η) hD hV hl S.white.measurable_uncurry hmeJ hsu
    hr hr' ν g hg
  change pathMass η S.d S.v ξ₀ _ 0 (u - s) ν G₀ = pathMass η S.d S.v S.ξ I s u ν G at hsI
  change pathMass η S.d S.v ξ₀ _ 0 (u - s) ν G₀ = pathMass η S.d S.v S.ξ J s u ν G at hsJ
  rw [heI, hdu] at hsI
  rw [heJ, hdu] at hsJ
  have hMN : ∀ᵐ ω ∂S.P, M ω = B ω * M₀ ω ∧ N ω = B ω * N₀ ω := by
    filter_upwards [hν] with ω hω
    exact ⟨(initialMass_eq_pathMass hD hV hl S.white.measurable_uncurry hmeI hsu y H ν ω hω hG).trans
      (congrArg (B ω * ·) (congrFun hsI.symm ω)),
      (initialMass_eq_pathMass hD hV hl S.white.measurable_uncurry hmeJ hsu y H ν ω hω hG).trans
      (congrArg (B ω * ·) (congrFun hsJ.symm ω))⟩
  have hwhite := shifted_start_white S s
  have hInd := centered_start_indep S s
  have hLaw := centered_start_center_law S s
  obtain ⟨_, _, hrem⟩ := removal_partStationary η Cw hCw 1 one_pos
  obtain ⟨hfin, _⟩ := hrem S.d S.v S.window.toWindow S.side S.side_ge hcut S.side_lt S.Ω S.P ξ₀
    hwhite S.μ S.stationaryMeasure H hH hper hLaw hInd d 1 a ha hd ha₂ le_rfl y I₀ measurableSet_Icc
    Subset.rfl ν inferInstance hν₀ 1 (Or.inl rfl)
  have hfinG : ∀ᵐ ω ∂S.P, M₀ ω ≠ 0 ∧ M₀ ω ≠ ⊤ ∧ N₀ ω ≠ 0 ∧ N₀ ω ≠ ⊤ := by
    filter_upwards [hMN, hfin] with ω ⟨hM, hN⟩ ⟨_, hmt, _, hnt⟩
    have hle (A : Set ℝ) : pathMass η S.d S.v ξ₀ A 0 (d + 1) ν G₀ ω ≤
        pathMass η S.d S.v ξ₀ A 0 (d + 1) ν 1 ω := by
      unfold pathMass
      refine lintegral_mono fun z => lintegral_mono fun X => ?_
      gcongr
      exact hg₁ _
    refine ⟨?_, ne_top_of_le_ne_top hmt (hle I₀), ?_, ne_top_of_le_ne_top hnt (hle J₀)⟩
    · intro he
      exact hMpos ω (by rw [hM, he, mul_zero])
    · intro he
      exact hNpos ω (by rw [hN, he, mul_zero])
  have htail := stationaryRemoval_upper_tail hD hV hcut S.side_lt hwhite S.stationaryMeasure H hH
    hper hLaw hInd ha hd ha₂ le_rfl y (I := I₀) measurableSet_Icc Subset.rfl ν hν₀ hG₀ hfinG hk hkt
  refine (measure_mono_ae ?_).trans htail
  filter_upwards [hMN, hfinG] with ω ⟨hM, hN⟩ ⟨_, hmT, hn0, hnT⟩ hb
  change k * N ω < M ω at hb
  rw [hM, hN, mul_left_comm k] at hb
  have hb' : k * N₀ ω < M₀ ω := by
    by_contra! h
    exact hb.not_ge (by gcongr)
  change k ≤ M₀ ω / N₀ ω
  exact ((ENNReal.le_div_iff_mul_le (.inl hn0) (.inl hnT)).2 hb'.le)

end KPZ.DerivativeProof
