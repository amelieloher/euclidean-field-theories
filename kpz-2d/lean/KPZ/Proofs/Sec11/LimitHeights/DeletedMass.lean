module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.PathMass
public import KPZ.Defs.Heights
public import KPZ.Defs.ValueAlong
public import KPZ.Defs.StationaryLaw
import KPZ.Proofs.Sec11.LimitHeights.FreeStart
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Identification of the before and after masses at a stationary height cut
in the original spatial units (Step 1 of the proof of Theorem 11.1). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ}

private theorem ae_retained_transition (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {s t : ℝ} (hst : s + 2 ≤ t) :
    ∀ᵐ ω ∂P, ∀ x y, transitionKernel η d v ξ (Icc (s + 1) (t - 1)) s t x y ω =
      ENNReal.ofReal (Real.exp (freeHeight η d v ξ s t x y ω)) := by
  filter_upwards [(Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s t hst).1]
    with ω hω x y
  have hp := KPZ.Foundations.HeightHeat.kernel_pos (show 0 < t - s by linarith) (y - x)
  have he : (∫⁻ X, ENNReal.ofReal
      (weight η d v ξ (Icc (s + 1) (t - 1) ∩ Icc s t) X ω) ∂bridge s t x y) =
      twoEndedMass η d v ξ s t x y ω := by
    unfold twoEndedMass mass
    rw [Kernel.const_apply, lintegral_dirac]
  rw [transitionKernel, he, hω x y, freeHeight, Real.exp_add, Real.exp_log hp,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

private theorem deleted_active_ae (s t : ℝ) :
    (Icc (s - 1) (t - 1) \ Icc (s - 1) (s + 1)) =ᵐ[volume] Icc (s + 1) (t - 1) := by
  filter_upwards [(volume : Measure ℝ).ae_ne (s + 1)] with u hu
  apply propext
  simp only [Set.mem_sdiff, mem_Icc]
  constructor
  · rintro ⟨⟨hau, hbu⟩, h⟩
    exact ⟨le_of_not_ge (fun hle => h ⟨hau, hle⟩), hbu⟩
  · rintro ⟨hau, hbu⟩
    exact ⟨⟨by linarith, hbu⟩, fun h => hu (le_antisymm h.2 hau)⟩

/-- After removal, normalizing the endpoint law back to its unnormalized density
gives the convolution of the smoothed starting height and the two-ended kernel. -/
public theorem fixedTimes_deleted_stationary_mass (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hst : s + 2 ≤ t) (h : Ω → Height)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (h ω)) (y : Plane) (ν : Kernel Ω (Plane × Plane))
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser (t - (s - 1)) (h ω) y).prod (Measure.dirac y)) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (smoothedHeight (t - (s - 1)) (h ω) y)) *
      pathMass η d v ξ (Icc (s - 1) (t - 1) \ Icc (s - 1) (s + 1)) (s - 1) t ν 1 ω =
      ∫⁻ x, ENNReal.ofReal (Real.exp (smoothedHeight 1 (h ω) x +
        freeHeight η d v ξ s t x y ω)) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let I := Icc (s + 1) (t - 1)
  let J := Icc (s - 1) (t - 1) \ Icc (s - 1) (s + 1)
  have hI : MeasurableSet I := measurableSet_Icc
  have hJ : MeasurableSet J := measurableSet_Icc.diff measurableSet_Icc
  have hsubI : I ⊆ Icc s t := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hsubJ : J ⊆ Icc (s - 1) t := fun _ h => ⟨h.1.1, by linarith [h.1.2]⟩
  have hsubI' := hsubI.trans (Icc_subset_Icc_left (show s - 1 ≤ s by linarith))
  have hfJ : volume J < ⊤ := ((Metric.isBounded_Icc (s - 1) t).subset hsubJ).measure_lt_top
  have hfI : volume I < ⊤ := ((Metric.isBounded_Icc s t).subset hsubI).measure_lt_top
  filter_upwards [hν, hper, ae_retained_transition (η := η) hd hv hdl hξ.toIsWhiteNoise hst]
    with ω hνω hω htransition
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h ω) hω
  have hm : pathMass η d v ξ J (s - 1) t ν 1 ω =
      pathMass η d v ξ I (s - 1) t ν 1 ω := by
    unfold pathMass
    simp only [inter_eq_left.mpr hsubJ, inter_eq_left.mpr hsubI']
    exact lintegral_congr fun z => lintegral_congr fun X => by
      rw [Foundations.Additivity.weight_eq_of_ae η hd hv hl hJ hI hfJ hfI
        (deleted_active_ae s t) X ω]
  change _ * pathMass η d v ξ J (s - 1) t ν 1 ω = _
  rw [hm, fixedTimes_pathMass_smoothStart η hd hv hl hξ.measurable_uncurry
    (show s - 1 < s by linarith) (show s < t by linarith) hI hsubI (h ω)
    (fun x => (le_abs_self _).trans (hC x)) y ω ν hνω]
  apply lintegral_congr
  intro x
  rw [show s - (s - 1) = 1 by ring, htransition x y, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Before removal, the same endpoint normalizing factor recovers the exponential
of the endpoint height with one unit of smoothing. -/
public theorem fixedTimes_full_stationary_mass (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hst : s < t) (h : Ω → Height)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (h ω)) (y : Plane) (ν : Kernel Ω (Plane × Plane))
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser (t - (s - 1)) (h ω) y).prod (Measure.dirac y)) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (smoothedHeight (t - (s - 1)) (h ω) y)) *
      pathMass η d v ξ (Icc (s - 1) (t - 1)) (s - 1) t ν 1 ω =
      ENNReal.ofReal (Real.exp (smoothedHeight 1 (flow η d v ξ (s - 1) (t - 1) (h ω) ω) y)) := by
  let I := Icc (s - 1) (t - 1)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have htimes : t - 1 + 1 = t := by ring
  have hdur : t - 1 - (s - 1) + 1 = t - (s - 1) := by ring
  have hs' : s - 1 < t - 1 := sub_lt_sub_right hst 1
  have hflow := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ
    (s - 1) (t - 1) hs'.le).2.2.1
  filter_upwards [hν, hper, hflow, Foundations.flowMass η d v l hd hv hdl hlt Ω P ξ hξ
    (s - 1) (t - 1) 1 hs' one_pos y] with ω hνω hω hreg hmass
  let g := flow η d v ξ (s - 1) (t - 1) (h ω) ω
  have hg : IsPeriodic l g := (hreg (h ω) hω).1
  obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := g) hg
  let := Foundations.HeightHeat.maximiser_probability one_pos g.continuous.measurable
    (fun x => (le_abs_self _).trans (hB x)) y
  have hr := hmass (h ω) hω 1 measurable_const
  simp only [Pi.one_apply, lintegral_one, measure_univ, mul_one, one_mul, htimes, hdur] at hr
  have hW := (Foundations.Measurability.measurable_weight_path η hd hv hl hξ.measurable_uncurry
    (measurableSet_Icc (a := s - 1) (b := t - 1)) (Metric.isBounded_Icc (s - 1) (t - 1))
    ω).ennreal_ofReal
  let A (q : Plane × Plane) :=
    ∫⁻ X, ENNReal.ofReal (weight η d v ξ I X ω) ∂bridge (s - 1) t q.1 q.2
  have hA : Measurable A :=
    (Foundations.Measurability.measurable_lintegral_bridge (s - 1) t
      (Ω := Ω) (f := fun q => ENNReal.ofReal (weight η d v ξ I q.2 ω))
      (hW.comp measurable_snd)).comp (measurable_id.prodMk (measurable_const (a := ω)))
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h ω) hω
  let := Foundations.HeightHeat.maximiser_probability (sub_pos.mpr (by linarith : s - 1 < t))
    (h ω).continuous.measurable (fun x => (le_abs_self _).trans (hC x)) y
  have hsub : I ⊆ Icc (s - 1) t := Icc_subset_Icc_right (by linarith)
  have hm : pathMass η d v ξ I (s - 1) t ν 1 ω =
      ∫⁻ x, A (x, y) ∂maximiser (t - (s - 1)) (h ω) y := by
    unfold pathMass
    simp only [Pi.one_apply, one_mul, inter_eq_left.mpr hsub, hνω]
    change (∫⁻ q, A q ∂(maximiser (t - (s - 1)) (h ω) y).prod (Measure.dirac y)) = _
    rw [lintegral_prod _ hA.aemeasurable]
    exact lintegral_congr fun x => lintegral_dirac' y
      (hA.comp (measurable_const.prodMk measurable_id))
  change _ * pathMass η d v ξ I (s - 1) t ν 1 ω = _
  rw [hm, ← hr, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_sub_cancel]

private theorem log_ratio_readout {a b : ℝ} {M D J : ℝ≥0∞}
    (hM : ENNReal.ofReal (Real.exp a) * M = ENNReal.ofReal (Real.exp b))
    (hD : ENNReal.ofReal (Real.exp a) * D = J) (hD₀ : D ≠ 0) (hDtop : D ≠ ⊤) :
    b = Real.log (M / D).toReal + Real.log J.toReal := by
  have hm := congrArg ENNReal.toReal hM
  have hj := congrArg ENNReal.toReal hD
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hm hj
  have hD' : D.toReal ≠ 0 := (ENNReal.toReal_pos hD₀ hDtop).ne'
  have hM' : M.toReal ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hm
    exact (Real.exp_pos b).ne' hm.symm
  rw [ENNReal.toReal_div, Real.log_div hM' hD', ← hj, Real.log_mul (Real.exp_pos a).ne' hD']
  have hb := congrArg Real.log hm
  rw [Real.log_mul (Real.exp_pos a).ne' hM', Real.log_exp, Real.log_exp] at hb
  rw [Real.log_exp]
  linarith only [hb]

/-- The unscaled logarithmic readout at the stationary cut. Finiteness and positivity of
the deletion mass are the conclusions used from stationary removal. -/
public theorem fixedTimes_stationary_log_deletion (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hst : s + 2 ≤ t) (H : ℝ → Ω → Height)
    (hH : IsStationarySolution η d v ξ P H) (y : Plane) (ν : Kernel Ω (Plane × Plane))
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser (t - (s - 1)) (H (s - 1) ω) y).prod (Measure.dirac y)) :
    let M ω := pathMass η d v ξ (Icc (s - 1) (t - 1)) (s - 1) t ν 1 ω
    let D ω := pathMass η d v ξ (Icc (s - 1) (t - 1) \ Icc (s - 1) (s + 1)) (s - 1) t ν 1 ω
    ∀ᵐ ω ∂P, D ω ≠ 0 → D ω ≠ ⊤ →
      smoothedHeight 1 (H (t - 1) ω) y = Real.log (M ω / D ω).toReal +
        Real.log (∫⁻ x, ENNReal.ofReal (Real.exp (smoothedHeight 1 (H (s - 1) ω) x +
          freeHeight η d v ξ s t x y ω))).toReal := by
  dsimp only
  obtain ⟨n, hn⟩ := exists_nat_ge (-(s - 1))
  have hs : -(n : ℝ) ≤ s - 1 := by simpa only [neg_neg] using neg_le_neg hn
  have hper : ∀ᵐ ω ∂P, IsPeriodic l (H (s - 1) ω) :=
    (hH.solves n).periodic.mono fun ω hp => hp _ hs
  have hst' : s < t := by linarith
  filter_upwards [fixedTimes_full_stationary_mass (η := η) hd hv hdl hlt hξ hst' (H (s - 1)) hper y ν hν,
    fixedTimes_deleted_stationary_mass (η := η) hd hv hdl hlt hξ hst (H (s - 1)) hper y ν hν,
    hH.flow (s - 1) (t - 1) (sub_lt_sub_right hst' 1)] with ω hM hD hflow hD₀ hDtop
  rw [← hflow] at hM
  exact log_ratio_readout hM hD hD₀ hDtop

end KPZ
