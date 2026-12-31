module

public import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Covariance

/-!
# Jointly adapted reconstruction of the flow

The noise evaluated on a bridge profile is supported in its time interval.
On every subinterval starting at the same time, a regional series on the
larger strip gives the same flow almost surely, simultaneously at all
initial heights. The joint measurability input applies to that series.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Foundations.FlowProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ ζ : NoiseSpace l → Ω → ℝ} {s r t : ℝ}

private theorem profile_support (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hrt : r ≤ t)
    (X : Path) : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ Icc s t ×ˢ (univ : Set Plane) →
      pathProfile η d v l (Icc s r) X p = 0 := by
  filter_upwards [Profile.ae_profile_eq η hd hv hl measurableSet_Icc measure_Icc_lt_top X]
    with p hp hout
  have ht : p.1 ∉ Icc s r := fun hs => hout ⟨Icc_subset_Icc le_rfl hrt hs, mem_univ _⟩
  rw [hp, pathProfileFun, indicator_of_notMem ht, mul_zero, zero_mul]

private theorem ae_planar_agree (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hmξ : Measurable (Function.uncurry ξ)) (hmζ : Measurable (Function.uncurry ζ))
    (he : ∀ X : Path, ∀ᵐ ω ∂P, ζ (pathProfile η d v l (Icc s r) X) ω =
      ξ (pathProfile η d v l (Icc s r) X) ω) (x y : Plane) :
    ∀ᵐ ω ∂P, transitionKernel η d v ξ (Icc s r) s r x y ω =
      transitionKernel η d v ζ (Icc s r) s r x y ω := by
  have hw (χ : NoiseSpace l → Ω → ℝ) (hm : Measurable (Function.uncurry χ)) :=
    (Measurability.measurable_weight η hd hv hl hm measurableSet_Icc
      (Metric.isBounded_Icc s r)).ennreal_ofReal
  have hweight (X : Path) : ∀ᵐ ω ∂P, ENNReal.ofReal (weight η d v ξ (Icc s r) X ω) =
      ENNReal.ofReal (weight η d v ζ (Icc s r) X ω) := by
    filter_upwards [he X] with ω hω
    simp only [weight, hω]
  filter_upwards [ae_section (μ := bridge s r x y) (hw ξ hmξ) (hw ζ hmζ) hweight] with ω hω
  simp only [transitionKernel, inter_self, lintegral_congr_ae hω]

private theorem planar_left_measurable {F : (Plane × Plane) × Ω → ℝ≥0∞}
    (hF : Measurable F) (y : Plane) :
    Measurable (fun p : Plane × Ω => F ((p.1, y), p.2)) :=
  hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

private theorem ae_flow_agree (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hmξ : Measurable (Function.uncurry ξ)) (hmζ : Measurable (Function.uncurry ζ))
    (he : ∀ X : Path, ∀ᵐ ω ∂P, ζ (pathProfile η d v l (Icc s r) X) ω =
      ξ (pathProfile η d v l (Icc s r) X) ω) :
    ∀ᵐ ω ∂P, ∀ h : Height, flow η d v ξ s r h ω = flow η d v ζ s r h ω := by
  have hplan (y : Plane) :
      ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Plane), transitionKernel η d v ξ (Icc s r) s r x y ω =
        transitionKernel η d v ζ (Icc s r) s r x y ω := by
    have hm (χ : NoiseSpace l → Ω → ℝ) (hχ : Measurable (Function.uncurry χ)) :
        Measurable (fun p : Plane × Ω => transitionKernel η d v χ (Icc s r) s r p.1 y p.2) :=
      planar_left_measurable (measurable_planar (η := η) hd hv hl hχ s r) y
    exact ae_section (hm ξ hmξ) (hm ζ hmζ) (fun x => ae_planar_agree hd hv hl hmξ hmζ he x y)
  filter_upwards [ae_all_iff.2 fun n : ℕ => hplan (denseSeq Plane n)] with ω hω h
  apply toHeight_congr_dense
  intro n
  by_cases hsr : s < r
  · have hi := lintegral_congr_ae ((hω n).mono fun x hx =>
        congrArg (fun a : ℝ≥0∞ => a * ENNReal.ofReal (Real.exp (h x))) hx)
    simp only [evolve, ite_eq_left hsr, hi]
  · simp only [evolve, ite_eq_right hsr]

theorem measurable_flow_at (h : JointTime.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hm : Measurable (Function.uncurry ξ)) (hst : s ≤ t) :
    Measurable (fun p : Height × Ω => flow η d v ξ s t p.1 p.2) :=
  (h η d v l hd hv hdl Ω ξ hm s).2.2.comp
    ((measurable_const (a := (⟨t, hst⟩ : Ici s))).prodMk measurable_fst |>.prodMk measurable_snd)

omit [MeasurableSpace Ω] in
private theorem measurable_regional_flow (h : JointTime.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (R : Set (ℝ × Plane)) (E : Regional.Basis l R) :
    Measurable[(inferInstance : MeasurableSpace (ℝ × Height)).prod (noiseSigma ξ R)]
      (fun p : (ℝ × Height) × Ω => flow η d v (E.series ξ) s (max s p.1.1) p.1.2 p.2) := by
  let : MeasurableSpace Ω := noiseSigma ξ R
  have hm := (h η d v l hd hv hdl Ω (E.series ξ) E.measurable_series s).2.2
  have ht : Measurable (fun p : (ℝ × Height) × Ω => (⟨max s p.1.1, le_max_left _ _⟩ : Ici s)) :=
    (measurable_const.max measurable_fst.fst).subtype_mk
  exact hm.comp ((ht.prodMk measurable_fst.snd).prodMk measurable_snd)

theorem adapted_flow (h : JointTime.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P) :
    ∃ Ψ : (ℝ × Height) × Ω → Height,
      Measurable[(inferInstance : MeasurableSpace (ℝ × Height)).prod
        (noiseSigma ξ (Icc s t ×ˢ univ))] Ψ ∧
      ∀ r ∈ Icc s t, ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
        flow η d v ξ s r h ω = Ψ ((r, h), ω) := by
  let R := Icc s t ×ˢ (univ : Set Plane)
  obtain ⟨E⟩ := Regional.basis_nonempty (l := l) R
  refine ⟨fun p => flow η d v (E.series ξ) s (max s p.1.1) p.1.2 p.2,
    measurable_regional_flow h hd hv hdl R E, ?_⟩
  intro r hr
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm : Measurable (Function.uncurry (E.series ξ)) :=
    E.measurable_series.mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono (Regional.noiseSigma_le hξ.toIsWhiteNoise)))
      le_rfl
  have he (X : Path) := E.series_ae_eq hξ.toIsWhiteNoise (profile_support (η := η) hd hv hl hr.2 X)
  filter_upwards [ae_flow_agree hd hv hl hξ.measurable_uncurry hm he] with ω hω h _
  simpa only [max_eq_right hr.1] using hω h

end KPZ.Foundations.FlowProof
