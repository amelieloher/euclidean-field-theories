module

public import KPZ.Statements.Foundations.FlowLaw
import KPZ.Proofs.Foundations.Independence.Restrict
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Weight.Mass

/-!
# Reading the flow and future noise relative to the starting time

Use the time shift of the path mass with a Dirac endpoint law in the
Cole–Hopf formula (Sections 8.2 and 8.3). The shifted future tests
pull back to tests supported after the original start.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Future

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

/-- The noise in coordinates relative to the start at time s. -/
@[expose] public noncomputable def shiftNoiseToZero (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) :
    NoiseSpace l → Ω → ℝ := mapNoise (l' := l) (spaceTimeShift l (-s) 0) 1 ξ

public theorem shift_white_and_sigma (hl : 0 < l) (hξ : IsWhiteNoise l ξ P) (s : ℝ) :
    IsWhiteNoise l (shiftNoiseToZero ξ s) P ∧
      noiseSigma (shiftNoiseToZero ξ s) (Ici 0 ×ˢ univ) ≤ noiseSigma ξ (Ici s ×ˢ univ) := by
  have hm := (spaceTimeMaps l hl).1 (-s) 0 (by exact measurable_const)
  have hr := mapNoise_isWhiteNoise l l _ 1 hm.1 one_ne_zero (by simpa using hm.2) Ω P ξ hξ
  refine ⟨hr.1, ?_⟩
  have hpre : spaceTimeShift l (-s) 0 ⁻¹' (Ici 0 ×ˢ (univ : Set Plane)) = Ici s ×ˢ univ := by
    ext p
    simp [spaceTimeShift]
  simpa only [shiftNoiseToZero, hpre] using hr.2.2 (Ici 0 ×ˢ univ)

public theorem shiftNoiseToZero_white (hl : 0 < l) (hξ : IsWhiteNoise l ξ P) (s : ℝ) :
    IsWhiteNoise l (shiftNoiseToZero ξ s) P :=
  (shift_white_and_sigma hl hξ s).1

public theorem futureConfig_measurable (hl : 0 < l) (hξ : IsWhiteNoise l ξ P) (s : ℝ) :
    Measurable[noiseSigma ξ (Ici s ×ˢ univ)]
      (fun ω (f : NoiseSpace l) => shiftNoiseToZero ξ s (restrictTest (Ici 0 ×ˢ univ) f) ω) := by
  have hσ := (shift_white_and_sigma hl hξ s).2
  let : MeasurableSpace Ω := noiseSigma ξ (Ici s ×ˢ univ)
  refine measurable_pi_iff.2 fun f => Measurable.of_comap_le (?_ :
    MeasurableSpace.comap (shiftNoiseToZero ξ s (restrictTest (Ici 0 ×ˢ univ) f)) inferInstance ≤
      noiseSigma ξ (Ici s ×ˢ univ))
  have hs : MeasurableSet (Ici (0 : ℝ) ×ˢ (univ : Set Plane)) :=
    measurableSet_Ici.prod MeasurableSet.univ
  have hz : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ Ici (0 : ℝ) ×ˢ (univ : Set Plane) →
      restrictTest (Ici (0 : ℝ) ×ˢ (univ : Set Plane)) f p = 0 := by
    simpa only [restrictTest, (Lp.memLp f).indicator hs, dite_true, NoiseGen.restrictNoise] using
      NoiseGen.restrictNoise_vanishes hs Subset.rfl f
  apply le_trans _ hσ
  exact le_iSup₂ (f := fun (h : NoiseSpace l)
    (_ : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ Ici (0 : ℝ) ×ˢ (univ : Set Plane) → h p = 0) =>
      MeasurableSpace.comap (shiftNoiseToZero ξ s h) inferInstance) _ hz

private theorem kernel_shift_to_zero (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (s r : ℝ) (hr : 0 < r)
    (x y : Plane) (ω : Ω) :
    transitionKernel η d v (shiftNoiseToZero ξ s) (Icc 0 r) 0 r x y ω =
      transitionKernel η d v ξ (Icc s (s + r)) s (s + r) x y ω := by
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (x, y))
  have hmass := congrFun (WeightAux.mass_shift η hd hv hl hξ
    (I := Icc s (s + r)) measurableSet_Icc (lt_add_of_pos_right s hr)
    (0 : Measure Ω) ν (G := 1) measurable_const (-s) 0 0).1 ω
  have hI : (fun ρ : ℝ => ρ - -s) ⁻¹' Icc s (s + r) = Icc 0 r := by
    ext ρ
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have ht : s + r + -s = r := by ring
  have hzero : (⟨fun q : ℝ => (0 : Plane) + q • 0, by fun_prop⟩ : C(ℝ, Plane)) = 0 := by
    ext q
    simp
  have hmap : (fun p : Plane × Plane => p) = id := rfl
  simp only [hzero, add_neg_cancel, ht, hI, ContinuousMap.coe_zero, Pi.zero_apply, add_zero,
    Prod.mk.eta, hmap, Kernel.map_id, Pi.one_def, Function.comp_apply, ν, pathMass, Kernel.const_apply,
    lintegral_dirac, one_mul, inter_self] at hmass
  have hdura : s + r - s = r := by ring
  simpa only [transitionKernel, shiftNoiseToZero, sub_zero, hdura, inter_self] using
    congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (heatKernel r (y - x)) * z) hmass

public theorem flow_shift_to_zero (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (s r : ℝ) (hr : 0 ≤ r) (a : Height) (ω : Ω) :
    flow η d v (shiftNoiseToZero ξ s) 0 r a ω = flow η d v ξ s (s + r) a ω := by
  unfold flow
  congr 1
  funext y
  rcases hr.eq_or_lt with rfl | hr
  · simp [evolve]
  · simp only [evolve, ite_eq_left hr, ite_eq_left (lt_add_of_pos_right s hr),
      kernel_shift_to_zero hd hv hl hξ s r hr]

end KPZ.Foundations.Future
