module

public import KPZ.Statements.SHF.FreeEnergy
public import KPZ.Proofs.SHF.FreeEnergy.Mollified.Core
public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Weight
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.SHF.Scaling
import KPZ.Proofs.SHF.Units.Pathwise
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# The three variables in units of `R_*` (Theorem 6.3, Step 1)

Source: `paper-shf/sections/06-fluctuations.tex:236-244` (Step 1 of the proof of Theorem 6.3
`t.moll`).

At every sample point, each of `P^pp_T`, `P^pl_T`, `P^fl_T` with smoothing length `ε` is the gain
`G^{[0,S]}_{0,S}[μ]` of the equation in units of `R_* = ε e^{2π/v}` (cutoff `e^{-2π/v}`), for a
regular white noise on the plane obtained from `ξ` by the maps of Section 8.3, with
`S = T/(ε e^{2π/v})²` and `μ = δ_{(0,0)}` (point to point) or `μ = δ_0 ⊗ p_S` (`coreLaw`).

* `pointToPoint_eq_gainOf`, `pointToPlane_eq_gainOf`, `flatToPoint_eq_gainOf`: the variables as
  gains, with the laws `δ_{(0,0)}`, `planeLaw T` and `flatLaw T = p_T(x) dx ⊗ δ_0`;
* `flat_reverse`: time reversal and a shift by `T` turn `flatLaw T` into `planeLaw T`;
* `unit_change`: the change of units `a` takes `coreLaw b T` to `coreLaw b (T/a²)`;
* `variable_eq_gainOf`: the three together.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.MollifiedEnds

variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- The law of ends `p_T(x) dx ⊗ δ_0` of the flat-to-point variable. -/
noncomputable def flatLaw (T : ℝ) : Measure (Plane × Plane) :=
  (volume.withDensity fun x : Plane => ENNReal.ofReal (heatKernel T x)).map
    fun x => (x, (0 : Plane))

theorem lintegral_flatLaw (T : ℝ) (f : Plane × Plane → ℝ≥0∞) :
    ∫⁻ z, f z ∂flatLaw T = ∫⁻ x, ENNReal.ofReal (heatKernel T x) * f (x, 0) := by
  unfold flatLaw
  rw [(measurableEmbedding_prod_mk_right (0 : Plane)).lintegral_map,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by unfold heatKernel; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rfl

theorem flatLaw_map_swap (T : ℝ) : (flatLaw T).map Prod.swap = planeLaw T := by
  unfold flatLaw planeLaw
  rw [Measure.map_map measurable_swap (by fun_prop)]
  rfl

theorem isProbabilityMeasure_flatLaw {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (flatLaw T) := by
  have h := isProbabilityMeasure_planeLaw hT
  rw [← flatLaw_map_swap] at h
  constructor
  have h1 := h.measure_univ
  rwa [Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ] at h1

theorem heatKernel_zero_sub (T : ℝ) (x : Plane) : heatKernel T (0 - x) = heatKernel T x := by
  simp only [heatKernel, zero_sub, norm_neg]

/-- The mass of a deterministic law of ends. -/
theorem mass_const (ξ : NoiseSpace ⊤ → Ω → ℝ) (I : Set ℝ) (s t : ℝ) (μ : Measure (Plane × Plane))
    (ω : Ω) : mass η d v ξ I s t (Kernel.const Ω μ) ω =
      ∫⁻ z, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X ω) ∂bridge s t z.1 z.2 ∂μ := rfl

/-- `P^pp_T` is the gain of `δ_{(0,0)}`. -/
theorem pointToPoint_eq_gainOf (ξ : NoiseSpace ⊤ → Ω → ℝ) {T : ℝ} (hT : 0 < T) (ω : Ω) :
    pointToPoint η d v ξ T ω = gainOf η d v ξ (Icc 0 T) 0 T (Measure.dirac (0, 0)) ω := by
  have hp : 0 < heatKernel T 0 := by unfold heatKernel; positivity
  rw [pointToPoint, gainOf, mass_const, lintegral_dirac, transitionKernel, sub_zero, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le, mul_div_cancel_left₀ _ hp.ne']

/-- `P^pl_T` is the gain of `planeLaw T`. -/
theorem pointToPlane_eq_gainOf (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    pointToPlane η d v ξ T ω = gainOf η d v ξ (Icc 0 T) 0 T (planeLaw T) ω := by
  rw [pointToPlane, gainOf, mass_const, lintegral_planeLaw]
  simp only [transitionKernel, sub_zero]

/-- `P^fl_T` is the gain of `flatLaw T`. -/
theorem flatToPoint_eq_gainOf (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    flatToPoint η d v ξ T ω = gainOf η d v ξ (Icc 0 T) 0 T (flatLaw T) ω := by
  rw [flatToPoint, gainOf, mass_const, lintegral_flatLaw]
  simp only [transitionKernel, sub_zero, heatKernel_zero_sub]

/-- The image of a regular white noise on the plane by time reversal is one. -/
theorem regular_reversal {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) :
    IsRegularWhiteNoise ⊤ (mapNoise (l' := ⊤) spaceTimeReversal 1 ξ) P := by
  have hm := (spaceTimeMaps ⊤ (by simp)).2.1
  refine (mapNoise_isWhiteNoise ⊤ ⊤ spaceTimeReversal 1 hm.1 one_ne_zero ?_ Ω P ξ
    hξ.toIsWhiteNoise).2.1 hξ
  rw [hm.2]
  simp

/-- The image of a regular white noise on the plane by a shift is one. -/
theorem regular_shift {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (s₀ : ℝ) (g : C(ℝ, Plane)) :
    IsRegularWhiteNoise ⊤ (mapNoise (l' := ⊤) (spaceTimeShift ⊤ s₀ g) 1 ξ) P := by
  have hm := (spaceTimeMaps ⊤ (by simp)).1 s₀ g g.continuous.measurable
  refine (mapNoise_isWhiteNoise ⊤ ⊤ _ 1 hm.1 one_ne_zero ?_ Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  rw [hm.2]
  simp

/-- **Time reversal and a shift by `T`** turn the flat-to-point law into the point-to-plane law,
at every sample point. -/
theorem flat_reverse {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ} (hT : 0 < T) :
    ∃ ξ' : NoiseSpace ⊤ → Ω → ℝ, IsRegularWhiteNoise ⊤ ξ' P ∧ ∀ ω,
      mass η d v ξ (Icc 0 T) 0 T (Kernel.const Ω (flatLaw T)) ω =
        mass η d v ξ' (Icc 0 T) 0 T (Kernel.const Ω (planeLaw T)) ω := by
  have := isProbabilityMeasure_flatLaw hT
  have := isProbabilityMeasure_planeLaw hT
  set ξ₁ := mapNoise (l' := ⊤) spaceTimeReversal 1 ξ
  have hξ₁ : IsRegularWhiteNoise ⊤ ξ₁ P := regular_reversal hξ
  have h₁ := (massTransform η d v ⊤ hd hv (by simp) Ω P ξ hξ.toIsWhiteNoise.measurable_uncurry
    (Icc 0 T) measurableSet_Icc (Metric.isBounded_Icc 0 T) 0 T hT (Kernel.const Ω (flatLaw T))
    inferInstance 1 measurable_const).2.1.1
  rw [Kernel.map_const _ measurable_swap, flatLaw_map_swap, neg_zero, Pi.one_comp] at h₁
  have hI₁ : MeasurableSet (Neg.neg ⁻¹' Icc (0 : ℝ) T) := measurable_neg measurableSet_Icc
  have hb₁ : Bornology.IsBounded (Neg.neg ⁻¹' Icc (0 : ℝ) T) := by
    rw [neg_preimage, neg_Icc]
    exact Metric.isBounded_Icc _ _
  have h₂ := (massTransform η d v ⊤ hd hv (by simp) Ω P ξ₁ hξ₁.toIsWhiteNoise.measurable_uncurry
    _ hI₁ hb₁ (-T) 0 (by linarith) (Kernel.const Ω (planeLaw T)) inferInstance 1
    measurable_const).1 T 0 0
  have hset : (fun ρ => ρ - T) ⁻¹' (Neg.neg ⁻¹' Icc (0 : ℝ) T) = Icc 0 T := by
    ext ρ
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [Pi.one_comp, hset, neg_add_cancel, zero_add, ContinuousMap.coe_mk, smul_zero,
    add_zero, Prod.mk.eta, Kernel.map_id'] at h₂
  obtain ⟨h₂, -⟩ := h₂
  refine ⟨mapNoise (l' := ⊤) (spaceTimeShift ⊤ T fun _ => 0) 1 ξ₁,
    regular_shift hξ₁ T ⟨fun _ => 0, continuous_const⟩, fun ω => ?_⟩
  rw [mass_eq_pathMass, mass_eq_pathMass, ← h₁, h₂]

/-- `(volume.withDensity p_T).map (a⁻¹ •) = volume.withDensity p_{T/a²}`. -/
theorem map_smul_heat {a : ℝ} (ha : 0 < a) (T : ℝ) :
    (volume.withDensity fun y : Plane => ENNReal.ofReal (heatKernel T y)).map
        (fun y => a⁻¹ • y) =
      volume.withDensity fun y : Plane => ENNReal.ofReal (heatKernel (T / a ^ 2) y) := by
  have hf : Measurable fun y : Plane => a⁻¹ • y := measurable_const_smul _
  have hfin : Module.finrank ℝ Plane = 2 := by simp [Plane]
  let e : Plane ≃ᵐ Plane := MeasurableEquiv.smul₀ a ha.ne'
  have hmap : (volume : Measure Plane).map e = ENNReal.ofReal |(a ^ 2)⁻¹| • volume := by
    have h := Measure.map_addHaar_smul (volume : Measure Plane) ha.ne'
    rw [hfin] at h
    exact h
  ext A hA
  rw [Measure.map_apply hf hA, withDensity_apply _ (hf hA), withDensity_apply _ hA]
  let F : Plane → ℝ≥0∞ :=
    ((fun y : Plane => a⁻¹ • y) ⁻¹' A).indicator fun y => ENNReal.ofReal (heatKernel T y)
  have key : ∫⁻ u in A, ENNReal.ofReal (heatKernel (T / a ^ 2) u) =
      ∫⁻ u, ENNReal.ofReal (a ^ 2) * F (e u) := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun u => ?_
    have heu : e u = a • u := rfl
    have hback : a⁻¹ • (a • u) = u := inv_smul_smul₀ ha.ne' u
    by_cases hu : u ∈ A
    · have hu' : a • u ∈ (fun y : Plane => a⁻¹ • y) ⁻¹' A := by
        rw [mem_preimage, hback]
        exact hu
      rw [indicator_of_mem hu, heu]
      simp only [F]
      rw [indicator_of_mem hu', ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h := heatKernel_sq_mul_smul ha.ne' (T / a ^ 2) u
      rw [show a ^ 2 * (T / a ^ 2) = T by field_simp] at h
      rw [h]
      field_simp
    · have hu' : a • u ∉ (fun y : Plane => a⁻¹ • y) ⁻¹' A := by
        rw [mem_preimage, hback]
        exact hu
      rw [indicator_of_notMem hu, heu]
      simp only [F]
      rw [indicator_of_notMem hu', mul_zero]
  rw [key, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_map_equiv F e |>.symm, hmap,
    lintegral_smul_measure, lintegral_indicator (hf hA), smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- The laws of ends under the change of units `a`. -/
theorem coreLaw_map {a : ℝ} (ha : 0 < a) (b : Bool) (T : ℝ) :
    (coreLaw b T).map (fun p : Plane × Plane => (a⁻¹ • p.1, a⁻¹ • p.2)) =
      coreLaw b (T / a ^ 2) := by
  have hm : Measurable fun p : Plane × Plane => (a⁻¹ • p.1, a⁻¹ • p.2) := by fun_prop
  cases b
  · simp only [coreLaw, Bool.false_eq_true, ↓reduceIte]
    rw [Measure.map_dirac' hm]
    simp
  · simp only [coreLaw, ↓reduceIte]
    unfold planeLaw
    rw [Measure.map_map hm (by fun_prop), ← map_smul_heat ha T,
      Measure.map_map (by fun_prop) (measurable_const_smul _)]
    congr 1
    funext y
    simp

/-- **The change of units `a`**, at every sample point. -/
theorem unit_change {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ} (hT : 0 < T) {a : ℝ}
    (ha : 0 < a) (b : Bool) :
    ∃ ξ' : NoiseSpace ⊤ → Ω → ℝ, IsRegularWhiteNoise ⊤ ξ' P ∧ ∀ ω,
      mass η d v ξ (Icc 0 T) 0 T (Kernel.const Ω (coreLaw b T)) ω =
        mass η (d / a) v ξ' (Icc 0 (T / a ^ 2)) 0 (T / a ^ 2)
          (Kernel.const Ω (coreLaw b (T / a ^ 2))) ω := by
  have := isProbabilityMeasure_coreLaw b hT
  have htop : (⊤ : ℝ≥0∞) / ENNReal.ofReal a = ⊤ := ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
  have hm := (spaceTimeMaps ⊤ (by simp)).2.2 a ha
  have hM := (massTransform η d v ⊤ hd hv (by simp) Ω P ξ hξ.toIsWhiteNoise.measurable_uncurry
    (Icc 0 T) measurableSet_Icc (Metric.isBounded_Icc 0 T) 0 T hT (Kernel.const Ω (coreLaw b T))
    inferInstance 1 measurable_const).2.2 a ha
  have hW := mapNoise_isWhiteNoise ⊤ (⊤ / ENNReal.ofReal a) (spaceTimeUnitChange a) (a⁻¹ ^ 2)
    hm.1 (by positivity) hm.2 Ω P ξ hξ.toIsWhiteNoise
  rw [htop] at hM hW
  refine ⟨_, hW.2.1 hξ, fun ω => ?_⟩
  have h := hM.1
  rw [Kernel.map_const _ (by fun_prop), coreLaw_map ha, Pi.one_comp, Units.preimage_sq_mul_Icc ha,
    zero_div] at h
  rw [mass_eq_pathMass, mass_eq_pathMass, h]

/-- `ε / (ε e^{2π/v}) = e^{-2π/v}`. -/
theorem div_unit_eq_starCutoff {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    ε / (ε * Real.exp (2 * Real.pi / v)) = Strong.starCutoff v := by
  rw [Strong.starCutoff, div_mul_eq_div_div, div_self hε.ne', one_div, Real.exp_neg]

/-- **Step 1 of the proof of Theorem 6.3**: each of the three variables with smoothing length
`ε` is, at every sample point, the gain `G^{[0,S]}_{0,S}[μ]` of the equation in units of
`R_* = ε e^{2π/v}`, for a regular white noise on the plane, with `S = T/(ε e^{2π/v})²` and
`μ = coreLaw b S`. -/
theorem variable_eq_gainOf {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {ε : ℝ} (hε : 0 < ε) (hv : 0 < v) {T : ℝ} (hT : 0 < T)
    (i : Fin 3) :
    ∃ (ξ' : NoiseSpace ⊤ → Ω → ℝ) (b : Bool), IsRegularWhiteNoise ⊤ ξ' P ∧ ∀ ω,
      freeEnergyVariable i η ε v ξ T ω =
        gainOf η (Strong.starCutoff v) v ξ' (Icc 0 (T / (ε * Real.exp (2 * Real.pi / v)) ^ 2)) 0
          (T / (ε * Real.exp (2 * Real.pi / v)) ^ 2)
          (coreLaw b (T / (ε * Real.exp (2 * Real.pi / v)) ^ 2)) ω := by
  have ha : 0 < ε * Real.exp (2 * Real.pi / v) := mul_pos hε (Real.exp_pos _)
  have hbase : ∃ (ξ₁ : NoiseSpace ⊤ → Ω → ℝ) (b : Bool), IsRegularWhiteNoise ⊤ ξ₁ P ∧ ∀ ω,
      freeEnergyVariable i η ε v ξ T ω = gainOf η ε v ξ₁ (Icc 0 T) 0 T (coreLaw b T) ω := by
    fin_cases i
    · exact ⟨ξ, false, hξ, fun ω => pointToPoint_eq_gainOf ξ hT ω⟩
    · exact ⟨ξ, true, hξ, fun ω => pointToPlane_eq_gainOf ξ T ω⟩
    · obtain ⟨ξ₁, h₁, hm⟩ := flat_reverse (η := η) hξ hε hv.le hT
      refine ⟨ξ₁, true, h₁, fun ω => ?_⟩
      change flatToPoint η ε v ξ T ω = _
      rw [flatToPoint_eq_gainOf, gainOf, gainOf, hm]
      rfl
  obtain ⟨ξ₁, b, h₁, he⟩ := hbase
  obtain ⟨ξ₂, h₂, hm⟩ := unit_change (η := η) h₁ hε hv.le hT ha b
  refine ⟨ξ₂, b, h₂, fun ω => ?_⟩
  rw [he, gainOf, gainOf, hm, div_unit_eq_starCutoff hε]

end KPZ.SHF.MollifiedEnds
