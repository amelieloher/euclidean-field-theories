module

public import KPZ.Statements.Foundations.FlowLaw
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Weight
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KPZ.Proofs.Common.CellDilation
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction

/-!
# Transport of the Cole–Hopf flow

The bridge averages in (8.3) are carried by the
mass and isometry transformations. The planar integral in (8.4)
uses the affine isometry or dilation as a change of
variables. In the new units (the proof of Proposition 7.6), the factor from the heat
kernel cancels the Jacobian. The fixed-point versions in `FlowBasic` give
the identities on a countable dense set, simultaneously for periodic starts.
-/

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Foundations

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}
variable {P : Measure Ω} {s t : ℝ}

private theorem kernel_shift_time (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (hst : s < t) (b : ℝ) (x y : Plane) (ω : Ω) :
    transitionKernel η d v (mapNoise (l' := l) (spaceTimeShift l b 0) 1 ξ)
        (Icc (s + b) (t + b)) (s + b) (t + b) x y ω =
      transitionKernel η d v ξ (Icc s t) s t x y ω := by
  have hm := congrFun ((massTransform η d v l hd hv hl Ω 0 ξ hξ (Icc s t)
    measurableSet_Icc (Metric.isBounded_Icc s t) s t hst (Kernel.const Ω (Measure.dirac (x, y)))
    inferInstance 1 measurable_const).1 b 0 0).1 ω
  have hzero : (⟨fun r : ℝ => (0 : Plane) + r • (0 : Plane), by fun_prop⟩ : Path) = 0 := by
    ext r
    simp
  have hI : (fun r : ℝ => r - b) ⁻¹' Icc s t = Icc (s + b) (t + b) := by
    ext r
    simp only [mem_preimage, mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add]
  have hmap : (fun p : Plane × Plane => p) = id := rfl
  simp only [hzero, ContinuousMap.coe_zero, Pi.zero_apply, add_zero, Prod.mk.eta, hmap,
    Kernel.map_id, Pi.one_def, Function.comp_apply, hI, pathMass, Kernel.const_apply,
    lintegral_dirac, one_mul, inter_self] at hm
  simpa only [transitionKernel, add_sub_add_right_eq_sub, inter_self] using
    congrArg (fun m => ENNReal.ofReal (heatKernel (t - s) (y - x)) * m) hm

private theorem heatKernel_unit_change {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (z : Plane) :
    heatKernel (τ / a ^ 2) (a⁻¹ • z) = a ^ 2 * heatKernel τ z := by
  have harg : -‖a⁻¹ • z‖ ^ 2 / (2 * (τ / a ^ 2)) = -‖z‖ ^ 2 / (2 * τ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    field_simp
  have hcoef : (2 * Real.pi * (τ / a ^ 2))⁻¹ = a ^ 2 * (2 * Real.pi * τ)⁻¹ := by
    field_simp [Real.pi_ne_zero]
  rw [heatKernel, heatKernel, harg, hcoef, mul_assoc]

private theorem kernel_unit_change (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (hst : s < t) {a : ℝ} (ha : 0 < a)
    (x y : Plane) (ω : Ω) :
    transitionKernel η (d / a) v
        (mapNoise (l' := l / ENNReal.ofReal a) (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ)
        (Icc (s / a ^ 2) (t / a ^ 2)) (s / a ^ 2) (t / a ^ 2) (a⁻¹ • x) (a⁻¹ • y) ω =
      ENNReal.ofReal (a ^ 2) * transitionKernel η d v ξ (Icc s t) s t x y ω := by
  have hm := congrFun ((massTransform η d v l hd hv hl Ω 0 ξ hξ (Icc s t)
    measurableSet_Icc (Metric.isBounded_Icc s t) s t hst (Kernel.const Ω (Measure.dirac (x, y)))
    inferInstance 1 measurable_const).2.2 a ha).1 ω
  have hmap : Measurable (fun p : Plane × Plane => (a⁻¹ • p.1, a⁻¹ • p.2)) := by fun_prop
  have hI : (fun r : ℝ => a ^ 2 * r) ⁻¹' Icc s t = Icc (s / a ^ 2) (t / a ^ 2) := by
    ext r
    simp only [mem_preimage, mem_Icc, mul_comm (a ^ 2) r,
      div_le_iff₀ (pow_pos ha 2), le_div_iff₀ (pow_pos ha 2)]
  simp only [Kernel.map_const _ hmap, Measure.map_dirac' hmap, Pi.one_def, Function.comp_apply,
    hI, pathMass, Kernel.const_apply, lintegral_dirac, one_mul, inter_self] at hm
  rw [transitionKernel, transitionKernel, inter_self, inter_self, hm, ← sub_div, ← smul_sub,
    heatKernel_unit_change ha (sub_pos.mpr hst), ENNReal.ofReal_mul (sq_nonneg a), mul_assoc]

private theorem coleHopf_change_variables (E : Plane ≃ᵐ Plane) {c : ℝ≥0∞}
    (hc : c ≠ 0) (hct : c ≠ ⊤)
    (hm : (volume : Measure Plane).map E = c • volume)
    {f g : Plane → ℝ≥0∞} (heq : ∀ x, g (E x) = c * f x) :
    (∫⁻ x, g x) = ∫⁻ x, f x := by
  have he := lintegral_map_equiv (μ := volume) g E
  rw [hm, lintegral_smul_measure] at he
  simp only [heq, lintegral_const_mul' c f hct, smul_eq_mul] at he
  exact (ENNReal.mul_right_inj hc hct).mp he

private theorem flow_change_variables {l' : ℝ≥0∞} {ξ' : NoiseSpace l' → Ω → ℝ}
    {d' s' t' : ℝ} (hst : s < t) (hst' : s' < t')
    (E : Plane ≃ₜ Plane) {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤)
    (hm : (volume : Measure Plane).map E = c • volume)
    (hK : ∀ x y ω, transitionKernel η d' v ξ' (Icc s' t') s' t' (E x) (E y) ω =
      c * transitionKernel η d v ξ (Icc s t) s t x y ω)
    (h₀ : ∀ y, ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      flow η d v ξ s t h ω y = evolve η d v ξ s t h ω y)
    (h₁ : ∀ y, ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l' h →
      flow η d' v ξ' s' t' h ω y = evolve η d' v ξ' s' t' h ω y) :
    ∀ᵐ ω ∂P, ∀ h h' : Height, IsPeriodic l h → IsPeriodic l' h' →
      (∀ x, h' (E x) = h x) →
      ∀ y, flow η d' v ξ' s' t' h' ω (E y) = flow η d v ξ s t h ω y := by
  filter_upwards [ae_all_iff.2 (fun n : ℕ => h₀ (denseSeq Plane n)),
    ae_all_iff.2 (fun n : ℕ => h₁ (E (denseSeq Plane n)))] with ω he he'
  intro h h' hp hp' hmatch
  have hce := (flow η d' v ξ' s' t' h' ω).continuous.comp E.continuous
  apply congrFun (hce.ext_on (denseRange_denseSeq Plane) (flow η d v ξ s t h ω).continuous ?_)
  rintro y ⟨n, rfl⟩
  simp only [Function.comp_apply, he n h hp, he' n h' hp', evolve, ite_eq_left hst, ite_eq_left hst']
  congr 2
  apply coleHopf_change_variables E.toMeasurableEquiv hc hct hm
  intro x
  change transitionKernel η d' v ξ' (Icc s' t') s' t' (E x) (E (denseSeq Plane n)) ω *
    ENNReal.ofReal (Real.exp (h' (E x))) = _
  rw [hK, hmatch, mul_assoc]

private theorem periodic_comp_isometry (e : Plane ≃ᵃⁱ[ℝ] Plane)
    (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) {h : Height}
    (hh : IsPeriodic l h) : IsPeriodic l (fun x => h (e x)) := by
  intro b hb x
  have hb' : e (x + b) - e x ∈ lattice l := (he _ _).mp (by rwa [add_sub_cancel_left])
  simpa only [add_sub_cancel] using hh _ hb' (e x)

private theorem map_volume_affine_isometry (e : Plane ≃ᵃⁱ[ℝ] Plane) :
    (volume : Measure Plane).map e = volume := by
  have he : (e : Plane → Plane) = (fun z : Plane => z + e 0) ∘ e.linearIsometryEquiv := by
    funext x
    simpa only [Function.comp_apply, vadd_eq_add, add_zero] using e.map_vadd (0 : Plane) x
  rw [he, ← Measure.map_map (measurable_add_const _) e.linearIsometryEquiv.continuous.measurable,
    e.linearIsometryEquiv.measurePreserving.map_eq]
  exact (measurePreserving_add_right volume (e 0)).map_eq

private theorem periodic_comp_dilation {a : ℝ} (ha : 0 < a) {h : Height}
    (hh : IsPeriodic l h) : IsPeriodic (l / ENNReal.ofReal a) (fun x => h (a • x)) := by
  intro b hb x
  change h (a • (x + b)) = h (a • x)
  rw [smul_add]
  apply hh
  obtain ⟨m, hm⟩ := hb
  refine ⟨m, ?_⟩
  rw [← hm, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, smul_smul]
  field_simp

/-- The flow is covariant under time shifts, lattice-preserving affine isometries, and
parabolic changes of units. -/
public theorem flowTransform_of (h : FlowBasic.Stmt) : FlowTransform.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ s t hst
  rcases hst.eq_or_lt with rfl | hst
  · refine ⟨?_, ?_, ?_⟩
    · intro b
      exact Filter.Eventually.of_forall fun ω g _ => by rw
        [KPZ.Foundations.FlowProof.flow_diagonal, KPZ.Foundations.FlowProof.flow_diagonal]
    · intro e _
      exact Filter.Eventually.of_forall fun ω g _ => by rw
        [KPZ.Foundations.FlowProof.flow_diagonal, KPZ.Foundations.FlowProof.flow_diagonal]
    · intro a _
      exact Filter.Eventually.of_forall fun ω g _ => by rw
        [KPZ.Foundations.FlowProof.flow_diagonal, KPZ.Foundations.FlowProof.flow_diagonal]
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have he := (h η d v l hd hv hdl hlt Ω P ξ hξ s t hst.le).2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro b
    refine Filter.Eventually.of_forall fun ω g _ => ?_
    unfold flow
    congr 1
    funext y
    have hstb : s + b < t + b := add_lt_add_left hst b
    rw [evolve, evolve, ite_eq_left hst, ite_eq_left hstb]
    simp only [kernel_shift_time hd hv hl hξ.measurable_uncurry hst]
  · intro e hlat
    let S : ℝ × Plane → ℝ × Plane := fun p => (p.1, torusRep l (e p.2))
    let ξ' := mapNoise (l' := l) S 1 ξ
    have ⟨hS, hmap, hK⟩ := torusIsometry η d v l hd hv hdl hlt e hlat
    have hξ' : IsRegularWhiteNoise l ξ' P :=
      (mapNoise_isWhiteNoise l l S 1 hS one_ne_zero (by simpa using hmap)
        Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
    have he' := (h η d v l hd hv hdl hlt Ω P ξ' hξ' s t hst.le).2.2.2.1
    have hcov := flow_change_variables hst hst e.toHomeomorph one_ne_zero ENNReal.one_ne_top
      (by rw [one_smul]; exact map_volume_affine_isometry e)
      (by simpa only [one_mul, AffineIsometryEquiv.coe_toHomeomorph] using
        (hK Ω ξ hξ.measurable_uncurry (Icc s t) measurableSet_Icc
          (Metric.isBounded_Icc s t) s t hst)) he he'
    filter_upwards [hcov] with ω hω
    intro g hg
    apply ContinuousMap.ext
    simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, AffineIsometryEquiv.coe_toHomeomorph] using
      hω (g.comp ⟨e, e.continuous⟩) g (periodic_comp_isometry e hlat hg) hg
        (fun x => by simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          AffineIsometryEquiv.coe_toHomeomorph])
  · intro a ha
    let l' := l / ENNReal.ofReal a
    let ξ' := mapNoise (l' := l') (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
    have ha₂ : 0 < a ^ 2 := pow_pos ha 2
    have hla : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
    have hdl' : ENNReal.ofReal (d / a) ≤ l' := by
      rw [ENNReal.ofReal_div_of_pos ha]
      exact ENNReal.div_le_div_right hdl _
    have hlt' : l' < ⊤ := lt_top_iff_ne_top.mpr (ENNReal.div_ne_top hlt.ne hla)
    have hst' := div_lt_div_of_pos_right hst ha₂
    have ⟨hS, hmap⟩ := (spaceTimeMaps l hl).2.2 a ha
    have hξ' : IsRegularWhiteNoise l' ξ' P :=
      (mapNoise_isWhiteNoise l l' _ _ hS (pow_ne_zero _ (inv_ne_zero ha.ne')) hmap
        Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
    have he' := (h η (d / a) v l' (div_pos hd ha) hv hdl' hlt' Ω P ξ' hξ' _ _ hst'.le).2.2.2.1
    let E : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
    have hcov := flow_change_variables hst hst' E (ENNReal.ofReal_pos.2 ha₂).ne' ENNReal.ofReal_ne_top
      (KPZ.map_volume_dilation ha) (kernel_unit_change hd hv hl hξ.measurable_uncurry hst ha) he he'
    filter_upwards [hcov] with ω hω
    intro g hg
    let A : C(Plane, Plane) := ⟨fun x => a • x, by fun_prop⟩
    have hA (x : Plane) : A (E x) = x := by
      change a • a⁻¹ • x = x
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    have hcomp := hω g (g.comp A) hg (periodic_comp_dilation ha hg) (fun x => by
      change g (A (E x)) = g x
      rw [hA])
    apply ContinuousMap.ext
    intro y
    obtain ⟨x, rfl⟩ := E.surjective y
    change flow η (d / a) v ξ' (s / a ^ 2) (t / a ^ 2) (g.comp A) ω (E x) =
      flow η d v ξ s t g ω (A (E x))
    rw [hA, hcomp]

end KPZ.Foundations
