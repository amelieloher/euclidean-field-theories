module

public import SigmaModel.Statements.Gap.Density
public import SigmaModel.Proofs.Gap.ConditionalDensity.Product
public import SigmaModel.Proofs.Gap.ConditionalDensity.Oscillation

/-!
Proof of GapConditionalDensity, P2:L5778–5785. The one-site oscillation bounds the energy, so
all fibre integrals are positive; comparing the integrands of two fibres bounds the conditional
density, and product Fubini identifies it as the density of the marginal.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapConditionalDensity

open Gap

variable {X : Type*} [MeasurableSpace X] (v : VertexLaw X)

private theorem measurable_weight : Measurable v.weight :=
  (v.measurable_energy.neg.exp).ennreal_ofReal

private theorem energy_bounded {C : ℝ}
    (h : ∀ q x u, |v.energy (Function.update q x u) - v.energy q| ≤ C) :
    ∃ B : ℝ, ∀ q : v.Array, |v.energy q| ≤ B := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨q₀⟩ : Nonempty v.Array := inferInstance
  refine ⟨|v.energy q₀| + C * (Finset.univ : v.Sites).card, fun q => ?_⟩
  have h1 := abs_sub_le_card v.energy C h Finset.univ q q₀ (by simp)
  have h2 := abs_sub_abs_le_abs_sub (v.energy q) (v.energy q₀)
  linarith

variable {B : ℝ} (hB : ∀ q : v.Array, |v.energy q| ≤ B)

include hB

private theorem integrable_fibre (S : v.Sites) (q : v.Array) :
    Integrable (fun z => Real.exp (-v.energy (probPatch S q z)))
      (Measure.pi fun _ => v.base) := by
  refine Integrable.of_bound (C := Real.exp B) ?_ (ae_of_all _ fun z => ?_)
  · exact ((v.measurable_energy.comp (Prescribed.measurable_patch_right S q)).neg.exp
      ).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact (neg_le_abs _).trans (hB _)

private theorem mass_pos (S : v.Sites) (q : v.Array) : 0 < v.mass S q :=
  integral_exp_pos (integrable_fibre v hB S q)

private theorem ofReal_mass (S : v.Sites) (q : v.Array) :
    ENNReal.ofReal (v.mass S q) =
      ∫⁻ z, v.weight (probPatch S q z) ∂Measure.pi (fun _ => v.base) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_fibre v hB S q)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)

private theorem weight_bounds (q : v.Array) :
    ENNReal.ofReal (Real.exp (-B)) ≤ v.weight q ∧ v.weight q ≤ ENNReal.ofReal (Real.exp B) := by
  have h := abs_le.mp (hB q)
  constructor <;> refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_) <;>
    linarith [h.1, h.2]

omit hB in
private theorem isProbabilityMeasure_normalize {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (h : ν Set.univ ≠ 0 ∧ ν Set.univ ≠ ∞) : IsProbabilityMeasure (normalize ν) :=
  ⟨by rw [normalize, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h.1 h.2]⟩

private theorem law_prob : IsProbabilityMeasure v.law :=
  isProbabilityMeasure_normalize _ (Prescribed.withDensity_mass_regular _ v.weight _ _
    (ENNReal.ofReal_pos.mpr (Real.exp_pos (-B))) ENNReal.ofReal_lt_top (weight_bounds v hB))

private theorem given_prob (P : v.Sites) (q : v.Array) :
    IsProbabilityMeasure (v.given P q) := by
  have := isProbabilityMeasure_normalize _
    (Prescribed.weight_mass (fun _ : Site v.w v.w => v.base) v.weight _ _
      (ENNReal.ofReal_pos.mpr (Real.exp_pos (-B))) ENNReal.ofReal_lt_top
      (weight_bounds v hB) P q)
  rw [VertexLaw.given, probPrescribedLaw]
  infer_instance

private theorem mass_le {C : ℝ}
    (h : ∀ q x u, |v.energy (Function.update q x u) - v.energy q| ≤ C)
    (S T U : v.Sites) (q : v.Array) (hTU : ∀ x ∉ S, x ∈ T ↔ x ∈ U) :
    v.mass T q ≤ Real.exp (C * S.card) * v.mass U q := by
  rw [VertexLaw.mass, VertexLaw.mass, ← integral_const_mul]
  refine integral_mono (integrable_fibre v hB T q)
    ((integrable_fibre v hB U q).const_mul _) fun z => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := abs_sub_le_card v.energy C h S (probPatch T q z) (probPatch U q z)
    (fun x hx => by simp only [probPatch, hTU x hx])
  linarith [(abs_le.mp h1).1]

private theorem abs_log_density_le {C : ℝ}
    (h : ∀ q x u, |v.energy (Function.update q x u) - v.energy q| ≤ C)
    (S P : v.Sites) (q : v.Array) :
    |Real.log (v.conditionalDensity S P q)| ≤ C * S.card := by
  have h1 := mass_le v hB h S (S ∪ P) P q (fun x hx => by simp [hx])
  have h0 := mass_le v hB h S P (S ∪ P) q (fun x hx => by simp [hx])
  have p1 := mass_pos v hB (S ∪ P) q
  have p0 := mass_pos v hB P q
  have l1 := Real.log_le_log p1 h1
  have l0 := Real.log_le_log p0 h0
  rw [Real.log_mul (Real.exp_pos _).ne' p0.ne', Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' p1.ne', Real.log_exp] at l0
  rw [VertexLaw.conditionalDensity, Real.log_div p1.ne' p0.ne', abs_le]
  constructor <;> linarith

omit hB in
private theorem measurable_mass (S : v.Sites) : Measurable (v.mass S) := by
  have h : StronglyMeasurable fun p : v.Array × v.Array =>
      Real.exp (-v.energy (probPatch S p.1 p.2)) :=
    ((v.measurable_energy.comp (Prescribed.measurable_patch S)).neg.exp).stronglyMeasurable
  exact (h.integral_prod_right' (ν := Measure.pi fun _ => v.base)).measurable

private theorem marginal_given (S P : v.Sites) (hSP : Disjoint S P) (q : v.Array) :
    marginal (v.given P q) S =
      (Measure.pi fun _ : S => v.base).withDensity (fun z =>
        ENNReal.ofReal (v.conditionalDensity S P
          (fun x => if h : x ∈ S then z ⟨x, h⟩ else q x))) := by
  let π : Measure v.Array := Measure.pi fun _ => v.base
  let r : v.Array → (S → X) := fun q x => q x
  have hr : Measurable r := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  let ext : (S → X) → v.Array := fun z x => if h : x ∈ S then z ⟨x, h⟩ else q x
  have hext : Measurable ext := by
    refine measurable_pi_iff.mpr fun x => ?_
    by_cases hx : x ∈ S
    · simpa only [ext, dite_eq_left hx] using measurable_pi_apply (⟨x, hx⟩ : S)
    · simp only [ext, dite_eq_right hx, measurable_const]
  have hf : Measurable fun z => ENNReal.ofReal (v.conditionalDensity S P (ext z)) :=
    (((measurable_mass v (S ∪ P)).comp hext).div
      ((measurable_mass v P).comp hext)).ennreal_ofReal
  have hnot : ∀ x ∈ S, x ∉ P := fun x hx => Finset.disjoint_left.mp hSP hx
  have hrP : ∀ y, r (probPatch P q y) = r y := fun y => by
    funext x
    simp [r, probPatch, hnot x x.2]
  have hrS : ∀ x y : v.Array, r (probPatch S x y) = r x := fun x y => by
    funext i
    simp [r, probPatch]
  ext A hA
  let a : (S → X) → ℝ≥0∞ := A.indicator 1
  have ha : Measurable a := measurable_const.indicator hA
  let F : v.Array → ℝ≥0∞ := fun u => v.weight (probPatch P q u) * a (r u)
  have hF : Measurable F :=
    ((measurable_weight v).comp (Prescribed.measurable_patch_right P q)).mul (ha.comp hr)
  have hleft : marginal (v.given P q) S A = (ENNReal.ofReal (v.mass P q))⁻¹ * ∫⁻ u, F u ∂π := by
    rw [marginal, Measure.map_apply hr hA, ← lintegral_indicator_one (hr hA), VertexLaw.given,
      Prescribed.lintegral_law _ _ (measurable_weight v) P q
        (measurable_one.indicator (hr hA)), ← ofReal_mass v hB]
    congr 1
    refine lintegral_congr fun y => ?_
    change _ * a (r (probPatch P q y)) = _ * a (r y)
    rw [hrP]
  have hfibre : ∀ x, ENNReal.ofReal (v.conditionalDensity S P (ext (r x))) * a (r x) =
      (ENNReal.ofReal (v.mass P q))⁻¹ * ∫⁻ y, F (probPatch S x y) ∂π := by
    intro x
    have h0 : v.mass P (ext (r x)) = v.mass P q := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have : probPatch P (ext (r x)) y = probPatch P q y :=
        congrFun (Prescribed.patch_eq_of_agree P fun i hi => by
          have : i ∉ S := fun h => hnot i h hi
          simp [ext, this]) y
      simp only [this]
    have h1 : ∀ y, probPatch (S ∪ P) (ext (r x)) y = probPatch P q (probPatch S x y) := by
      intro y
      funext i
      by_cases hi : i ∈ S
      · simp [probPatch, ext, r, hi, hnot i hi]
      · by_cases hj : i ∈ P <;> simp [probPatch, ext, hi, hj]
    have h2 : (∫⁻ y, F (probPatch S x y) ∂π) =
        ENNReal.ofReal (v.mass (S ∪ P) (ext (r x))) * a (r x) := by
      have hm : Measurable fun y => v.weight (probPatch (S ∪ P) (ext (r x)) y) :=
        (measurable_weight v).comp (Prescribed.measurable_patch_right _ _)
      rw [ofReal_mass v hB, ← lintegral_mul_const _ hm]
      refine lintegral_congr fun y => ?_
      simp only [F, hrS, h1]
    rw [h2, VertexLaw.conditionalDensity, h0,
      ENNReal.ofReal_div_of_pos (mass_pos v hB P q), ENNReal.div_eq_inv_mul, mul_assoc]
  rw [hleft, withDensity_apply _ hA, ← lintegral_indicator hA]
  have hind : (A.indicator fun z => ENNReal.ofReal (v.conditionalDensity S P (ext z))) =
      fun z => ENNReal.ofReal (v.conditionalDensity S P (ext z)) * a z := by
    funext z
    by_cases hz : z ∈ A <;> simp [a, hz]
  change _ = ∫⁻ z, A.indicator (fun z => ENNReal.ofReal (v.conditionalDensity S P (ext z))) z
    ∂Measure.pi (fun _ : S => v.base)
  rw [hind, ← map_pi_restrict (fun _ : Site v.w v.w => v.base) S,
    lintegral_map (hf.fun_mul ha) hr]
  change _ = ∫⁻ x, ENNReal.ofReal (v.conditionalDensity S P (ext (r x))) * a (r x) ∂π
  have hFS : Measurable fun p : v.Array × v.Array => F (probPatch S p.1 p.2) :=
    hF.comp (Prescribed.measurable_patch S)
  simp only [hfibre]
  rw [lintegral_const_mul _ hFS.lintegral_prod_right', ← lintegral_prod _ hFS.aemeasurable,
    ← lintegral_map hF (Prescribed.measurable_patch S), map_prod_probPatch]

end SigmaModel.GapConditionalDensity

namespace SigmaModel

open Gap GapConditionalDensity

theorem GapConditionalDensity.proof : GapConditionalDensity.Stmt := by
  intro X _ v C c _ _ hinc
  obtain ⟨B, hB⟩ := energy_bounded v hinc.1
  refine ⟨fun S => ⟨measurable_mass v S, mass_pos v hB S⟩, law_prob v hB,
    fun S P hSP => ⟨(measurable_mass v (S ∪ P)).div (measurable_mass v P), fun q => ?_⟩⟩
  exact ⟨given_prob v hB P q, abs_log_density_le v hB hinc.1 S P,
    fun z => div_pos (mass_pos v hB (S ∪ P) z) (mass_pos v hB P z),
    marginal_given v hB S P hSP q⟩

end SigmaModel
