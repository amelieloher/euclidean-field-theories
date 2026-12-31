module

public import SigmaModel.Defs.Gap.Annulus
public import SigmaModel.Proofs.Gap.GoodRing.Mass

/-!
# The side ratio is the density of the joint law against the product of marginals

For disjoint `Y` and `U` the ratio of `VertexLaw.sideRatio` changes the law of two
independent samples, one read on `Y` and one on `U`, into the joint law on `Y ∪ U`
(GapBadSide, P2:L5982–5986).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapBadSide

open Gap

variable {X : Type*} [MeasurableSpace X] {v : VertexLaw X} {C c : ℝ}

variable (v) in
theorem measurable_mass (S : v.Sites) : Measurable (v.mass S) := by
  have h : v.mass S = fun q => (lmass v S q).toReal := funext (mass_eq_toReal v S)
  rw [h]
  exact (measurable_lmass v S).ennreal_toReal

variable (v) in
theorem mass_congr {S : v.Sites} {q q' : v.Array} (h : ∀ x ∈ S, q x = q' x) :
    v.mass S q = v.mass S q' := by
  rw [mass_eq_toReal, mass_eq_toReal, lmass_congr v h]

variable (v) in
theorem measurable_sideRatio (Y U : v.Sites) : Measurable (v.sideRatio Y U) := by
  unfold VertexLaw.sideRatio VertexLaw.conditionalDensity VertexLaw.density
  exact ((measurable_mass v _).div (measurable_mass v _)).div
    ((measurable_mass v _).div (measurable_mass v _))

variable (v) in
theorem sideRatio_congr {Y U : v.Sites} {q q' : v.Array} (h : ∀ x ∈ Y ∪ U, q x = q' x) :
    v.sideRatio Y U q = v.sideRatio Y U q' := by
  unfold VertexLaw.sideRatio VertexLaw.conditionalDensity VertexLaw.density
  rw [mass_congr v h, mass_congr v (S := U) (fun x hx => h x (Finset.mem_union_right _ hx)),
    mass_congr v (S := Y) (fun x hx => h x (Finset.mem_union_left _ hx)),
    mass_congr v (S := ∅) (q := q) (q' := q') (by simp)]

theorem sideRatio_pos (h : v.increments C c) (Y U : v.Sites) (q : v.Array) :
    0 < v.sideRatio Y U q :=
  div_pos (div_pos (mass_pos h _ q) (mass_pos h _ q))
    (div_pos (mass_pos h _ q) (mass_pos h _ q))

theorem ofReal_sideRatio (h : v.increments C c) (Y U : v.Sites) (q : v.Array) :
    ENNReal.ofReal (v.sideRatio Y U q) =
      lmass v (Y ∪ U) q / lmass v U q / (lmass v Y q / lmass v ∅ q) := by
  unfold VertexLaw.sideRatio VertexLaw.conditionalDensity VertexLaw.density
  rw [ENNReal.ofReal_div_of_pos (div_pos (mass_pos h _ q) (mass_pos h _ q)),
    ENNReal.ofReal_div_of_pos (mass_pos h _ q), ENNReal.ofReal_div_of_pos (mass_pos h _ q)]
  simp only [ofReal_mass h]

private theorem cancel_masses {a b y e f : ℝ≥0∞} (hb : b ≠ 0) (hb' : b ≠ ∞)
    (he : e ≠ 0) (he' : e ≠ ∞) :
    b * (f * (a / b / (y / e))) = e * (y⁻¹ * (a * f)) := by
  have h1 : (y / e)⁻¹ = y⁻¹ * e := by
    rw [ENNReal.inv_div (Or.inl he') (Or.inl he), div_eq_mul_inv, mul_comm]
  rw [div_eq_mul_inv (a / b), h1]
  calc b * (f * (a / b * (y⁻¹ * e))) = (b * (a / b)) * (f * (y⁻¹ * e)) := by ring
    _ = e * (y⁻¹ * (a * f)) := by
        rw [ENNReal.mul_div_cancel hb hb']; ring

/-- The joint law on `Y ∪ U` as two independent samples weighted by the side ratio. -/
theorem lintegral_law_eq_sideRatio (h : v.increments C c) {Y U : v.Sites}
    (hYU : Disjoint Y U) {F : v.Array → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ a b : v.Array, (∀ x ∈ Y ∪ U, a x = b x) → F a = F b) :
    ∫⁻ z, F z ∂v.law =
      ∫⁻ a, ∫⁻ b, F (probPatch Y a b) *
        ENNReal.ofReal (v.sideRatio Y U (probPatch Y a b)) ∂v.law ∂v.law := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨q⟩ : Nonempty v.Array := inferInstance
  have hH : Measurable fun z => F z * ENNReal.ofReal (v.sideRatio Y U z) :=
    hF.mul (ENNReal.measurable_ofReal.comp (measurable_sideRatio v Y U))
  have hHdep : ∀ a b : v.Array, (∀ x ∈ Y ∪ U, a x = b x) →
      F a * ENNReal.ofReal (v.sideRatio Y U a) =
        F b * ENNReal.ofReal (v.sideRatio Y U b) := fun a b hab => by
    rw [hdep a b hab, sideRatio_congr v hab]
  have hU : ∀ a b : v.Array, ∀ x ∈ U, probPatch Y a b x = b x :=
    fun a b x hx => by simp [probPatch, Finset.disjoint_right.1 hYU hx]
  have hY : ∀ a b : v.Array, ∀ x ∈ Y, probPatch Y a b x = a x :=
    fun a b x hx => by simp [probPatch, hx]
  set K : v.Array → ℝ≥0∞ := fun a =>
    (lmass v Y a)⁻¹ * ∫⁻ b, lmass v (Y ∪ U) (probPatch Y a b) * F (probPatch Y a b)
      ∂prodBase v with hK
  have hpair : Measurable fun p : v.Array × v.Array =>
      lmass v (Y ∪ U) (probPatch Y p.1 p.2) * F (probPatch Y p.1 p.2) :=
    ((measurable_lmass v _).comp (Prescribed.measurable_patch Y)).mul
      (hF.comp (Prescribed.measurable_patch Y))
  have hKm : Measurable K := (measurable_lmass v Y).inv.mul hpair.lintegral_prod_right'
  have inner : ∀ a, ∫⁻ b, F (probPatch Y a b) *
      ENNReal.ofReal (v.sideRatio Y U (probPatch Y a b)) ∂v.law = K a := by
    intro a
    have hgm : Measurable fun b => F (probPatch Y a b) *
        ENNReal.ofReal (v.sideRatio Y U (probPatch Y a b)) :=
      hH.comp (Prescribed.measurable_patch_right Y a)
    rw [lintegral_law v (S := U) q hgm (fun b b' hbb' => hHdep _ _ fun x hx => by
      by_cases hxY : x ∈ Y
      · rw [hY a b x hxY, hY a b' x hxY]
      · have hxU := (Finset.mem_union.1 hx).resolve_left hxY
        rw [hU a b x hxU, hU a b' x hxU, hbb' x hxU])]
    have hpt : ∀ b, lmass v U b * (F (probPatch Y a b) *
          ENNReal.ofReal (v.sideRatio Y U (probPatch Y a b))) =
        lmass v ∅ q * ((lmass v Y a)⁻¹ *
          (lmass v (Y ∪ U) (probPatch Y a b) * F (probPatch Y a b))) := by
      intro b
      rw [ofReal_sideRatio h, lmass_congr v (hU a b), lmass_congr v (hY a b),
        lmass_congr v (S := ∅) (q := probPatch Y a b) (q' := q) (by simp)]
      exact cancel_masses (lmass_regular h U b).1 (lmass_regular h U b).2
        (lmass_regular h ∅ q).1 (lmass_regular h ∅ q).2
    have hm : Measurable fun b =>
        lmass v (Y ∪ U) (probPatch Y a b) * F (probPatch Y a b) :=
      hpair.comp measurable_prodMk_left
    simp_rw [hpt]
    rw [lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm, ← mul_assoc,
      ENNReal.inv_mul_cancel (lmass_regular h ∅ q).1 (lmass_regular h ∅ q).2, one_mul]
  simp_rw [inner]
  have hKdep : ∀ a a' : v.Array, (∀ x ∈ Y, a x = a' x) → K a = K a' := by
    intro a a' haa'
    simp only [hK]
    rw [lmass_congr v haa', Prescribed.patch_eq_of_agree Y haa']
  rw [lintegral_law v (S := Y ∪ U) q hF hdep, lintegral_law v (S := Y) q hKm hKdep,
    lintegral_probPatch (fun _ => v.base) Y
      (F := fun z => lmass v (Y ∪ U) z * F z) ((measurable_lmass v _).mul hF)]
  congr 1
  refine lintegral_congr fun a => ?_
  simp only [hK]
  rw [← mul_assoc,
    ENNReal.mul_inv_cancel (lmass_regular h Y a).1 (lmass_regular h Y a).2, one_mul]

end SigmaModel.GapBadSide
