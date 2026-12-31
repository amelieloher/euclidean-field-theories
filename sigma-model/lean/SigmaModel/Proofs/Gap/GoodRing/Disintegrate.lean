module

public import SigmaModel.Proofs.Gap.GoodRing.SideRatio

/-!
# Disintegration of a prescribed law over an outer set

For `GapGoodRing` (P2:L5991–5999): under a prescription inside `U`, the coordinates on a
disjoint set `A` have the conditional density given `U`, averaged over the law of `U`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapGoodRing

open Gap GapBadSide

variable {X : Type*} [MeasurableSpace X] {v : VertexLaw X} {C c : ℝ}

variable (v) in
/-- The conditional density given `U` on `A`, as an extended number. -/
noncomputable def condE (A U : v.Sites) (z : v.Array) : ℝ≥0∞ :=
  lmass v (A ∪ U) z / lmass v U z

variable (v) in
theorem measurable_condE (A U : v.Sites) : Measurable (condE v A U) :=
  (measurable_lmass v _).div (measurable_lmass v _)

variable (v) in
theorem condE_congr {A U : v.Sites} {z z' : v.Array} (h : ∀ x ∈ A ∪ U, z x = z' x) :
    condE v A U z = condE v A U z' := by
  rw [condE, condE, lmass_congr v h,
    lmass_congr v (S := U) fun x hx => h x (Finset.mem_union_right _ hx)]

theorem ofReal_conditionalDensity (h : v.increments C c) (A U : v.Sites) (z : v.Array) :
    ENNReal.ofReal (v.conditionalDensity A U z) = condE v A U z := by
  rw [VertexLaw.conditionalDensity, ENNReal.ofReal_div_of_pos (mass_pos h _ z),
    ofReal_mass h, ofReal_mass h, condE]

theorem isProbabilityMeasure_given (h : v.increments C c) (P : v.Sites) (q : v.Array) :
    IsProbabilityMeasure (v.given P q) := by
  constructor
  have h1 := lintegral_given v (Finset.Subset.refl P) q (g := fun _ => 1) measurable_const
    (fun _ _ _ => rfl)
  have h2 : ∀ z, lmass v P (probPatch P q z) = lmass v P q := fun z =>
    lmass_congr v fun x hx => by simp [probPatch, hx]
  simp only [lintegral_one, mul_one] at h1
  rw [h1]
  simp_rw [h2]
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.inv_mul_cancel (lmass_regular h P q).1 (lmass_regular h P q).2

/-- Conditioning on `U` inside a prescribed law whose prescription lies in `U`. -/
theorem lintegral_given_eq_condE (h : v.increments C c) {A U P : v.Sites}
    (hAU : Disjoint A U) (hPU : P ⊆ U) (q : v.Array) {F : v.Array → ℝ≥0∞}
    (hF : Measurable F)
    (hdep : ∀ a b : v.Array, (∀ x ∈ A ∪ U, a x = b x) → F a = F b) :
    ∫⁻ z, F z ∂v.given P q =
      ∫⁻ w, ∫⁻ y, F (probPatch A y w) * condE v A U (probPatch A y w) ∂prodBase v
        ∂v.given P q := by
  set H : v.Array → ℝ≥0∞ := fun w =>
    ∫⁻ y, F (probPatch A y w) * condE v A U (probPatch A y w) ∂prodBase v with hH
  have hFc : Measurable fun z => F z * condE v A U z := hF.mul (measurable_condE v A U)
  have hHm : Measurable H :=
    (hFc.comp (Prescribed.measurable_patch A)).lintegral_prod_left'
  have hHdep : ∀ a b : v.Array, (∀ x ∈ U, a x = b x) → H a = H b := by
    intro a b hab
    refine lintegral_congr fun y => ?_
    have : ∀ x ∈ A ∪ U, probPatch A y a x = probPatch A y b x := by
      intro x hx
      by_cases hxA : x ∈ A
      · simp [probPatch, hxA]
      · simp [probPatch, hxA, hab x ((Finset.mem_union.1 hx).resolve_left hxA)]
    rw [hdep _ _ this, condE_congr v this]
  have hPS : P ⊆ A ∪ U := hPU.trans Finset.subset_union_right
  rw [lintegral_given v hPS q hF hdep, lintegral_given v hPU q hHm hHdep]
  congr 1
  have hΦ : Measurable fun z =>
      lmass v (A ∪ U) (probPatch P q z) * F (probPatch P q z) :=
    ((measurable_lmass v _).mul hF).comp (Prescribed.measurable_patch_right P q)
  have hΦ2 : Measurable fun p : v.Array × v.Array =>
      lmass v (A ∪ U) (probPatch P q (probPatch A p.1 p.2)) *
        F (probPatch P q (probPatch A p.1 p.2)) :=
    hΦ.comp (Prescribed.measurable_patch A)
  rw [lintegral_probPatch (fun _ => v.base) A hΦ, lintegral_lintegral_swap hΦ2.aemeasurable]
  refine lintegral_congr fun b => ?_
  have hcomm : ∀ a : v.Array,
      probPatch P q (probPatch A a b) = probPatch A a (probPatch P q b) := by
    intro a
    funext x
    by_cases hxP : x ∈ P
    · simp [probPatch, hxP, Finset.disjoint_right.1 hAU (hPU hxP)]
    · simp [probPatch, hxP]
  simp_rw [hcomm]
  set w := probPatch P q b
  have hpt : ∀ a : v.Array,
      lmass v (A ∪ U) (probPatch A a w) * F (probPatch A a w) =
        lmass v U w * (F (probPatch A a w) * condE v A U (probPatch A a w)) := by
    intro a
    have hU : lmass v U (probPatch A a w) = lmass v U w :=
      lmass_congr v fun x hx => by simp [probPatch, Finset.disjoint_right.1 hAU hx]
    rw [condE, hU, mul_left_comm,
      ENNReal.mul_div_cancel (lmass_regular h U w).1 (lmass_regular h U w).2, mul_comm]
  simp_rw [hpt]
  exact lintegral_const_mul _ (hFc.comp
    ((Prescribed.measurable_patch A).comp measurable_prodMk_right))

/-- The density on `A` is the average of the conditional density over the law of `U`. -/
theorem density_eq_lintegral_condE (h : v.increments C c) {A U : v.Sites}
    (hAU : Disjoint A U) (y : v.Array) :
    lmass v A y / lmass v ∅ y = ∫⁻ w, condE v A U (probPatch A y w) ∂v.law := by
  have hm : Measurable fun w => condE v A U (probPatch A y w) :=
    (measurable_condE v A U).comp (Prescribed.measurable_patch_right A y)
  rw [lintegral_law v (S := U) y hm fun a b hab => condE_congr v fun x hx => by
    by_cases hxA : x ∈ A
    · simp [probPatch, hxA]
    · simp [probPatch, hxA, hab x ((Finset.mem_union.1 hx).resolve_left hxA)]]
  have hpt : ∀ z : v.Array, lmass v U z * condE v A U (probPatch A y z) =
      lmass v (A ∪ U) (probPatch A y z) := by
    intro z
    have hU : lmass v U (probPatch A y z) = lmass v U z :=
      lmass_congr v fun x hx => by simp [probPatch, Finset.disjoint_right.1 hAU hx]
    rw [condE, hU, ENNReal.mul_div_cancel (lmass_regular h U z).1 (lmass_regular h U z).2]
  simp_rw [hpt]
  rw [← lmass_eq_lintegral v Finset.subset_union_left y, div_eq_mul_inv, mul_comm]

end SigmaModel.GapGoodRing
