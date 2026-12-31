module

public import KPZ.Proofs.Sec06.Expansion.CenteredTests
import Mathlib.MeasureTheory.Integral.Prod

/-! A bounded coordinate weight can consume only the centred coordinates
which it uses. This is the counting step of Step 5 of the proof of Theorem 6.4. -/

open MeasureTheory Set

namespace KPZ.Expansion

/-- An injective coordinate selection of a product probability measure
has the corresponding product law. -/
public theorem product_coordinate_marginal {I J E : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace E] (ν : J → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (e : I ↪ J) :
    (Measure.pi ν).map (fun X => X ∘ e) = Measure.pi (fun i => ν (e i)) := by
  classical
  have he : Measurable (fun X : J → E => X ∘ e) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  refine (Measure.pi_eq (fun S hS => ?_)).symm
  let R (j : J) : Set E := if hj : ∃ i, e i = j then S (Classical.choose hj) else univ
  have hR (i : I) : R (e i) = S i := by
    let hi : ∃ k, e k = e i := ⟨i,rfl⟩
    change (if hj : ∃ k, e k = e i then S (Classical.choose hj) else univ) = _
    rw [dite_eq_left hi,e.injective (Classical.choose_spec hi)]
  have he' : (fun X : J → E => X ∘ e) ⁻¹' univ.pi S = univ.pi R := by
    ext X
    simp only [mem_preimage,mem_univ_pi,Function.comp_apply]
    constructor
    · intro h j
      by_cases hj : ∃ i, e i = j
      · rw [← Classical.choose_spec hj,hR]
        exact h _
      · simp only [R,dite_eq_right hj,mem_univ]
    · intro h i
      exact hR i ▸ h (e i)
  rw [Measure.map_apply he (MeasurableSet.univ_pi hS),he',Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e))
    (f := fun j => ν j (R j))]
  · rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => congrArg (ν (e i)) (hR i)
  · intro j _ hj
    have hj' : ¬∃ i, e i = j := by
      simpa only [Finset.mem_map,Finset.mem_univ,true_and] using hj
    simp only [R,dite_eq_right hj',measure_univ]

private theorem split_coordinate_measure {I E : Type*} [Fintype I] [MeasurableSpace E]
    (ν : I → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (S : Finset I) [DecidablePred (· ∈ S)] :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => E) (· ∈ S)).symm
      ((Measure.pi (fun i : {i // i ∈ S} => ν i)).prod
        (Measure.pi (fun i : {i // i ∉ S} => ν i))) (Measure.pi ν) := by
  convert (measurePreserving_piEquivPiSubtypeProd ν (· ∈ S)).symm
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => E) (· ∈ S)) using 1
  congr 2; apply Subsingleton.elim

/-- Splitting a product over a set of fixed coordinates identifies the
conditional integral with a product law having Dirac masses there. -/
private theorem conditional_integral {I E : Type*} [Fintype I]
    [MeasurableSpace E] (ν : I → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (S : Finset I) [DecidablePred (· ∈ S)] (x : {i // i ∈ S} → E) {f : (I → E) → ℝ}
    (hf : Measurable f) :
    (∫ y : ({i // i ∉ S} → E), f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ => E)
      (· ∈ S)).symm (x,y)) ∂Measure.pi (fun i : {i // i ∉ S} => ν i)) =
    ∫ X, f X ∂Measure.pi (fun i => if h : i ∈ S then Measure.dirac (x ⟨i,h⟩) else ν i) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => E) (· ∈ S)
  let κ (i : I) := if h : i ∈ S then Measure.dirac (x ⟨i,h⟩) else ν i
  have hk (i : I) : IsProbabilityMeasure (κ i) := by
    dsimp only [κ]
    split <;> infer_instance
  have he := split_coordinate_measure κ S
  have hr : (fun i : {i // i ∉ S} => κ i) = fun i : {i // i ∉ S} => ν i := by
    funext i
    exact dite_eq_right i.property
  have hl : (Measure.pi fun i : {i // i ∈ S} => κ i) = Measure.dirac x := by
    refine Measure.pi_eq fun U hU => ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hU)]
    by_cases h : x ∈ univ.pi U
    · rw [indicator_of_mem h]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      rw [show κ i.val = Measure.dirac (x i) from dite_eq_left i.property,
        Measure.dirac_apply' _ (hU i),indicator_of_mem (mem_univ_pi.mp h i)]
      rfl
    · rw [indicator_of_notMem h]
      obtain ⟨i,hi⟩ := not_forall.mp (fun h' => h (mem_univ_pi.mpr h'))
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [show κ i.val = Measure.dirac (x i) from dite_eq_left i.property,
        Measure.dirac_apply' _ (hU i),indicator_of_notMem hi]
  rw [← he.integral_comp',hl,hr,Measure.dirac_prod]
  exact (integral_map (show Measurable (Prod.mk x : ({i // i ∉ S} → E) → _) from
    measurable_const.prodMk measurable_id).aemeasurable
    (hf.comp e.symm.measurable).aestronglyMeasurable).symm

/-- If all conditional averages over the complement of `S` vanish, a
weight determined by `S` preserves vanishing. -/
public theorem weighted_coordinate_integral_zero {I E : Type*} [Fintype I] [MeasurableSpace E]
    (ν : I → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (S : Finset I)
    [DecidablePred (· ∈ S)] (f g : (I → E) → ℝ)
    (hf : Measurable f) (hg : Measurable g) {F G : ℝ} (hF : ∀ X, |f X| ≤ F)
    (hG : ∀ X, |g X| ≤ G) (hGdep : ∀ X Y : I → E, (∀ i ∈ S, X i = Y i) → g X = g Y)
    (hzero : ∀ x : {i // i ∈ S} → E,
      ∫ X, f X ∂Measure.pi (fun i => if h : i ∈ S then Measure.dirac (x ⟨i,h⟩) else ν i) = 0) :
    ∫ X, g X * f X ∂Measure.pi ν = 0 := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => E) (· ∈ S)
  have he := split_coordinate_measure ν S
  let P := Measure.pi (fun i : {i // i ∈ S} => ν i)
  let Q := Measure.pi (fun i : {i // i ∉ S} => ν i)
  let H (p : ({i // i ∈ S} → E) × ({i // i ∉ S} → E)) :=
    g (e.symm p)*f (e.symm p)
  have hH : Integrable H (P.prod Q) := Integrable.of_bound
    ((hg.mul hf).comp e.symm.measurable).aestronglyMeasurable (G*F)
    (ae_of_all _ fun p => by
      change ‖g (e.symm p)*f (e.symm p)‖ ≤ G*F
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hG _) (hF _) (abs_nonneg _) ((abs_nonneg (g (e.symm p))).trans (hG _)))
  rw [← he.integral_comp']
  change (∫ p, H p ∂P.prod Q) = 0
  rw [integral_prod H hH]
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun x => ?_
  by_cases hy : Nonempty ({i // i ∉ S} → E)
  · let y₀ := Classical.choice hy
    have heq (y : {i // i ∉ S} → E) : g (e.symm (x,y)) = g (e.symm (x,y₀)) := by
      apply hGdep
      intro i hi
      simp [e,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd_symm_apply,hi]
    change (∫ y, g (e.symm (x,y))*f (e.symm (x,y)) ∂Q) = 0
    simp_rw [heq]
    rw [integral_const_mul]
    have h := (conditional_integral ν S x hf).trans (hzero x)
    change (∫ y, f (e.symm (x,y)) ∂Q) = 0 at h
    rw [h,mul_zero]
  · have : IsEmpty ({i // i ∉ S} → E) := not_nonempty_iff.mp hy
    exact integral_of_isEmpty

/-- The order loss is the number of coordinates in the weight support
that belong to the selected tuple. -/
public theorem CenteredOrder.weighted_comp {I J E : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace E] {μ : J → Measure E} {q : ℕ} (e : I ↪ J) (L : Finset J)
    [DecidablePred (· ∈ Set.range e)] {f : (I → E) → ℝ} {g : (J → E) → ℝ}
    (hf : CenteredOrder (fun i => μ (e i)) q f) (hfm : Measurable f) (hgm : Measurable g)
    {F G : ℝ} (hF : ∀ X, |f X| ≤ F) (hG : ∀ X, |g X| ≤ G)
    (hdep : ∀ X Y : J → E, (∀ i ∈ L, X i = Y i) → g X = g Y) :
    CenteredOrder μ (q - (L.filter (· ∈ Set.range e)).card) (fun X => g X * f (X ∘ e)) := by
  classical
  intro S hS ν hν he
  let D := S ∪ L
  let U := Finset.univ.filter (fun i : I => e i ∈ D)
  have hc : U.card ≤ S.card + (L.filter (· ∈ Set.range e)).card := by
    refine (Finset.card_le_card_of_injOn e
      (t := S ∪ L.filter (· ∈ Set.range e)) ?_ e.injective.injOn).trans
      (Finset.card_union_le _ _)
    intro i hi
    have hm : e i ∈ S ∪ L := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hm).imp id
      (fun h => Finset.mem_filter.mpr ⟨h,⟨i,rfl⟩⟩))
  have hU : U.card < q := by omega
  have heₘ : Measurable (fun X : J → E => X ∘ e) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  apply weighted_coordinate_integral_zero ν D (fun X => f (X ∘ e)) g
    (hfm.comp heₘ) hgm (fun X => hF (X ∘ e)) hG
    (fun X Y h => hdep X Y fun i hi => h i (Finset.mem_union_right S hi))
  intro x
  let ρ (i : J) := if h : i ∈ D then Measure.dirac (x ⟨i,h⟩) else ν i
  have hρ (i : J) : IsProbabilityMeasure (ρ i) := by
    dsimp only [ρ]
    split <;> infer_instance
  change (∫ X, f (X ∘ e) ∂Measure.pi ρ) = 0
  rw [← integral_map heₘ.aemeasurable hfm.aestronglyMeasurable,product_coordinate_marginal ρ e]
  refine hf U hU _ fun i hi => ?_
  have hiD : e i ∉ D := fun h =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact (dite_eq_right hiD).trans (he (e i) fun h => hiD (Finset.mem_union_left L h))

end KPZ.Expansion
