module

public import SigmaModel.Proofs.Exp.IntegralBase.MeasEnergy
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Measurability of marked and local factors, SelectionIntegralBase L1437–L1456. -/

public section

namespace SigmaModel.IntegralBase.MeasFields

open MeasureTheory
open scoped Matrix

variable {Ω 𝕜 : Type} [MeasurableSpace Ω] [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (V : Ω → Config G' n) (q : Ω → Config G n) (hV : Measurable V) (hq : Measurable q)
    (B : Finset G') (m : Finset (Mark G G')) (hu : 0 < X.u) (hK : 0 < X.Kc)

local notation "s" => state V q B m

theorem measurable_within (t : ℝ) (a : Lattice) (f : Ω → ℝ) (hf : Measurable f) :
    Measurable fun z => X.within m t a (f z) := by
  classical
  by_cases h : X.Near m t a
  · simpa [StepOn.within,h] using hf
  · simp [StepOn.within,h]

theorem measurable_beyond (t : ℝ) (a : Lattice) (f : Ω → ℝ) (hf : Measurable f) :
    Measurable fun z => X.beyond m t a (f z) := by
  classical
  by_cases h : X.Near m t a
  · simp [StepOn.beyond,h]
  · simpa [StepOn.beyond,h] using hf

include hV hq hu hK in
theorem rowFar (r : RowOf G ⊕ G') : Measurable fun z => X.rowFar (s z) r := by
  unfold StepOn.rowFar
  exact (measurable_beyond X m 5 _ _ (rowRest X V q hV hq B m hu hK r)).add
    (measurable_beyond X m 8 _ _ (rowStat X V q hV hq B m hu hK r))

include hV hq in
theorem bondFar (f : X.T'.bondsIn B) : Measurable fun z => X.bondFar (s z) f := by
  dsimp only [StepOn.bondFar,state,StepOn.quad]
  apply measurable_beyond
  exact ((energyU X V q hV hq B false (fun _ => none) f).add
    (energyZ X V q hV B false (fun _ => none) f)).add
      (Finset.measurable_sum _ fun i _ => energyN X V q hV B false (fun _ => none) (.inl (i,f)))

include hV in
theorem plaquetteFar (Y : X.T'.plaquettesIn B) : Measurable fun z => X.plaquetteFar (s z) Y := by
  dsimp only [StepOn.plaquetteFar,state,StepOn.quad]
  exact measurable_beyond X m 5 _ _ (energyN X V q hV B false (fun _ => none) (.inr Y))

include hV hq in
theorem parent_inner (x : G) :
    Measurable fun z => inner ℝ (X.parent (V z) x : Amb n) (q z x) :=
  (parent X V hV x).inner (𝕜 := ℝ) (input q hq x)

include hV hq hu hK in
theorem locExp (o : G') : Measurable fun z => X.locExp (s z) o := by
  classical
  unfold StepOn.locExp
  have h1 : Measurable fun z => ∑ e ∈ X.edges B, endWeight X.g X.T X.T' e o *
      ∑ i, X.rowFar (s z) (Sum.inl (i,e)) :=
    Finset.measurable_sum _ fun e _ => (measurable_const (a := endWeight X.g X.T X.T' e o)).mul
      (Finset.measurable_sum _ fun i _ => rowFar X V q hV hq B m hu hK (.inl (i,e)))
  have h2 : Measurable fun z => ∑ Y ∈ B.filter (· = o), X.rowFar (s z) (Sum.inr Y) :=
    Finset.measurable_sum _ fun Y _ => rowFar X V q hV hq B m hu hK (.inr Y)
  have h3 : Measurable fun z => ∑ f : X.T'.bondsIn B, coarseEndWeight X.T' f.1 o *
      X.bondFar (s z) f :=
    Finset.measurable_sum _ fun f _ => (measurable_const (a := coarseEndWeight X.T' f.1 o)).mul
      (bondFar X V q hV hq B m f)
  have h4 : Measurable fun z => ∑ Y : X.T'.plaquettesIn B, cornerWeight X.T' Y.1 o *
      X.plaquetteFar (s z) Y :=
    Finset.measurable_sum _ fun Y _ => (measurable_const (a := cornerWeight X.T' Y.1 o)).mul
      (plaquetteFar X V q hV B m Y)
  have h5 : Measurable fun z => ∑ x ∈ (X.free B m).filter
      (fun x => X.T.blockOf X.g X.T' x = o), X.beyond m 14 (X.T.sitePlace x)
        (Real.log (inner ℝ (X.parent (V z) x : Amb n) (q z x))) :=
    Finset.measurable_sum _ fun x _ => measurable_beyond X m 14 _ _
      (Real.measurable_log.comp (parent_inner X V q hV hq x))
  exact ((measurable_const (a := -X.b)).mul (((h1.add h2).add h3).add h4)).sub h5

include hV hq hu hK in
theorem assigned (A : G' → Option Lattice) : Measurable fun z => X.assigned (s z) A := by
  classical
  let D := fun z => X.energyIn B (decide (hasOutput m)) (q z) (V z) (X.chosen A (q z))
  let sel := fun z (r : RowOf G ⊕ G') => if r ∈ X.rows B m then
    ‖X.affineAt (s z) (X.coord (V z) (q z)) r‖^2/2 else 0
  have hsel (r : RowOf G ⊕ G') : Measurable fun z => sel z r := by
    by_cases hr : r ∈ X.rows B m
    · simp only [sel,ite_eq_left hr]
      exact ((affineAt X V q hV hq B m hu hK _ (coord X V q hV hq) r).norm.pow_const 2).div_const _
    · simp [sel,hr]
  have h1 : Measurable fun z => ∑ e : X.edges B, X.within m 5 (X.T.bondPlace e)
      ((D z).F e - ∑ i, sel z (Sum.inl (i,e))) :=
    Finset.measurable_sum _ fun e _ => measurable_within X m 5 _ _
      ((energyF X V q hV hq B _ A e).sub (Finset.measurable_sum _ fun i _ => hsel _))
  have h2 : Measurable fun z => ∑ Y : B, X.within m 5 (X.g.blockPlace (X.T'.lift Y))
      ((D z).B Y - sel z (Sum.inr Y)) :=
    Finset.measurable_sum _ fun Y _ => measurable_within X m 5 _ _
      ((energyB X V q hV hq B _ A Y).sub (hsel _))
  have h3 : Measurable fun z => ∑ f : X.T'.bondsIn B, X.within m 5
      (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
      ((D z).C f+(D z).U f+(D z).Z f+ ∑ i, (D z).N (.inl (i,f))) :=
    Finset.measurable_sum _ fun f _ => measurable_within X m 5 _ _
      ((((energyC X V q hV B _ A f).add (energyU X V q hV hq B _ A f)).add
        (energyZ X V q hV B _ A f)).add
          (Finset.measurable_sum _ fun i _ => energyN X V q hV B _ A (.inl (i,f))))
  have h4 : Measurable fun z => ∑ Y : X.T'.plaquettesIn B, X.within m 5
      (X.g.plaquettePlace (X.T'.lift Y.1)) ((D z).N (.inr Y)) :=
    Finset.measurable_sum _ fun Y _ => measurable_within X m 5 _ _
      (energyN X V q hV B _ A (.inr Y))
  have h5 : Measurable fun z => ∑ r ∈ X.rows B m, X.within m 8
      (rowPlace X.g X.T X.T' (Sum.map Prod.snd id r)) (X.rowStat (s z) r) :=
    Finset.measurable_sum _ fun r _ => measurable_within X m 8 _ _
      (rowStat X V q hV hq B m hu hK r)
  exact (((h1.add h2).add h3).add h4).add h5

include hq in
theorem choiceWeight (A : G' → Option Lattice) (Y : G') :
    Measurable fun z => X.choiceWeight A (q z) Y := by
  have hsel : Measurable fun z => selector ‖X.g.mean
      (fun k => (q z (X.T.siteOf X.g X.T' Y k) : Amb n))‖ := by
    exact Bg.SelectorFlatDeriv.proof.1.continuous.measurable.comp (mean X q hq Y).norm
  unfold StepOn.choiceWeight
  cases A Y with
  | none => exact hsel
  | some k => exact (measurable_const.sub hsel).mul measurable_const

include hV hq hu in
theorem markTests (hW : 0 < X.W) (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    Measurable fun z => X.markTests (s z) act A := by
  classical
  dsimp only [StepOn.markTests,state]
  have h1 : Measurable fun z => ∏ e ∈ (X.edges B).filter
      (fun e => X.Near m 14 (X.T.bondPlace e)),
      if Sum.inl e ∈ m then (1-X.profile (q z) (V z) (X.chosen A (q z)) (.inl e)) *
        (if (e ∈ act ↔ X.u < ‖X.T.diff (q z) e‖) then 1 else 0)
      else X.profile (q z) (V z) (X.chosen A (q z)) (.inl e) := by
    apply Finset.measurable_prod
    intro e he
    have hp := profile X V q hV hq hu hW A (.inl e)
    by_cases hm : Sum.inl e ∈ m
    · simp only [ite_eq_left hm]
      apply (measurable_const.sub hp).mul
      apply Measurable.ite _ measurable_const measurable_const
      by_cases hact : e ∈ act
      · simp only [hact,true_iff]
        exact measurableSet_lt measurable_const (fine_diff X q hq e).norm
      · simp only [hact,false_iff]
        exact (measurableSet_lt measurable_const (fine_diff X q hq e).norm).compl
    · simpa only [ite_eq_right hm] using hp
  have h2 : Measurable fun z => ∏ Y ∈ B.filter
      (fun Y => X.Near m 14 (X.g.blockPlace (X.T'.lift Y))),
      (if Sum.inr (Sum.inl Y) ∈ m then
        1-X.profile (q z) (V z) (X.chosen A (q z)) (.inr Y)
      else X.profile (q z) (V z) (X.chosen A (q z)) (.inr Y)) * X.choiceWeight A (q z) Y := by
    apply Finset.measurable_prod
    intro Y hY
    apply Measurable.mul _ (choiceWeight X q hq A Y)
    have hp := profile X V q hV hq hu hW A (.inr Y)
    by_cases hm : Sum.inr (Sum.inl Y) ∈ m
    · simp only [ite_eq_left hm]
      exact measurable_const.sub hp
    · simpa only [ite_eq_right hm] using hp
  have h3 : Measurable fun z => ∏ f ∈ X.T'.bondsIn B,
      if Sum.inr (Sum.inr f) ∈ m ∧ ‖X.T'.diff (V z) f‖ ≤ X.u' then (0:ℝ) else 1 := by
    apply Finset.measurable_prod
    intro f hf
    apply Measurable.ite _ measurable_const measurable_const
    by_cases hm : Sum.inr (Sum.inr f) ∈ m
    · simp only [hm,true_and]
      exact measurableSet_le (coarse_diff X V hV f).norm measurable_const
    · simp [hm]
  exact (h1.mul h2).mul h3

include hV hq hu hK in
theorem marked (hW : 0 < X.W) (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    Measurable fun z => X.marked (s z) act A := by
  classical
  dsimp only [StepOn.marked,state]
  have h1 : Measurable fun z => Real.exp (-X.b * X.assigned (s z) A -
      ∑ x ∈ X.fixed B m, X.nuFree n (X.T.lift x) +
      ∑ x ∈ X.free B m, X.within m 4 (X.T.sitePlace x) (X.nu B m x - X.nuFree n (X.T.lift x))) :=
    Real.measurable_exp.comp ((((measurable_const (a := -X.b)).mul
      (assigned X V q hV hq B m hu hK A)).sub measurable_const).add measurable_const)
  have h2 : Measurable fun z => ∏ x ∈ (X.free B m).filter
      (fun x => X.Near m 14 (X.T.sitePlace x)),
      X.cutA (X.turnSq (V z) (q z) x) * (inner ℝ (X.parent (V z) x : Amb n) (q z x))⁻¹ :=
    Finset.measurable_prod _ fun x _ => (cutA X V q hV hq hu hK x).mul
      (parent_inner X V q hV hq x).inv
  have h3 : Measurable fun z => ∏ x ∈ (X.free B m).filter
      (fun x => X.Near m 20 (X.T.sitePlace x)), X.cutB (X.turnSq (V z) (q z) x) :=
    Finset.measurable_prod _ fun x _ => cutB X V q hV hq hu hK x
  exact ((((measurable_const (a := (gaussVol n X.b)⁻¹^(X.fixed B m).card)).mul h1).mul
    (markTests X V q hV hq B m hu hW act A)).mul h2).mul h3

end SigmaModel.IntegralBase.MeasFields


