module

public import SigmaModel.Proofs.Exp.IntegralBase.MeasFields
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Measurability of the finite energy fields in SelectionIntegralBase, L1433–L1456. -/

public section

namespace SigmaModel.IntegralBase.MeasFields

open scoped Matrix
open MeasureTheory

variable {Ω 𝕜 : Type} [MeasurableSpace Ω] [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (V : Ω → Config G' n) (q : Ω → Config G n) (hV : Measurable V) (hq : Measurable q)
    (B : Finset G') (m : Finset (Mark G G')) (clip : Bool) (A : G' → Option Lattice)

local notation "D" => fun z => X.energyIn B clip (q z) (V z) (X.chosen A (q z))
@[expose] def state (z : Ω) : StepState n G G' := ⟨B,m,V z,q z⟩

local notation "s" => state V q B m

include hq in
theorem energyX (r : Fin 2 × X.edges B) : Measurable fun z => (D z).X r := by
  unfold EnergyData.X
  dsimp only [StepOn.energyIn]
  split
  · exact (measurable_const (a := √X.S.c₀)).smul (fine_diff X q hq r.2)
  · exact Finset.measurable_sum _ fun e _ => (measurable_const (a := X.ker.root r.2 e)).smul
      (fine_diff X q hq e)

include hV in
theorem energyX' (r : Fin 2 × X.T'.bondsIn B) : Measurable fun z => (D z).X' r := by
  unfold EnergyData.X'
  dsimp only [StepOn.energyIn]
  split
  · exact (measurable_const (a := √X.S.c₀)).smul (coarse_diff X V hV r.2)
  · exact Finset.measurable_sum _ fun e _ => (measurable_const (a := X.ker.root' r.2 e)).smul
      (coarse_diff X V hV e)

include hV in
theorem energyLong (f : X.T'.bondsIn B) : MeasurableSet {z | (D z).Long f} := by
  classical
  unfold EnergyData.Long
  dsimp only [StepOn.energyIn]
  exact (by by_cases h : clip = true <;> simp [h] : MeasurableSet {z : Ω | clip = true}).inter
    (measurableSet_lt measurable_const
    (coarse_diff X V hV _).norm)

include hV in
theorem energyZeta (r : Fin 2 × X.T'.bondsIn B) : Measurable fun z => (D z).ζ r := by
  classical
  unfold EnergyData.ζ
  by_cases hr : r.1 = 0
  · simp only [ite_eq_left hr]
    apply (measurable_const (a := √X.S.c₀)).smul
    apply Measurable.ite (energyLong X V q hV B clip A r.2)
    · exact ((measurable_const (a := X.u')).div (coarse_diff X V hV _).norm).smul
        (coarse_diff X V hV _)
    · exact coarse_diff X V hV _
  · simp only [ite_eq_right hr]
    have hm : Measurable fun z => (D z).mask' r.2 := by
      cases clip <;> simp only [StepOn.energyIn,Bool.false_eq_true,ite_false,ite_true]
      · exact measurable_const
      · exact mask X.T' X.S.rStar X.u' V hV r.2
    exact hm.smul (energyX' X V q hV B clip A r)

include hV in
theorem energyZW (r : (Fin 2 × X.edges B) ⊕ B) : Measurable fun z => (D z).zw r := by
  unfold EnergyData.zw
  exact Finset.measurable_sum _ fun i _ => (measurable_const (a := X.ker.isoM
    (Sum.map (Prod.map id Subtype.val) Subtype.val r) (i.1,i.2))).smul
    (energyZeta X V q hV B clip A i)

include hV in
theorem energyNZ (r : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) :
    Measurable fun z => (D z).Nζ r := by
  unfold EnergyData.Nζ
  exact Finset.measurable_sum _ fun i _ => (measurable_const (a :=
    X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val r) (i.1,i.2))).smul
    (energyZeta X V q hV B clip A i)

include hV hq in
theorem energyObs (Y : B) : Measurable fun z => (D z).obs Y :=
  (output V hV Y).sub (chosen X q hq A Y)

include hV hq in
theorem energyU (f : X.T'.bondsIn B) : Measurable fun z => (D z).U f := by
  unfold EnergyData.U
  apply Finset.measurable_sum
  intro i _
  apply Measurable.inner (𝕜 := ℝ) (energyZeta X V q hV B clip A (i,f))
  have h1 : Measurable fun z => ∑ r, (D z).isoM (Sum.inl r) (i,f) • (D z).X r := by
    apply Finset.measurable_sum
    intro r hr
    exact (measurable_const (a := X.ker.isoM (Sum.inl (r.1,r.2.val)) (i,f.val))).smul
      (energyX X V q hq B clip A r)
  have h2 : Measurable fun z => ∑ Y, (D z).isoM (Sum.inr Y) (i,f) • (D z).obs Y := by
    apply Finset.measurable_sum
    intro Y hY
    exact (measurable_const (a := X.ker.isoM (Sum.inr Y.val) (i,f.val))).smul
      (energyObs X V q hV hq B clip A Y)
  exact (h1.add h2).sub (energyX' X V q hV B clip A (i,f))

include hV in
theorem energyN (r : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) :
    Measurable fun z => (D z).N r := by
  exact ((energyNZ X V q hV B clip A r).norm.pow_const 2).div_const _

include hV hq in
theorem energyB (Y : B) : Measurable fun z => (D z).B Y :=
  (((energyObs X V q hV hq B clip A Y).sub (energyZW X V q hV B clip A (.inr Y))).norm.pow_const 2)
    |>.div_const _

include hV in
theorem energyC (f : X.T'.bondsIn B) : Measurable fun z => (D z).C f := by
  unfold EnergyData.C
  dsimp only [StepOn.energyIn]
  exact Measurable.ite (energyLong X V q hV B clip A f)
    (((measurable_const (a := (X.S.c₀-X.S.dStar)*X.u')).mul
      (coarse_diff X V hV f).norm).sub (measurable_const (a := X.S.c₀*X.u'^2/2))) measurable_const

include hV in
theorem energyZ (f : X.T'.bondsIn B) : Measurable fun z => (D z).Z f := by
  unfold EnergyData.Z
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  apply Measurable.inner (𝕜 := ℝ) (energyZeta X V q hV B clip A (i,f))
  have h1 : Measurable fun z => ∑ r, (D z).isoM r (i,f) • (D z).zw r := by
    apply Finset.measurable_sum
    intro r hr
    exact (measurable_const (a := X.ker.isoM
      (Sum.map (Prod.map id Subtype.val) Subtype.val r) (i,f.val))).smul
      (energyZW X V q hV B clip A r)
  have h2 : Measurable fun z => ∑ r, (D z).isoN r (i,f) • (D z).Nζ r := by
    apply Finset.measurable_sum
    intro r hr
    exact (measurable_const (a := X.ker.isoN
      (Sum.map (Prod.map id Subtype.val) Subtype.val r) (i,f.val))).smul
      (energyNZ X V q hV B clip A r)
  exact ((energyZeta X V q hV B clip A (i,f)).sub h1).sub h2

include hV hq in
theorem phys (r : RowOf G ⊕ G') : Measurable fun z => X.phys B (q z) (V z) r := by
  classical
  cases r with
  | inl e =>
    obtain ⟨i,e⟩ := e
    by_cases he : e ∈ X.edges B
    · simp only [StepOn.phys,dite_eq_left he,StepOn.quad]
      exact (energyX X V q hq B false (fun _ => none) (i,⟨e,he⟩)).sub
        (energyZW X V q hV B false (fun _ => none) (.inl (i,⟨e,he⟩)))
    · simp [StepOn.phys,he]
  | inr Y =>
    by_cases hY : Y ∈ B
    · simp only [StepOn.phys,dite_eq_left hY,StepOn.quad]
      exact (energyObs X V q hV hq B false (fun _ => none) ⟨Y,hY⟩).sub
        (energyZW X V q hV B false (fun _ => none) (.inr ⟨Y,hY⟩))
    · simp [StepOn.phys,hY]

include hV hq in
theorem affine (hu : 0 < X.u) (hK : 0 < X.Kc) (r : RowOf G ⊕ G') :
    Measurable fun z => X.affine (s z) r := by
  dsimp only [state,StepOn.affine]
  have hp : Measurable fun z => X.parent (V z) := Measurable.of_eval fun x =>
    (measurable_pi_apply _).comp hV
  apply (phys X V (fun z => X.parent (V z)) hV hp B r).add
  exact Finset.measurable_sum _ fun x _ =>
    ((measurable_const (a := X.rowK r x)).mul (cutA X V q hV hq hu hK x)).smul (coord X V q hV hq x)

include hV hq in
theorem meanField (hu : 0 < X.u) (hK : 0 < X.Kc) (x : G) :
    Measurable fun z => X.mu (s z) x := by
  classical
  dsimp only [state,StepOn.mu]
  by_cases hx : x ∈ X.free B m
  · simp only [dite_eq_left hx]
    unfold tangentMean tang
    have hparent (y : X.free B m) := parent X V hV y
    have hsum (y : X.free B m) : Measurable fun z =>
        ∑ r, X.matD B m r y • X.affine (s z) r :=
      Finset.measurable_sum _ fun r _ => (measurable_const (a := X.matD B m r y)).smul
        (affine X V q hV hq B m hu hK r)
    have ht (y : X.free B m) := (hsum y).sub
      (((hparent y).inner (𝕜 := ℝ) (hsum y)).smul (hparent y))
    have hsum' : Measurable fun z =>
        ∑ y, X.matC B m ⟨x,hx⟩ y •
          tang (X.parent (V z) y : Amb n) (∑ r, X.matD B m r y • X.affine (s z) r) :=
      Finset.measurable_sum _ fun y _ => (measurable_const (a := X.matC B m ⟨x,hx⟩ y)).smul (ht y)
    exact (hsum'.sub (((parent X V hV x).inner (𝕜 := ℝ) hsum').smul
      (parent X V hV x))).neg
  · simp [hx]

include hV hq in
theorem energyF (e : X.edges B) : Measurable fun z => (D z).F e := by
  classical
  unfold EnergyData.F
  have hsur : Measurable fun t => surrogate X.S.c₀ X.S.dStar X.u t := by
    unfold surrogate
    exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      ((measurable_const.mul (measurable_id.pow_const 2)).div_const _)
      (measurable_const.mul measurable_id)
  have h1 : Measurable fun z => surrogate (D z).c₀ (D z).d (D z).u ‖(D z).grad e‖ :=
    hsur.comp (fine_diff X q hq e).norm
  have h2 : Measurable fun z => (D z).mask e * (‖(D z).X (1,e)‖^2 / 2) :=
    (mask X.T X.S.rStar X.u q hq e).mul
      (((energyX X V q hq B clip A (1,e)).norm.pow_const 2).div_const _)
  have h3 : Measurable fun z => ∑ i, inner ℝ ((D z).zw (Sum.inl (i,e))) ((D z).X (i,e)) :=
    Finset.measurable_sum _ fun i _ => (energyZW X V q hV B clip A (.inl (i,e))).inner
      (𝕜 := ℝ) (energyX X V q hq B clip A (i,e))
  have h4 : Measurable fun z => (∑ i, ‖(D z).zw (Sum.inl (i,e))‖^2) / 2 :=
    (Finset.measurable_sum _ fun i _ =>
      (energyZW X V q hV B clip A (.inl (i,e))).norm.pow_const 2).div_const _
  exact ((h1.add h2).sub h3).add h4

include hV hq in
theorem affineAt (hu : 0 < X.u) (hK : 0 < X.Kc)
    (v : Ω → G → Amb n) (hv : ∀ x, Measurable fun z => v z x) (r : RowOf G ⊕ G') :
    Measurable fun z => X.affineAt (s z) (v z) r := by
  dsimp only [StepOn.affineAt,state]
  exact (Finset.measurable_sum _ fun x _ =>
    (measurable_const (a := X.rowK r x)).smul (hv x)).add
      (affine X V q hV hq B m hu hK r)

include hV hq in
theorem rowStat (hu : 0 < X.u) (hK : 0 < X.Kc) (r : RowOf G ⊕ G') :
    Measurable fun z => X.rowStat (s z) r := by
  unfold StepOn.rowStat StepOn.resid
  exact ((affineAt X V q hV hq B m hu hK _ (meanField X V q hV hq B m hu hK)
    r).norm.pow_const 2).div_const _

include hV hq in
theorem rowRest (hu : 0 < X.u) (hK : 0 < X.Kc) (r : RowOf G ⊕ G') :
    Measurable fun z => X.rowRest (s z) r := by
  unfold StepOn.rowRest
  exact (((phys X V q hV hq B r).norm.pow_const 2).sub
    ((affineAt X V q hV hq B m hu hK _ (coord X V q hV hq) r).norm.pow_const 2)).div_const _

end SigmaModel.IntegralBase.MeasFields






