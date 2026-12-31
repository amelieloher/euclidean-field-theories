module

public import SigmaModel.Proofs.Exp.IntegralBase.MarkedMeas
public import SigmaModel.Proofs.Exp.IntegralBase.MatrixMeas
public import SigmaModel.Proofs.Exp.IntegralBase.TailMeas
public import SigmaModel.Proofs.Exp.IntegralBase.TransferPrep

/-! Joint measurability of the physical integrand, SelectionIntegralBase L1487–L1514. -/

public section

namespace SigmaModel.IntegralBase.MeasFields

open MeasureTheory Classical
open scoped Matrix

variable {Ω 𝕜 : Type} [MeasurableSpace Ω] [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (V : Ω → Config G' n) (q : Ω → Config G n) (hV : Measurable V) (hq : Measurable q)
    (B : Finset G') (m : Finset (Mark G G')) (hu : 0 < X.u) (hK : 0 < X.Kc) (hW : 0 < X.W)

local notation "s" => state V q B m

include hq hu in
theorem smoothExp {r : ℕ} {δ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (base : Config G n) (o : G') (P : Finset G') :
    Measurable fun z => X.smoothExp (s z) o P := by
  dsimp only [StepOn.smoothExp,state]
  apply Measurable.neg
  exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun Q _ =>
    Finset.measurable_sum _ fun E _ => masked_term_measurable X V q hq B m hu hF base x Q E

include hV hq hu hK in
theorem expo {r : ℕ} {δ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (base : Config G n) (z₀ : Ω) (κ : TermKind) (o : G') (P : Finset G') :
    Measurable fun z => X.expo (s z) κ o P := by
  cases κ with
  | loc =>
    by_cases hP : P = ∅
    · simp only [StepOn.expo,ite_eq_left hP]
      exact RCLike.continuous_ofReal.measurable.comp (locExp X V q hV hq B m hu hK o)
    · simp [StepOn.expo,hP]
  | mat j =>
    exact RCLike.continuous_ofReal.measurable.comp (matExp X V q hV hq B m hu hK z₀ j o P)
  | res =>
    exact RCLike.continuous_ofReal.measurable.comp (resExp X V q hV hq B m hu hK z₀ o P)
  | tail =>
    exact RCLike.continuous_ofReal.measurable.comp
      ((measurable_const (a := X.b)).mul
        ((tailOut X V q hV B m o P).sub (tailIn X V q hq B m o P)))
  | poly j =>
    exact RCLike.continuous_ofReal.measurable.comp (polyExp X V q hq B m hu (j+1) o P)
  | smooth => exact smoothExp X V q hq B m hu hF base o P

include hV hq hu hK in
theorem att (P : Finset G') : Measurable fun z => X.att (s z) P := by
  dsimp only [StepOn.att,state]
  exact Finset.measurable_prod _ fun x _ => cutB X V q hV hq hu hK x

private theorem powerPart (p : Fin 3) : Measurable (StepOn.powerPart (𝕜 := 𝕜) p) := by
  fin_cases p
  · exact measurable_id
  · exact (measurable_id.pow_const 2).div_const _
  · exact (((NormedSpace.exp_continuous (𝔸 := 𝕜)).measurable.sub measurable_const).sub
      measurable_id).sub ((measurable_id.pow_const 2).div_const _)

include hV hq hu hK hW in
theorem factor {r : ℕ} {δ κ₀ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hCov : X.K.IsRegular X.T X.M X.u 32 κ₀)
    (base : Config G n) (z₀ : Ω) (l : StepLabel G G') :
    Measurable fun z => X.factor (s z) l := by
  cases l with
  | old P J =>
    exact (RCLike.continuous_ofReal.measurable.comp (att X V q hV hq B m hu hK _)).mul
      ((hCov.measurable P J).comp hq)
  | term κ o P p =>
    exact (RCLike.continuous_ofReal.measurable.comp (att X V q hV hq B m hu hK _)).mul
      ((powerPart p).comp (expo X V q hV hq B m hu hK hF base z₀ κ o P))
  | chart o =>
    dsimp only [StepOn.factor,state]
    apply RCLike.continuous_ofReal.measurable.comp
    apply Measurable.sub _ measurable_const
    exact Finset.measurable_prod ((X.free B m).filter fun x =>
      X.T.blockOf X.g X.T' x = o ∧ ¬ X.Near m 14 (X.T.sitePlace x))
      (fun x _ => cutA X V q hV hq hu hK x)
  | prof a =>
    apply RCLike.continuous_ofReal.measurable.comp
    apply measurable_beyond X m 14 _
    exact (att X V q hV hq B m hu hK _).mul
      ((profile X V q hV hq hu hW (fun _ => none) a).sub measurable_const)
  | fineMark | blockMark | outMark => exact measurable_const

include hV hq hu hK hW in
theorem integrand {r : ℕ} {δ κ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hCov : X.K.IsRegular X.T X.M X.u 32 κ) (base : Config G n) (z₀ : Ω)
    (C : Finset (StepLabel G G')) (A : G' → Option Lattice) :
    Measurable fun z => X.integrand B C (V z) A (q z) := by
  dsimp only [StepOn.integrand]
  exact (RCLike.continuous_ofReal.measurable.comp
    (marked X V q hV hq B (StepOn.patternOf C) hu hK hW _ A)).mul
      (Finset.measurable_prod _ fun l _ => factor X V q hV hq B (StepOn.patternOf C)
        hu hK hW hF hCov base z₀ l)

end SigmaModel.IntegralBase.MeasFields

namespace SigmaModel.IntegralBase

open MeasureTheory Classical

theorem localIntegrand_measurable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (C : Finset (StepLabel G G')) (base : Config G' n) (choice : G' → Option Lattice)
    (a b : ℝ) (hab : a < b) (hu : 0 < X.u) (hK : 0 < X.Kc) (hW : 0 < X.W)
    {r : ℕ} {δ κ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hCov : X.K.IsRegular X.T X.M X.u 32 κ) (q₀ : Config G n) :
    Measurable fun p : Config G' n × Config G n => localIntegrand X C base choice a b p.1 p.2 := by
  let V := fun p : Config G' n × Config G n => freezeConfig (X.selections.support C) base p.1
  have hV : Measurable V := (measurable_freeze _ _).comp measurable_fst
  have hg : Measurable fun p : Config G' n × Config G n =>
      graphGuard X.T' (X.selections.graph X.T' C) a b (V p) := by
    unfold graphGuard
    apply Finset.measurable_prod
    intro e he
    exact (MeasFields.measurable_cutoff _ _ hab).comp
      ((MeasFields.coarse_diff X V hV e).norm.pow_const 2)
  exact (RCLike.continuous_ofReal.measurable.comp hg).mul
    (MeasFields.integrand X V Prod.snd hV measurable_snd (X.selections.support C)
      hu hK hW hF hCov q₀ (base,q₀) C choice)

end SigmaModel.IntegralBase


