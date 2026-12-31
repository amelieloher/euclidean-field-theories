module

public import SigmaModel.Proofs.Exp.Invariant.MeasurableIncoming
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# WeightInvariant: joint measurability of the guarded selection integral (L1750)
-/

public section

open MeasureTheory

namespace SigmaModel.ExpInvariant

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')
variable (B : Finset G') (m : Finset (Mark G G'))
variable {V : Ω → Config G' n} {q : Ω → Config G n}

local notation "st" => (fun p => StepState.mk B m (V p) (q p))

theorem measurable_profile (hV : Measurable V) (hq : Measurable q)
    (A : G' → Option Lattice) (e : EdgeOf G ⊕ G') :
    Measurable (fun p => X.profile (q p) (V p) (X.chosen A (q p)) e) := by
  rcases e with e | Y
  · exact (measurable_cutoff _ _).comp ((measurable_diff X.T hq e).norm.pow_const 2)
  · exact (measurable_cutoff _ _).comp
      (((measurable_spin hV Y).sub (measurable_chosen X A hq Y)).norm.pow_const 2)

theorem measurable_att (hV : Measurable V) (hq : Measurable q) (P : Finset G') :
    Measurable (fun p => X.att (st p) P) := by
  classical
  unfold StepOn.att
  dsimp only
  exact Finset.measurable_prod ((X.free B m).filter fun x =>
    X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P) fun x _ =>
      measurable_cutB X (measurable_turnSq X hV hq x)

private theorem measurable_selector : Measurable selector := by
  unfold selector
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      (by fun_prop))

theorem measurable_choiceWeight (hq : Measurable q) (A : G' → Option Lattice) (Y : G') :
    Measurable (fun p => X.choiceWeight A (q p) Y) := by
  have h := measurable_selector.comp (measurable_mean X hq Y).norm
  unfold StepOn.choiceWeight
  cases A Y
  · exact h
  · exact (measurable_const.sub h).mul_const _

theorem measurable_within (t : ℝ) (a : Lattice) {z : Ω → ℝ} (hz : Measurable z) :
    Measurable (fun p => X.within m t a (z p)) := by
  classical
  by_cases h : X.Near m t a <;> simp [StepOn.within, h, hz]

theorem measurable_assigned (hV : Measurable V) (hq : Measurable q)
    (A : G' → Option Lattice) : Measurable (fun p => X.assigned (st p) A) := by
  classical
  let a (p : Ω) := X.chosen A (q p)
  let clip := decide (hasOutput m)
  let D (p : Ω) := X.energyIn B clip (q p) (V p) (a p)
  let sel (r : RowOf G ⊕ G') (p : Ω) :=
    if r ∈ X.rows B m then ‖X.affineAt (st p) (X.coord (V p) (q p)) r‖ ^ 2 / 2 else 0
  have ha : Measurable a := Measurable.of_eval fun Y => measurable_chosen X A hq Y
  have hsel (r : RowOf G ⊕ G') : Measurable (sel r) := by
    unfold sel
    by_cases hr : r ∈ X.rows B m
    · simp only [hr, ite_true]
      exact ((measurable_affineAt X B m hq hV
        (Measurable.of_eval fun x => measurable_coord X hV hq x) r).norm.pow_const 2).div_const 2
    · simp [hr]
  have h1 : Measurable (fun p => ∑ e : X.edges B, X.within m 5 (X.T.bondPlace e)
      ((D p).F e - ∑ i, sel (Sum.inl (i,e)) p)) :=
    Finset.measurable_sum _ fun e _ => measurable_within X m _ _
      ((measurable_energy_F X B clip (a := a) hq hV e).sub
        (Finset.measurable_sum _ fun i _ => hsel (Sum.inl (i,e))))
  have h2 : Measurable (fun p => ∑ Y : B, X.within m 5 (X.g.blockPlace (X.T'.lift Y))
      ((D p).B Y - sel (Sum.inr Y) p)) :=
    Finset.measurable_sum _ fun Y _ => measurable_within X m _ _
      ((measurable_energy_B X B clip (q := q) hV ha Y).sub (hsel (Sum.inr Y)))
  have h3 : Measurable (fun p => ∑ f : X.T'.bondsIn B,
      X.within m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))
        ((D p).C f + (D p).U f + (D p).Z f + ∑ i, (D p).N (Sum.inl (i,f)))) :=
    Finset.measurable_sum _ fun f _ => measurable_within X m _ _
      ((((measurable_energy_C X B clip (q := q) (a := a) hV f).add
        (measurable_energy_U X B clip hq hV ha f)).add
        (measurable_energy_Z X B clip (q := q) (a := a) hV f)).add
          (Finset.measurable_sum _ fun i _ =>
            measurable_energy_N X B clip (q := q) (a := a) hV (Sum.inl (i,f))))
  have h4 : Measurable (fun p => ∑ Y : X.T'.plaquettesIn B,
      X.within m 5 (X.g.plaquettePlace (X.T'.lift Y.1)) ((D p).N (Sum.inr Y))) :=
    Finset.measurable_sum _ fun Y _ => measurable_within X m _ _
      (measurable_energy_N X B clip (q := q) (a := a) hV (Sum.inr Y))
  have h5 : Measurable (fun p => ∑ h ∈ X.rows B m,
      X.within m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)) (X.rowStat (st p) h)) :=
    Finset.measurable_sum _ fun h _ => measurable_within X m _ _
      (measurable_rowStat X B m hV hq h)
  exact (((h1.add h2).add h3).add h4).add h5

theorem measurable_markTests (hV : Measurable V) (hq : Measurable q)
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    Measurable (fun p => X.markTests (st p) act A) := by
  classical
  unfold StepOn.markTests
  dsimp only
  apply Measurable.mul
  · apply Measurable.mul
    · refine Finset.measurable_prod ((X.edges B).filter fun e =>
        X.Near m 14 (X.T.bondPlace e)) ?_
      intro e _
      have hp := measurable_profile X hV hq A (Sum.inl e)
      by_cases hm : Sum.inl e ∈ m
      · simp only [hm, ite_true]
        apply (measurable_const.sub hp).mul
        refine Measurable.ite ?_ measurable_const measurable_const
        by_cases ha : e ∈ act
        · simpa only [ha, true_iff] using
            measurableSet_lt (measurable_const (a := X.u)) (measurable_diff X.T hq e).norm
        · simpa only [ha, false_iff, not_lt] using
            measurableSet_le (measurable_diff X.T hq e).norm measurable_const
      · simpa only [hm, ite_false] using hp
    · refine Finset.measurable_prod (B.filter fun Y =>
        X.Near m 14 (X.g.blockPlace (X.T'.lift Y))) ?_
      intro Y _
      have hp := measurable_profile X hV hq A (Sum.inr Y)
      refine Measurable.mul ?_ (measurable_choiceWeight X hq A Y)
      by_cases hm : Sum.inr (Sum.inl Y) ∈ m
      · simp only [hm, ite_true]
        exact measurable_const.sub hp
      · simpa only [hm, ite_false] using hp
  · refine Finset.measurable_prod (X.T'.bondsIn B) ?_
    intro f _
    by_cases hm : Sum.inr (Sum.inr f) ∈ m
    · simp only [hm, true_and]
      exact Measurable.ite (measurableSet_le (measurable_diff X.T' hV f).norm measurable_const)
        measurable_const measurable_const
    · simp [hm]

theorem measurable_marked (hV : Measurable V) (hq : Measurable q)
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    Measurable (fun p => X.marked (st p) act A) := by
  classical
  unfold StepOn.marked
  dsimp only
  apply Measurable.mul
  · apply Measurable.mul
    · apply Measurable.mul
      · apply Measurable.mul measurable_const
        exact Real.measurable_exp.comp (((measurable_assigned X B m hV hq A).const_mul
          (-X.b)).sub_const _ |>.add_const _)
      · exact measurable_markTests X B m hV hq act A
    · exact Finset.measurable_prod ((X.free B m).filter fun x =>
        X.Near m 14 (X.T.sitePlace x)) fun x _ =>
        (measurable_cutA X (measurable_turnSq X hV hq x)).mul
          (measurable_inner (measurable_subtype_coe.comp (measurable_parent X hV x))
            (measurable_spin hq x)).inv
  · exact Finset.measurable_prod ((X.free B m).filter fun x =>
      X.Near m 20 (X.T.sitePlace x)) fun x _ => measurable_cutB X (measurable_turnSq X hV hq x)

private theorem measurable_powerPart (r : Fin 3) {w : Ω → 𝕜} (hw : Measurable w) :
    Measurable (fun p => StepOn.powerPart r (w p)) := by
  unfold StepOn.powerPart
  by_cases hr : r = 0
  · simpa only [hr, ite_true] using hw
  · by_cases hr' : r = 1
    · simpa [hr'] using (hw.pow_const 2).div_const 2
    · simp only [hr, hr', ite_false]
      exact (((NormedSpace.exp_continuous.measurable.comp hw).sub_const 1).sub hw).sub
        ((hw.pow_const 2).div_const 2)

theorem measurable_factor {r : ℕ} {δ κ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hk : X.K.IsRegular X.T X.M X.u 32 κ) (hu : 0 < X.u)
    (hV : Measurable V) (hq : Measurable q) (p₀ : Ω) (l : StepLabel G G') :
    Measurable (fun p => X.factor (st p) l) := by
  classical
  cases l with
  | fineMark e a => exact measurable_const
  | blockMark Y => exact measurable_const
  | outMark f => exact measurable_const
  | old P J =>
    exact (RCLike.continuous_ofReal.measurable.comp (measurable_att X B m hV hq _)).mul
      ((hk.measurable P J).comp hq)
  | prof a =>
    exact RCLike.continuous_ofReal.measurable.comp (measurable_beyond X m _ _
      ((measurable_att X B m hV hq _).mul ((measurable_profile X hV hq _ a).sub_const 1)))
  | chart o =>
    apply RCLike.continuous_ofReal.measurable.comp
    exact (Finset.measurable_prod ((X.free B m).filter fun x =>
      X.T.blockOf X.g X.T' x = o ∧ ¬ X.Near m 14 (X.T.sitePlace x)) fun x _ =>
        measurable_cutA X (measurable_turnSq X hV hq x)).sub_const 1
  | term κ o P k =>
    exact (RCLike.continuous_ofReal.measurable.comp (measurable_att X B m hV hq _)).mul
      (measurable_powerPart k (measurable_expo X B m hf hu hV hq p₀ κ o P))

theorem measurable_integrand {r : ℕ} {δ κ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hk : X.K.IsRegular X.T X.M X.u 32 κ) (hu : 0 < X.u)
    (hV : Measurable V) (hq : Measurable q) (p₀ : Ω)
    (C : Finset (StepLabel G G')) (A : G' → Option Lattice) :
    Measurable (fun p => X.integrand B C (V p) A (q p)) := by
  unfold StepOn.integrand
  exact (RCLike.continuous_ofReal.measurable.comp
    (measurable_marked X B (StepOn.patternOf C) hV hq _ A)).mul
    (Finset.measurable_prod _ fun l _ => measurable_factor X B (StepOn.patternOf C)
      hf hk hu hV hq p₀ l)

theorem measurable_goodOutput (C : Finset (StepLabel G G')) :
    MeasurableSet {V : Config G' n | X.GoodOutput C V} := by
  classical
  rw [show {V : Config G' n | X.GoodOutput C V} =
      ⋂ l : C, ⋂ f : X.T'.bondsIn (X.supp l), {V |
        Sum.inr (Sum.inr (f : EdgeOf G')) ∉ StepOn.patternOf C → ‖X.T'.diff V f‖ < 4 * X.u'} by
    ext V
    simp [StepOn.GoodOutput]]
  refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun f => ?_
  by_cases hf : Sum.inr (Sum.inr (f : EdgeOf G')) ∉ StepOn.patternOf C
  · simpa only [hf, not_false_eq_true, true_implies, id_eq] using measurableSet_lt
      (measurable_diff X.T' measurable_id f).norm (measurable_const (a := 4 * X.u'))
  · simp [hf]

end SigmaModel.ExpInvariant

