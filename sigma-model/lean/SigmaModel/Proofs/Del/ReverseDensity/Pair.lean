module

public import SigmaModel.Proofs.Del.ReverseDensity.Transport
public import SigmaModel.Proofs.Del.PairedReverse.Main
import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# The restricted transport of one pair of coarse fields, u.del.reverseDensity
(P2:L3789–3808): the measure identity, the commutation almost everywhere and the
oscillation of the energy increment on the exterior.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DelReverseDensity

/-- The sitewise rotation as an equivalence. -/
@[expose] noncomputable def rotEquiv {X : Type*} (O : X → Amb 3 ≃ₗᵢ[ℝ] Amb 3) :
    Config X 3 ≃ Config X 3 where
  toFun := rotField O
  invFun := rotField fun x => (O x).symm
  left_inv q := funext fun x => Subtype.ext ((O x).symm_apply_apply (q x : Amb 3))
  right_inv q := funext fun x => Subtype.ext ((O x).apply_symm_apply (q x : Amb 3))

theorem continuous_rotField {X : Type*} (O : X → Amb 3 ≃ₗᵢ[ℝ] Amb 3) :
    Continuous (rotField O) :=
  continuous_pi fun x => Continuous.subtype_mk
    ((O x).continuous.comp (continuous_subtype_val.comp (continuous_apply x))) _

variable {g : Grid} [LinearOrder g.TestLabel]

namespace PairFacts

variable {D : ConditionalData g 2} {p : StepData g.X g.Y g.Y g.TestLabel 3}
  {S : Config g.Y 3 → Config g.X 3} {V V' : Config g.Y 3} {P₀ F : Finset g.Y} {v : ℝ}
  {O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3} {C : ℝ} {Q : ℕ} {c₀ cPath θ : ℝ} {alloc : Allocation g}
  (H : PairFacts D p S V V' P₀ F v O C Q c₀ cPath θ alloc)
  {χ : PassProfile (1/2) 1} {q : Config g.X 3} {γ : p.Collection}

include H

/-- The histories of an output state of the restriction stay in the chart at both
coarse fields. -/
theorem rotated (hc : 0 < DelJointCut p F (S V) χ v (q, γ)) (hout : (q, V) ∈ p.output)
    (ha : p.active ∅ (q, V) γ) :
    q ∈ chart (D.tests.τ / 4) ∧ rotField O q ∈ chart (D.tests.τ / 4) ∧
      (Collection.undo γ (q, V)).1 ∈ chart D.tests.τ ∧
      rotField O (Collection.undo γ (q, V)).1 ∈ chart D.tests.τ := by
  have hσ : 0 < D.tests.σ := H.valid.2.2.2.2.2.2.2.2.2.2.1
  have hd := (cut_pos p F (S V) χ H.v_pos (q, γ) hc).1
  have hres : ∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ := by
    intro x
    rw [H.step.2.2.2.2.2.1] at hout
    exact hout.2 x
  have hres' : ∀ x, residualChord (rotField O q) (D.centres V') x ≤ 2 * D.tests.σ := by
    intro x
    rcases H.residual_same hc x with h | ⟨-, h⟩
    · rw [← h]; exact hres x
    · have := H.flatσ
      linarith
  have hq := (H.step.2.2.2.2.2.2.2.2.2.2.2.1 V H.V_mem q hres).1
  have hTq := (H.step.2.2.2.2.2.2.2.2.2.2.2.1 V' H.V'_mem (rotField O q) hres').1
  have hout' : (rotField O q, V') ∈ p.output := by
    rw [H.step.2.2.2.2.2.1]
    exact ⟨H.V'_cut, hres'⟩
  have hch : ∀ r : State g.X g.Y 3, r ∈ p.chart ↔ r.1 ∈ chart D.tests.τ := by
    intro r; rw [H.step.2.2.2.1]; rfl
  have hw := H.weight_identity hd hout hout' (H.mono_chart hq) (H.mono_chart hTq)
  have ha' : p.active ∅ (rotField O q, V') γ := by
    rw [← DelPairedReverse.weight_pos_iff] at ha ⊢
    rw [hw] at ha
    exact pos_of_mul_pos_left ha (Real.exp_pos _).le
  have h := (hch _).1 (H.support _ hout' γ ha')
  rw [H.undo_eq ha'.2.1 hd q] at h
  exact ⟨hq, hTq, (hch _).1 (H.support _ hout γ ha), h⟩

/-- The increment depends on the exterior only through a small error. -/
theorem oscillation (I : IncrementData g) (hφ : I.φ = D.φ) (hU : I.U = D.incoming.U)
    (hτ : I.τ = D.tests.τ) {w : ℕ} (hw : I.s₀ ≤ w) (hv : v ≤ D.tests.τ / 100)
    (hnear : ∀ x ∈ Compact.neighbourhood (fineSites P₀) w, g.index x ∈ F) {ε : ℝ}
    (hbound : 3 * (fineSites P₀).card * Real.exp (-I.agr * w) +
      4 * (I.S + 2 * I.M) * (Compact.neighbourhood (fineSites P₀) w).card * v +
      16 * P₀.card * v ≤ ε)
    (T : Config g.X 3 ≃ Config g.X 3) (hT : ∀ r, T r = rotField O r)
    (z z' : Config g.X 3 × p.Collection)
    (hc : 0 < DelJointCut p F (S V) χ v z) (hc' : 0 < DelJointCut p F (S V) χ v z')
    (hout : (z.1, V) ∈ p.output) (hout' : (z'.1, V) ∈ p.output)
    (ha : p.active ∅ (z.1, V) z.2) (ha' : p.active ∅ (z'.1, V) z'.2) :
    |DelTransportIncrement D p V V' T z - DelTransportIncrement D p V V' T z'| ≤ ε := by
  obtain ⟨q, γ⟩ := z
  obtain ⟨q', γ'⟩ := z'
  have h := H.rotated hc hout ha
  have h' := H.rotated hc' hout' ha'
  have hinc : ∀ (r : Config g.X 3) (β : p.Collection),
      (Collection.undo β (r, V)).1 ∈ chart D.tests.τ →
      rotField O (Collection.undo β (r, V)).1 ∈ chart D.tests.τ →
      DelTransportIncrement D p V V' T (r, β) =
        D.incoming.U (rotField O (Collection.undo β (r, V)).1) -
          D.incoming.U (Collection.undo β (r, V)).1 +
          g.Wzero D.φ (rotField O r) V' - g.Wzero D.φ r V := by
    intro r β h1 h2
    unfold DelTransportIncrement
    dsimp only
    rw [hT, hT, ite_eq_left ⟨h1, h2⟩]
  rw [hinc q γ h.2.2.1 h.2.2.2, hinc q' γ' h'.2.2.1 h'.2.2.2, ← hφ, ← hU]
  have hX : ∀ (r : Config g.X 3) (β : p.Collection), p.active ∅ (r, V) β →
      0 < DelJointCut p F (S V) χ v (r, β) →
      ∀ x ∈ Compact.neighbourhood (fineSites P₀) w, (Collection.undo β (r, V)).1 x = r x :=
    fun r β hb hp x hx => H.undo_fine hb.2.1 (cut_pos p F (S V) χ H.v_pos (r, β) hp).1
      (r, V) x (hnear x hx)
  have hclose : ∀ x ∈ Compact.neighbourhood (fineSites P₀) w,
      ‖(q x : Amb 3) - q' x‖ ≤ 2 * v := by
    intro x hx
    have h1 := (cut_pos p F (S V) χ H.v_pos (q, γ) hc).2 x (hnear x hx)
    have h2 := (cut_pos p F (S V) χ H.v_pos (q', γ') hc').2 x (hnear x hx)
    rw [dist_spin] at h1 h2
    change ‖(q x : Amb 3) - S V x‖ < v at h1
    change ‖(q' x : Amb 3) - S V x‖ < v at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (q x : Amb 3) (S V x) (q' x)
    rw [norm_sub_rev (S V x : Amb 3)] at h3
    linarith
  refine (increment_osc I hw H.v_pos.le (hτ ▸ hv) P₀ O H.fixed V V' H.agree q q' _ _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hX q γ ha hc) (hX q' γ' ha' hc') hclose).trans hbound
  all_goals rw [hτ]
  exacts [h.1, h'.1, h.2.1, h'.2.1, h.2.2.1, h'.2.2.1, h.2.2.2, h'.2.2.2]

omit H in
theorem measurable_increment (hU : ContinuousOn D.incoming.U (chart D.tests.τ))
    (T : Config g.X 3 ≃ Config g.X 3) (hT : Measurable T)
    (hX : Measurable (fun z : Config g.X 3 × p.Collection =>
      (Collection.undo z.2 (z.1, V)).1)) :
    Measurable (DelTransportIncrement D p V V' T) := by
  classical
  have hm : MeasurableSet (chart D.tests.τ : Set (Config g.X 3)) :=
    (CompactLocalCentres.isOpen_chart (n := 3) (R := g.fine) D.tests.τ).measurableSet
  set U' : Config g.X 3 → ℝ := (chart D.tests.τ).piecewise D.incoming.U (fun _ => 0) with hU'
  have hU'm : Measurable U' := hU.measurable_piecewise continuousOn_const hm
  have h : DelTransportIncrement D p V V' T = fun z =>
      if (Collection.undo z.2 (z.1, V)).1 ∈ chart D.tests.τ ∧
          T (Collection.undo z.2 (z.1, V)).1 ∈ chart D.tests.τ then
        U' (T (Collection.undo z.2 (z.1, V)).1) - U' (Collection.undo z.2 (z.1, V)).1 +
          g.Wzero D.φ (T z.1) V' - g.Wzero D.φ z.1 V
      else 0 := by
    funext z
    unfold DelTransportIncrement
    dsimp only
    split_ifs with h
    · rw [hU', Set.piecewise_eq_of_mem _ _ _ h.1, Set.piecewise_eq_of_mem _ _ _ h.2]
    · rfl
  rw [h]
  refine Measurable.ite ((hX hm).inter ((hT.comp hX) hm)) ?_ measurable_const
  exact (((hU'm.comp (hT.comp hX)).sub (hU'm.comp hX)).add
    ((measurable_Wzero D.φ V').comp (hT.comp measurable_fst))).sub
    ((measurable_Wzero D.φ V).comp measurable_fst)

/-- The transport of the joint draw on the restriction. -/
theorem transport (F₀ : DelPairedReverse.StepFacts D p)
    (hU : ContinuousOn D.incoming.U (chart D.tests.τ)) (hZm : Measurable D.Z)
    (hfin : IsFiniteMeasure (p.weights ∅).reference)
    (hw : Measurable (Function.uncurry (p.weights ∅).weight))
    (hI : 0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V)
    (hI' : 0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V')
    (hshape : ∀ x, g.index x ∈ P₀ →
      ‖(O x).toContinuousLinearEquiv.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (Amb 3)‖ = dist (S V x) (S V' x))
    (hmp : MeasurePreserving (rotField O) (productUnif g.X 3) (productUnif g.X 3))
    {eps : ℝ}
    (hosc : ∀ z z', 0 < DelJointCut p F (S V) χ v z → 0 < DelJointCut p F (S V) χ v z' →
      (z.1, V) ∈ p.output → (z'.1, V) ∈ p.output →
      p.active ∅ (z.1, V) z.2 → p.active ∅ (z'.1, V) z'.2 →
      |DelTransportIncrement D p V V' (rotEquiv O) z -
        DelTransportIncrement D p V V' (rotEquiv O) z'| ≤ eps / 16) :
    ∃ a : ℝ, DelRestrictedTransport D p S V V' P₀ F eps v χ (rotEquiv O) a := by
  have := hfin
  set T := rotEquiv O with hTdef
  have hT : Measurable T := (continuous_rotField O).measurable
  have hTs : Measurable T.symm := (continuous_rotField fun x => (O x).symm).measurable
  set ψ := DelJointCut p F (S V) χ v with hψ
  have hψm : Measurable ψ :=
    (DelPairedReverse.measurable_cut p F χ v).comp (measurable_const.prodMk measurable_id)
  have hψ0 : ∀ z, 0 ≤ ψ z := fun z => (DelPairedReverse.cut_bounds p F (S V) χ v z).1
  have hXm : Measurable (fun z : Config g.X 3 × p.Collection =>
      (Collection.undo z.2 (z.1, V)).1) :=
    F₀.undoM.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hinc : Measurable (DelTransportIncrement D p V V' T) :=
    measurable_increment hU T hT hXm
  set a := Real.log (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V') -
    Real.log (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V) with ha
  refine ⟨a, hT, hTs, hψm, hinc, fun x => ?_, ?_, ?_, hosc⟩
  · split_ifs with hx
    · exact ⟨O x, congrArg Subtype.val (H.move x hx), hshape x hx, fun q => rfl⟩
    · exact fun q => H.fixed x hx (q x)
  · rw [ae_withDensity_iff hψm.ennreal_ofReal]
    filter_upwards [F₀.good V H.V_mem H.V_cut] with z hz hψz
    have hpos : 0 < ψ z := by
      by_contra h
      exact hψz (ENNReal.ofReal_of_nonpos (le_of_not_gt h))
    have h := H.undo_eq hz.2.2.1 (DelPairedReverse.cut_avoid hpos) z.1
    exact congrArg Prod.fst h
  · have hk : Measurable (jointDensity D p V) :=
      measurable_jointDensity D p V H.valid hU hZm hfin hw
    have hk' : Measurable (jointDensity D p V') :=
      measurable_jointDensity D p V' H.valid hU hZm hfin hw
    have := probability_productUnif g.X
    let TM : Config g.X 3 ≃ᵐ Config g.X 3 :=
      { toEquiv := T, measurable_toFun := hT, measurable_invFun := hTs }
    let E := TM.prodCongr (MeasurableEquiv.refl p.Collection)
    have hE : MeasurePreserving E ((productUnif g.X 3).prod (p.weights ∅).reference)
        ((productUnif g.X 3).prod (p.weights ∅).reference) :=
      MeasurePreserving.prod (show MeasurePreserving TM _ _ from hmp)
        (MeasurePreserving.id _)
    have hmv : (fun z : Config g.X 3 × p.Collection => (T z.1, z.2)) = E := rfl
    have hφ : Measurable (fun z : Config g.X 3 × p.Collection =>
        ENNReal.ofReal ((ψ ∘ fun z => (T.symm z.1, z.2)) z *
          Real.exp (a + D.b * DelTransportIncrement D p V V' T (T.symm z.1, z.2)))) := by
      have hum : Measurable (fun z : Config g.X 3 × p.Collection => (T.symm z.1, z.2)) :=
        (hTs.comp measurable_fst).prodMk measurable_snd
      exact ((hψm.comp hum).mul (Real.measurable_exp.comp
        (measurable_const.add ((hinc.comp hum).const_mul _)))).ennreal_ofReal
    rw [jointDraw_eq D p V H.valid hU hZm hfin hw, jointDraw_eq D p V' H.valid hU hZm hfin hw,
      ← withDensity_mul _ hk hψm.ennreal_ofReal, hmv, map_withDensity_preserving E hE,
      ← withDensity_mul _ hk' hφ]
    refine congrArg _ (funext fun z => ?_)
    obtain ⟨q', γ⟩ := z
    obtain ⟨q, rfl⟩ := T.surjective q'
    have hs : E.symm (T q, γ) = (q, γ) := Prod.ext (T.symm_apply_apply q) rfl
    simp only [Pi.mul_apply, Function.comp_apply, hs, T.symm_apply_apply]
    rcases (hψ0 (q, γ)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, ENNReal.ofReal_zero, mul_zero, mul_zero]
    have h := H.density_identity hpos T (fun _ => rfl) hI hI'
    change jointDensity D p V (q, γ) = jointDensity D p V' (T q, γ) * _ at h
    rw [h, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp _)]

end PairFacts

end SigmaModel.DelReverseDensity
