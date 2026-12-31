module

public import SigmaModel.Statements.Hist.Symmetry
public import SigmaModel.Proofs.Hist.Rotation.Transport
public import SigmaModel.Proofs.Hist.Rotation.Invariance
public import SigmaModel.Proofs.Hist.Rotation.Measurable

/-!
# `HistoryRotation`: p.cpt.history, invariance under `O(n)` (P2:L1769, L1864, L2993)

Every rule's mark change `e j` preserves the reference mark law and leaves the pass and
failure densities invariant. It transports words and collections, preserving their reference
measure, and leaves the weight of a collection unchanged. Energy and cutoffs are invariant on
the chart only; the inverse histories at which the weight reads them lie there.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel

namespace HistoryRotation

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

/-- The data of a rotation acting on a step: the changes of marks and the invariances. -/
structure Symm (d : StepData X Y (Site R R) J n) (a : Amb n ≃ₗᵢ[ℝ] Amb n) where
  mark : ∀ j, (d.rules j).Mark ≃ᵐ (d.rules j).Mark
  preserving : ∀ j, MeasurePreserving (mark j) (d.rules j).reference (d.rules j).reference
  pass : ∀ j r, (d.rules j).pass (rotState a r) = (d.rules j).pass r
  fail : ∀ j r m, (d.rules j).fail (rotState a r, mark j m) = (d.rules j).fail (r, m)
  map : ∀ j m (r : State X Y n),
    (d.rules j).map (mark j m) (rotState a r) = rotState a ((d.rules j).map m r)

variable {a : Amb n ≃ₗᵢ[ℝ] Amb n} (s : Symm d a)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem joinState_rot (r : State X Y n) :
    joinState (rotState a r) = rotConfig a (joinState r) := by
  funext z
  cases z <;> rfl

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem invJac_rot (j : J) (m : (d.rules j).Mark) (r : State X Y n) :
    d.invJac j (s.mark j m) (rotState a r) = d.invJac j m r := by
  unfold StepData.invJac
  rw [joinState_rot]
  refine areaJac_rot a (fun q => ?_) _
  have hsplit : splitState (rotConfig a q) = rotState a (splitState q) := (rfl)
  unfold stateMap
  rw [hsplit, symm_rot s.mark a s.map, joinState_rot]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem preTest_rot (g : d.Word) (r : State X Y n) (i : ℕ) :
    d.preTest (mapWord s.mark g) (rotState a r) i = rotState a (d.preTest g r i) := by
  rw [preTest_eq_back, preTest_eq_back, attempts_mapWord, ← List.map_drop,
    back_map s.mark a s.map]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem dens_rot (x : Attempt d.rules) (z : State X Y n) :
    dens d (mapAttempt s.mark x) (rotState a z) = dens d x z := by
  obtain ⟨j, _ | m⟩ := x
  · exact s.pass j z
  · exact s.fail j z m

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem jacobian_rot (g : d.Word) (r : State X Y n) :
    d.jacobian (mapWord s.mark g) (rotState a r) = d.jacobian g r := by
  unfold StepData.jacobian
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [preTest_rot]
  unfold Word.attempt mapWord
  dsimp only
  cases g.2.2 i with
  | inl u => rfl
  | inr m => exact invJac_rot s _ m _

omit [DecidableEq X] [DecidableEq Y] in
/-- The local weight of a history at a state of the chart. The cutoffs are read at its
inverse word, which lies in the chart unless the densities vanish. -/
theorem localWeight_rot {C : ℝ} {P : ℕ} {c₀ cPath : ℝ} (hd : RuleProperties d C P c₀ cPath)
    (hcut : ∀ z, ∀ r ∈ d.chart, d.cutoff z (rotState a r) = d.cutoff z r)
    {g : d.Word} (hg : g.Valid) {r : State X Y n} (hr : r ∈ d.chart) :
    d.localWeight (mapWord s.mark g) (rotState a r) = d.localWeight g r := by
  classical
  unfold StepData.localWeight
  have hc : d.cutoffsFor (mapWord s.mark g) = d.cutoffsFor g := (rfl)
  rw [jacobian_rot, hc, undo_mapWord s.mark a s.map]
  have hprod : (∏ i : Fin g.1.2.1.val, if d.last (mapWord s.mark g) i then 1
        else d.attemptDensity (mapWord s.mark g) (rotState a r) i) =
      ∏ i : Fin g.1.2.1.val, if d.last g i then 1 else d.attemptDensity g r i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hl : d.last (mapWord s.mark g) i ↔ d.last g i := Iff.rfl
    have hden : d.attemptDensity (mapWord s.mark g) (rotState a r) i =
        d.attemptDensity g r i := by
      refine (attemptDensity_eq (mapWord s.mark g) (rotState a r) i).trans
        (Eq.trans ?_ (attemptDensity_eq g r i).symm)
      exact (congrArg₂ (dens d) (attempt_mapWord s.mark g i) (preTest_rot s g r i.val)).trans
        (dens_rot s _ _)
    by_cases h : d.last g i
    · rw [ite_eq_left h, ite_eq_left (hl.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt hl.mp h), hden]
  refine Eq.trans (congrArg (fun t => d.jacobian g r * t *
    ∏ z ∈ d.cutoffsFor g, d.cutoff z (rotState a (g.undo r))) hprod) ?_
  by_cases h0 : (∏ i : Fin g.1.2.1.val, if d.last g i then 1 else d.attemptDensity g r i) = 0
  · rw [h0, mul_zero, zero_mul, zero_mul]
  · have hmem : g.undo r ∈ d.chart := by
      rw [undo_eq_back]
      exact back_mem (fun j mark z hz hm =>
        (hd.descent j mark z (subset_closure hz) (Or.inr hm)).1) hr (pos_of_prod hd hg h0)
    exact congrArg _ (Finset.prod_congr rfl fun z _ => hcut z _ hmem)

omit [DecidableEq X] [DecidableEq Y] in
theorem weight_rot {C : ℝ} {P : ℕ} {c₀ cPath : ℝ} (hd : RuleProperties d C P c₀ cPath)
    (hchart : ∀ r, r ∈ d.chart ↔ rotState a r ∈ d.chart)
    (henergy : ∀ r ∈ d.chart, d.energy (rotState a r) = d.energy r)
    (hcut : ∀ z, ∀ r ∈ d.chart, d.cutoff z (rotState a r) = d.cutoff z r)
    (r : State X Y n) (γ : d.Collection) :
    d.weight ∅ (rotState a r) (mapCollection s.mark γ) = d.weight ∅ r γ := by
  have hloc : r ∈ d.chart → Collection.Valid d.cap γ → ∀ g ∈ memberList γ,
      d.localWeight (mapWord s.mark g) (rotState a r) = d.localWeight g r := by
    intro hr hγ g hg
    obtain ⟨j, hj⟩ := mem_memberList.mp hg
    exact localWeight_rot s hd hcut (hγ.1 j g hj).1.1 hr
  have hact : d.active ∅ (rotState a r) (mapCollection s.mark γ) ↔ d.active ∅ r γ := by
    unfold StepData.active
    rw [← hchart, valid_mapCollection, memberList_mapCollection, List.forall_mem_map]
    refine and_congr_right fun hr => and_congr_right fun hγ => forall₂_congr fun g hg => ?_
    rw [hloc hr hγ g hg]
    simp only [Set.mem_empty_iff_false]
  unfold StepData.weight
  by_cases h : d.active ∅ r γ
  · rw [ite_eq_left h, ite_eq_left (hact.mpr h)]
    unfold StepData.exponent
    rw [undo_mapCollection s.mark a s.map, henergy _ (undo_mem_chart hd h), henergy r h.1,
      memberList_mapCollection, List.map_map]
    congr 2
    exact List.map_congr_left fun g hg => hloc h.1 h.2.1 g hg
  · rw [ite_eq_right h, ite_eq_right (mt hact.mp h)]

end HistoryRotation

open HistoryRotation in
theorem HistoryRotation.proof : HistoryRotation.Stmt := by
  intro n _ C P c₀ cPath _ _ _ R _ _ X Y J _ _ _ _ _ _ d hd _ hrot a rot hchart hout henergy
    hcut
  have hrot_eq : rot = rotState (X := X) (Y := Y) a := (rfl)
  clear_value rot
  subst hrot_eq
  have hmarks : ∀ j, ∃ e : (d.rules j).Mark ≃ᵐ (d.rules j).Mark,
      MeasurePreserving e (d.rules j).reference (d.rules j).reference ∧
      (∀ r, (d.rules j).pass (rotState a r) = (d.rules j).pass r) ∧
      (∀ r m, (d.rules j).fail (rotState a r, e m) = (d.rules j).fail (r, m)) ∧
      ∀ m (r : State X Y n),
        (d.rules j).map (e m) (rotState a r) = rotState a ((d.rules j).map m r) := by
    intro j
    obtain ⟨e, he, h⟩ := hrot j a
    have : BorelSpace (d.rules j).Mark := (hd.normalized j).2.1
    have : IsProbabilityMeasure (d.rules j).reference := (hd.normalized j).1
    obtain ⟨m₀⟩ := nonempty_of_isProbabilityMeasure (d.rules j).reference
    exact ⟨e.toMeasurableEquiv, he, fun r => (h r m₀).1, fun r m => (h r m).2.2.1,
      fun m r => (h r m).2.2.2⟩
  choose e he hpass hfail hmap using hmarks
  let s : Symm d a := ⟨e, he, hpass, hfail, hmap⟩
  have hfin : ∀ j, IsFiniteMeasure (d.rules j).reference := fun j => by
    have : IsProbabilityMeasure (d.rules j).reference := (hd.normalized j).1
    infer_instance
  -- Only the invariance on the chart is used; this step also accepts invariance everywhere.
  have hcutD : ∀ z, ∀ r ∈ d.chart, d.cutoff z (rotState a r) = d.cutoff z r := fun z r hr => by
    solve_by_elim only [hcut, hr]
  have hw := weight_rot s hd hchart henergy hcutD
  have href : MeasurePreserving (collectionEquiv (budget := d.budget) s.mark)
      (d.weights ∅).reference (d.weights ∅).reference :=
    preserving_collection s.mark hfin s.preserving d.cap
  have hZ : ∀ r, d.Z ∅ (rotState a r) = d.Z ∅ r := by
    intro r
    change ∫ γ, d.weight ∅ (rotState a r) γ ∂(d.weights ∅).reference =
      ∫ γ, d.weight ∅ r γ ∂(d.weights ∅).reference
    rw [← href.integral_comp (collectionEquiv s.mark).measurableEmbedding
      (fun γ => d.weight ∅ (rotState a r) γ)]
    exact integral_congr_ae (ae_of_all _ fun γ => hw r γ)
  refine ⟨?_, fun r _ => ⟨hZ r, ?_⟩⟩
  · let Φ : State X Y n ≃ᵐ State X Y n := (configEquiv X a).prodCongr (configEquiv Y a)
    have hΦ : ⇑Φ = rotState a := by
      funext r
      exact Prod.ext (congrFun (coe_configEquiv X a) r.1) (congrFun (coe_configEquiv Y a) r.2)
    have harea : MeasurePreserving Φ d.area d.area :=
      (preserving_config X a).prod (preserving_config Y a)
    have : IsFiniteMeasure d.area := by unfold StepData.area; infer_instance
    have : IsFiniteMeasure (d.weights ∅).reference := by
      have := finite_wordReference (rules := d.rules) (budget := d.budget) hfin
      have : IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
        unfold historyReference
        infer_instance
      change IsFiniteMeasure (collectionReference (rules := d.rules) (budget := d.budget) d.cap)
      unfold collectionReference
      infer_instance
    have hjoint : d.jointLaw.map (Φ.prodCongr (collectionEquiv s.mark)) = d.jointLaw := by
      classical
      unfold StepData.jointLaw
      refine map_withDensity_equiv _ (harea.prod href) _ _ fun z => ?_
      have hz : Φ.prodCongr (collectionEquiv s.mark) z =
          (rotState a z.1, mapCollection s.mark z.2) :=
        Prod.ext (congrFun hΦ z.1) (congrFun (coe_collectionEquiv s.mark) z.2)
      rw [hz]
      dsimp only
      have ho : rotState a z.1 ∈ d.output ↔ z.1 ∈ d.output := (hout z.1).symm
      congr 1
      by_cases h : z.1 ∈ d.output
      · rw [ite_eq_left h, ite_eq_left (ho.mpr h), henergy z.1 (hd.domains.2.2.2.2.2 h), hw]
        simp only [s.pass]
      · rw [ite_eq_right h, ite_eq_right (mt ho.mp h)]
    have hcomp : rotState a ∘ Prod.fst =
        Prod.fst ∘ (Φ.prodCongr (collectionEquiv (budget := d.budget) s.mark)) := by
      rw [← hΦ]
      rfl
    rw [← hΦ, Measure.map_map Φ.measurable measurable_fst, hΦ, hcomp,
      ← Measure.map_map measurable_fst (MeasurableEquiv.measurable _), hjoint]
  · have hlaw : ((d.weights ∅).law r).map (collectionEquiv s.mark) =
        (d.weights ∅).law (rotState a r) := by
      refine map_withDensity_equiv _ href _ _ fun γ => ?_
      change ENNReal.ofReal (d.weight ∅ (rotState a r) (mapCollection s.mark γ) /
        d.Z ∅ (rotState a r)) = ENNReal.ofReal (d.weight ∅ r γ / d.Z ∅ r)
      rw [hw, hZ]
    have hu : ∀ z, Measurable ((d.weights ∅).undo z) := fun z =>
      measurable_fst.comp (measurable_collectionUndo
        (fun j => (hd.normalized j).2.2.2.2.2.1) z)
    have hcomp : (d.weights ∅).undo (rotState a r) ∘ collectionEquiv s.mark =
        rotConfig a ∘ (d.weights ∅).undo r := by
      funext γ
      exact congrArg Prod.fst (undo_mapCollection s.mark a s.map γ r)
    have hm : Measurable (rotConfig a : Config X n → Config X n) :=
      coe_configEquiv X a ▸ (configEquiv X a).measurable
    unfold HistoryWeights.reverse
    rw [← hlaw, Measure.map_map (hu _) (MeasurableEquiv.measurable _), hcomp,
      ← Measure.map_map hm (hu r)]

end SigmaModel
