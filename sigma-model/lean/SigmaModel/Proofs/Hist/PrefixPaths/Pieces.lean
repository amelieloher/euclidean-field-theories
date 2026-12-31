module

public import SigmaModel.Proofs.Hist.PrefixPaths.Fibre
public import SigmaModel.Proofs.Hist.PrefixPaths.Replay

/-! # Domination for one request and its path omission (P2:L1947–1963)

At fixed marks the fractional map transports the input. Integrating the marks
and applying the selected-mark law gives the bound for a measurable cover
piece at the given fraction.
-/

@[expose] public section

namespace SigmaModel.HistoryPrefixPaths

open Compact Hist MeasureTheory HistoryPrefixEndpoints
open scoped ENNReal

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P t : ℕ}

def pathLabels (q : Request (J := J) t) (ht : 1 ≤ t) : List J :=
  (q (lastSlot ht)).1 :: ((List.ofFn q).take (t - 1)).map Prod.fst

omit [Fintype J] [LinearOrder J] in
theorem pathLabels_length (q : Request (J := J) t) (ht : 1 ≤ t) :
    (pathLabels q ht).length = t := by
  simp only [pathLabels, List.length_cons, List.length_map, List.length_take, List.length_ofFn]
  omega

def fractionSet (q : Request (J := J) t) (ht : 1 ≤ t) (s : ℝ) (D : Finset X) :
    Set (State X Y n × HistoryPrefixEndpoints.Marks d q) :=
  {p | p ∈ good d q ∧ pathOmissions d (pathLabels q ht) (fraction q ht s p) = D}

omit [DecidableEq X] [DecidableEq Y] in
theorem measurableSet_fractionSet (hr : RuleProperties d C P c₀ cPath)
    (q : Request (J := J) t) (ht : 1 ≤ t) (s : ℝ) (D : Finset X) :
    MeasurableSet (fractionSet (d := d) q ht s D) := by
  classical
  have he : fractionSet (d := d) q ht s D = good d q ∩
      ⋂ x : X, {p | (x ∈ pathCutoffs d (pathLabels q ht) ∧
        d.cutoff (Sum.inl x) (fraction q ht s p) < 1) ↔ x ∈ D} := by
    ext p
    simp only [fractionSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr_right fun _ => Finset.ext_iff.trans
      (by simp only [pathOmissions, Finset.mem_filter])
  rw [he]
  refine (measurableSet_good hr q).inter (MeasurableSet.iInter fun x => ?_)
  have hm : MeasurableSet {p | d.cutoff (Sum.inl x) (fraction q ht s p) < 1} :=
    measurableSet_lt ((hr.cutoff (Sum.inl x)).1.comp (measurable_fraction hr q ht s))
      measurable_const
  by_cases hA : x ∈ pathCutoffs d (pathLabels q ht)
  · by_cases hD : x ∈ D
    · simpa only [hA, hD, true_and, iff_true] using hm
    · have hm' : MeasurableSet {p | ¬d.cutoff (Sum.inl x) (fraction q ht s p) < 1} := hm.compl
      simpa only [hA, hD, true_and, iff_false] using hm'
  · simp only [hA, false_and]
    exact MeasurableSet.const _

omit [DecidableEq Y] in
private theorem fraction_section (hr : RuleProperties d C P c₀ cPath) (hp : d.hasPaths = true)
    (q : Request (J := J) t) (ht : 1 ≤ t) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (U : Set (Config X n)) (hU : MeasurableSet U) (hU' : Prod.fst '' d.running ⊆ U)
    (D : Finset X) (μ : HistoryPrefixEndpoints.Marks d q) :
    (d.input.restrict {r | (r, μ) ∈ fractionSet (d := d) q ht s D}).map
        (fun r => (fraction q ht s (r, μ)).1) ≤
      ENNReal.ofReal (C ^ t * (Real.exp (C ^ 2 / (2 * cPath)) *
        Real.exp (-c₀ * d.b * (t - 1 : ℕ) - cPath / 2 * d.b * s ^ 2))) •
        d.omittedInputOn U D := by
  let w := (word q μ).take (t - 1)
  have hw : w.length = t - 1 := by
    simp only [w, word, List.length_take, List.length_ofFn]
    omega
  have hlabels : pathLabels q ht = (q (lastSlot ht)).1 :: w.map Sigma.fst := by
    simp only [pathLabels, w, word, List.map_take, List.map_ofFn]
    rfl
  have hf : ∀ a ∈ w, a.2.isSome = true := by
    intro a ha
    have h₁ : a ∈ word q μ := List.mem_of_mem_take ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h₁
    rfl
  have hS : MeasurableSet {r : State X Y n | (r, μ) ∈ fractionSet (d := d) q ht s D} :=
    (measurable_id.prodMk (measurable_const (a := μ))) (measurableSet_fractionSet hr q ht s D)
  have hh := fraction_fibre_le hr hp w hf (q (lastSlot ht)).1 (μ (lastSlot ht))
    hs hs₁ U hU hU' _ hS D ?_
  · simpa only [hw, Nat.sub_add_cancel ht, fraction, state, w] using hh
  · intro r h
    change (r, μ) ∈ good d q ∧ _ at h
    refine ⟨subset_closure h.1.1, ?_, subset_closure (h.1.2 (lastSlot ht)), ?_⟩
    · intro i
      have hh : i.val < t := by omega
      have he : getElem w i.val i.isLt = ⟨(q ⟨i.val, hh⟩).1, some (μ ⟨i.val, hh⟩)⟩ := by
        simp [w, word]
      change Supported (getElem w i.val i.isLt) (runState r (w.take i.val))
      rw [he]
      change (runState r (w.take i.val), μ ⟨i.val, hh⟩) ∈ (d.rules (q ⟨i.val, hh⟩).1).support
      have htake : w.take i.val = (word q μ).take i.val := by
        rw [List.take_take, min_eq_left (show i.val ≤ t - 1 by omega)]
      rw [htake]
      exact subset_closure (h.1.2 ⟨i.val, hh⟩)
    · simpa only [fraction, state, w, hlabels] using h.2

omit [DecidableEq Y] in
theorem fraction_product (hr : RuleProperties d C P c₀ cPath) (hp : d.hasPaths = true)
    (q : Request (J := J) t) (ht : 1 ≤ t) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (U : Set (Config X n)) (hU : MeasurableSet U) (hU' : Prod.fst '' d.running ⊆ U)
    (D : Finset X) :
    ((d.input.prod (markLaw d q)).restrict (fractionSet (d := d) q ht s D)).map
        (fun p => (fraction q ht s p).1) ≤
      ENNReal.ofReal (C ^ t * (Real.exp (C ^ 2 / (2 * cPath)) *
        Real.exp (-c₀ * d.b * (t - 1 : ℕ) - cPath / 2 * d.b * s ^ 2))) •
        d.omittedInputOn U D := by
  have := isProbability_markLaw hr q
  exact map_restrict_prod_le (measurableSet_fractionSet hr q ht s D)
    (measurable_fst.comp (measurable_fraction hr q ht s))
    (Filter.Eventually.of_forall (fraction_section hr hp q ht hs hs₁ U hU hU' D))

variable [∀ j, Nonempty (d.rules j).Mark]

def decodedPoint (q : Request (J := J) t) (z : State X Y n × d.Word) :
    State X Y n × HistoryPrefixEndpoints.Marks d q :=
  (z.1, decode q fun i => d.readRequest (q i) z.2)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_decodedPoint (q : Request (J := J) t) :
    Measurable (decodedPoint (d := d) q) :=
  measurable_fst.prodMk ((measurable_decode q).comp
    (measurable_snd.comp (HistorySelectedMarks.measurable_read d q)))

def fractionEvent (o : PrefixOrder d) (j : J) (q : Request (J := J) t)
    (ht : 1 ≤ t) (s : ℝ) (D : Finset X) : Set (State X Y n × d.Word) :=
  {z | d.requested q z.2 ∧ decodedPoint q z ∈ fractionSet (d := d) q ht s D ∧
    o.path d t j s z = (fraction q ht s (decodedPoint q z)).1}

omit [DecidableEq X] [DecidableEq Y] in
theorem measurableSet_fractionEvent (hr : RuleProperties d C P c₀ cPath)
    (o : PrefixOrder d) (j : J) (q : Request (J := J) t)
    (ht : 1 ≤ t) (s : ℝ) (D : Finset X) (ho : Measurable (o.path d t j s)) :
    MeasurableSet (fractionEvent o j q ht s D) :=
  (HistorySelectedMarks.measurableSet_requested d q).inter
    (((measurable_decodedPoint q) (measurableSet_fractionSet hr q ht s D)).inter
      (measurableSet_eq_fun ho (measurable_fst.comp
        ((measurable_fraction hr q ht s).comp (measurable_decodedPoint q)))))

/-- The cost of one request and one fine cutoff omission at fraction `s`. -/
def fractionCost (C c₀ cPath b : ℝ) (t : ℕ) (s : ℝ) : ℝ :=
  C ^ t * (C ^ t * (Real.exp (C ^ 2 / (2 * cPath)) *
    Real.exp (-c₀ * b * (t - 1 : ℕ) - cPath / 2 * b * s ^ 2)))

omit [DecidableEq Y] in
theorem fraction_piece (hr : RuleProperties d C P c₀ cPath) (hp : d.hasPaths = true)
    (F : Finset (J × ℕ)) (q : Request (J := J) t)
    (hlaw : d.requestLaw F q ≤ ENNReal.ofReal (C ^ t) • (d.input.prod (d.requestReference q)))
    (o : PrefixOrder d) (j : J) (ht : 1 ≤ t) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (ho : Measurable (o.path d t j s)) (U : Set (Config X n))
    (hU : MeasurableSet U) (hU' : Prod.fst '' d.running ⊆ U)
    (D : Finset X) :
    (((d.runLaw F).restrict {z | o.occurs d t j z.2}).restrict
      (fractionEvent o j q ht s D)).map (o.path d t j s) ≤
      ENNReal.ofReal (fractionCost C c₀ cPath d.b t s) • d.omittedInputOn U D := by
  let E := fractionEvent o j q ht s D ∩ {z | o.occurs d t j z.2}
  rw [Measure.restrict_restrict (measurableSet_fractionEvent hr o j q ht s D ho)]
  change ((d.runLaw F).restrict E).map (o.path d t j s) ≤ _
  let L := decodedPoint (d := d) q
  let T := fun p : State X Y n × HistoryPrefixEndpoints.Marks d q => (fraction q ht s p).1
  have hLm : Measurable L := measurable_decodedPoint q
  have hTm : Measurable T := measurable_fst.comp (measurable_fraction hr q ht s)
  have hE : E ⊆ {z | d.requested q z.2} := fun _ h => h.1.1
  have hEvent : E ⊆ fractionEvent o j q ht s D := Set.inter_subset_left
  have heq : ((d.runLaw F).restrict E).map (o.path d t j s) =
      (((d.runLaw F).restrict E).map L).map T := by
    rw [Measure.map_map hTm hLm]
    exact Measure.map_congr ((ae_restrict_mem
      (measurableSet_fractionEvent hr o j q ht s D ho)).filter_mono
        (ae_mono (Measure.restrict_mono hEvent le_rfl)) |>.mono fun z hz => hz.2.2)
  rw [heq]
  have hforward := law_le hr F q (HistorySelectedMarks.measurable_read d q) hlaw E hE
    _ (measurableSet_fractionSet hr q ht s D) L rfl (fun _ hz => hz.1.2.1)
  refine (Measure.map_mono hforward hTm).trans ?_
  rw [Measure.map_smul _ hTm.aemeasurable, fractionCost,
    ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hr.positive.1) _), ← smul_smul]
  refine Measure.le_iff'.2 fun V => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr
  exact Measure.le_iff'.1 (fraction_product hr hp q ht hs hs₁ U hU hU' D) V

end
end SigmaModel.HistoryPrefixPaths

