module

public import SigmaModel.Statements.Step.Contract
public import SigmaModel.Proofs.Exp.Tests.SelectionTests
public import SigmaModel.Proofs.Tools.Place.Stencil
public import SigmaModel.Proofs.Exp.Integrands.Incoming
public import SigmaModel.Proofs.Exp.MarkedJet.Smooth
public import SigmaModel.Proofs.Exp.Invariant.Sample
public import SigmaModel.Proofs.Exp.CentreChords.AffineLocal

/-! The single smooth label in the background logarithm (L1799–L1804). -/

public section

namespace SigmaModel.StepTail

open Classical Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem ursell_one (H : SimpleGraph (Fin 1)) : ursell H = 1 := by
  classical
  have hH : H = ⊥ := by
    apply SimpleGraph.ext
    funext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    simp
  subst H
  simp [ursell, SimpleGraph.edgeFinset, Fin.eq_zero, Relation.ReflTransGen.refl]

/-- The length-one tuple carrying one old smooth label. -/
private noncomputable def singleTuple (_X : StepOn 𝕜 n G G') (Y : G') (R : Finset G') :
    Tuple (Finset (StepLabel G G')) :=
  ⟨0, fun _ => {StepLabel.term .smooth Y R 0}⟩

private theorem base_single (Y : G') (R : Finset G') :
    X.selections.IsBase {StepLabel.term .smooth Y R 0} := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · unfold connected
    rw [SimpleGraph.connected_iff]
    constructor
    · intro a b
      have he : a = b := Subtype.ext (by
        have ha := a.property
        have hb := b.property
        simpa using (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
      exact he ▸ SimpleGraph.Reachable.refl _
    · exact ⟨⟨StepLabel.term .smooth Y R 0, by simp⟩⟩
  · change X.ValidSel {StepLabel.term .smooth Y R 0}
    constructor <;> simp
    aesop
  · simp [Selections.outsOf, StepOn.selections, StepLabel.outs]

private theorem single_summand (Y o : G') (R P : Finset G') (E : Finset (EdgeOf G'))
    (V : Config G' n) :
    X.selections.smoothSummand X.T'
        (fun c => ∃ a B, c = singleTuple X a B) Y P E (singleTuple X o R) V =
      if o = Y ∧ X.supp (.term .smooth o R 0) = P ∧ E = X.T'.bondsIn P then
        X.weightIn P {StepLabel.term .smooth o R 0} V else 0 := by
  classical
  let l : StepLabel G G' := .term .smooth o R 0
  have hs : X.selections.tupleSupp (singleTuple X o R) = X.supp l := by
    change (Finset.univ : Finset (Fin 1)).biUnion (fun _ => X.selections.support {l}) = _
    simp [Selections.support, supportUnion, StepOn.selections]
  have hg : X.selections.tupleGraphOf X.T' (singleTuple X o R) =
      X.T'.bondsIn (X.supp l) := by
    change (Finset.univ : Finset (Fin 1)).biUnion (fun _ => X.selections.graph X.T' {l}) = _
    simp [Selections.graph, StepOn.selections]
  have ha : X.selections.tupleAnchor (singleTuple X o R) Y =
      if o = Y then 1 else 0 := by
    change (∑ _ : Fin 1, ∑ a ∈ ({l} : Finset _), X.anchor a Y) /
      ∑ _ : Fin 1, (({l} : Finset _).card : ℝ) = _
    simp [l, StepOn.anchor]
  have hw : X.selections.tupleWeight (singleTuple X o R) V =
      X.weightIn (X.supp l) {l} V := by
    change (((((1 : ℕ).factorial : ℝ)⁻¹ *
      ursell (tupleGraph X.selections.support (singleTuple X o R))) : ℝ) : 𝕜) *
      (∏ _ : Fin 1, X.selections.weight {l} V) = _
    rw [show ursell (tupleGraph X.selections.support (singleTuple X o R)) = 1 from
      ursell_one _]
    simp [StepOn.selections, supportUnion]
  have hb : ∀ i, X.selections.IsBase ((singleTuple X o R).2 i) :=
    fun _ => base_single X o R
  simp only [Selections.smoothSummand, hb, hs, hg, ha, hw]
  have hex : ∃ a B, singleTuple X o R = singleTuple X a B := ⟨o, R, rfl⟩
  simp only [hex, true_and]
  by_cases h : X.supp l = P
  · rw [h]
    by_cases ho : o = Y <;> simp [ho, eq_comm, l]
  · simp [h, l]

private theorem place_le_support (l : StepLabel G G') : X.place l ⊆ X.supp l := by
  classical
  intro Y hY
  unfold StepOn.supp wide
  refine Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_image.mpr
    ⟨X.T'.lift Y, ?_, X.T'.proj_lift Y⟩⟩
  unfold planeBall
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    simp
  · intro i
    simp
  · rw [sub_self]
    simp [euclNorm]
    split <;> positivity

private theorem singleTuple_inj {Y Z : G'} {R S : Finset G'}
    (h : singleTuple X Y R = singleTuple X Z S) : Y = Z ∧ R = S := by
  classical
  have he := congrArg (fun c : Tuple (Finset (StepLabel G G')) =>
    c.2 ⟨0, Nat.zero_lt_succ _⟩) h
  simpa [singleTuple] using he

/-- Only length-one tuples with the indicated anchor and output graph contribute. -/
theorem singles_sum (Y : G') (P : Finset G') (E : Finset (EdgeOf G')) (V : Config G' n)
    (hV : ∀ f ∈ E, ‖X.T'.diff V f‖ < 4 * X.u') :
    X.smoothSingles Y P E V =
      if E = X.T'.bondsIn P then
        -∑ R ∈ P.powerset.filter (fun R => X.supp (.term .smooth Y R 0) = P),
          X.weightIn P {StepLabel.term .smooth Y R 0} V else 0 := by
  classical
  unfold StepOn.smoothSingles Selections.smoothPart
  rw [ite_eq_left hV]
  let S := P.powerset.image (singleTuple X Y)
  have hsel : (fun c : Tuple (Finset (StepLabel G G')) =>
      ∃ o R, c = ⟨0, fun _ => {StepLabel.term .smooth o R 0}⟩) =
      (fun c => ∃ o R, c = singleTuple X o R) := rfl
  rw [hsel]
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_image (fun R _ R' _ h => (singleTuple_inj X h).2)]
    simp only [single_summand, true_and]
    by_cases hE : E = X.T'.bondsIn P
    · simp only [hE, and_true, ite_true, Finset.sum_filter]
    · simp [hE]
  · intro c hc
    by_cases he : ∃ o R, c = singleTuple X o R
    · obtain ⟨o, R, rfl⟩ := he
      rw [single_summand]
      split
      · rename_i h
        obtain ⟨rfl, hR, _⟩ := h
        exfalso
        apply hc
        apply Finset.mem_image.mpr
        refine ⟨R, Finset.mem_powerset.mpr ?_, rfl⟩
        intro a ha
        have hp := place_le_support X (.term .smooth o R 0)
          (show a ∈ X.place (.term .smooth o R 0) by simp [StepOn.place, ha])
        rwa [hR] at hp
      · rfl
    · simp [Selections.smoothSummand, he]

open MeasureTheory

private theorem near_empty (t : ℝ) (a : Lattice) : ¬ X.Near ∅ t a := by
  simp [StepOn.Near, IsNear]

private theorem weight_single (Y : G') (R P : Finset G') (V : Config G' n)
    (hn : 0 < n) (hP : X.supp (.term .smooth Y R 0) = P)
    (hV : ∀ e ∈ X.T'.bondsIn P, ‖X.T'.diff V e‖ < 4 * X.u') :
    X.weightIn P {StepLabel.term .smooth Y R 0} V =
      ∫ Z, ((X.att ⟨P, ∅, V, X.sample P ∅ V (fun y => X.parent V y) Z⟩
        (insert Y R) : ℝ) : 𝕜) *
        X.smoothExp ⟨P, ∅, V, X.sample P ∅ V (fun y => X.parent V y) Z⟩ Y R
        ∂X.noise n P ∅ := by
  classical
  let l : StepLabel G G' := .term .smooth Y R 0
  have hGood : X.GoodOutput {l} V := by
    intro a ha e he _
    rw [Finset.mem_singleton.mp ha, hP] at he
    exact hV _ he
  have hpattern : StepOn.patternOf ({l} : Finset _) = ∅ := by
    simp [StepOn.patternOf, StepLabel.marks, l]
  have hd : X.drawn P ∅ = ∅ := by simp [StepOn.drawn, near_empty X]
  have hf : X.fixed P ∅ = ∅ := by simp [StepOn.fixed, near_empty X]
  let : IsEmpty (X.drawn P ∅) := by rw [hd]; infer_instance
  let : IsEmpty (X.fixed P ∅) := by rw [hf]; infer_instance
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif (X.fixed P ∅) n) := by
    unfold productUnif
    infer_instance
  change X.weightIn P {l} V = _
  unfold StepOn.weightIn
  rw [ite_eq_left hGood]
  rw [hpattern]
  have hs (η : Config (X.fixed P ∅) n) : η = fun y : X.fixed P ∅ => X.parent V y :=
    funext fun y => isEmptyElim y
  have hi (A : G' → Option Lattice) (q : Config G n) :
      X.integrand P {l} V A q =
        ((X.att ⟨P, ∅, V, q⟩ (insert Y R) : ℝ) : 𝕜) *
          X.smoothExp ⟨P, ∅, V, q⟩ Y R := by
    unfold StepOn.integrand
    simp only [hpattern, Finset.prod_singleton]
    rw [MarkedJets.marked_empty X _ _ _ rfl]
    simp [StepOn.factor, StepOn.place, StepOn.powerPart, StepOn.expo, l]
  simp only [hi]
  have he : (fun η : Config (X.fixed P ∅) n =>
      ∫ Z, ((X.att ⟨P, ∅, V, X.sample P ∅ V η Z⟩ (insert Y R) : ℝ) : 𝕜) *
        X.smoothExp ⟨P, ∅, V, X.sample P ∅ V η Z⟩ Y R ∂X.noise n P ∅) =
      fun _ => ∫ Z, ((X.att ⟨P, ∅, V, X.sample P ∅ V (fun y => X.parent V y) Z⟩
        (insert Y R) : ℝ) : 𝕜) *
        X.smoothExp ⟨P, ∅, V, X.sample P ∅ V (fun y => X.parent V y) Z⟩ Y R
          ∂X.noise n P ∅ := by
    funext η
    rw [hs η]
  simp only [he, integral_const, probReal_univ, one_smul]
  have : Unique (X.drawn P ∅ → Option X.g.block) := inferInstance
  simp

private theorem masked_integrable {r : ℕ} {δ : ℝ}
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ) (hu : 0 < X.u)
    (P R : Finset G') (V : Config G' n) (x : G) (Q : Finset G) (E : Finset (EdgeOf G)) :
    Integrable (fun Z =>
      let q := X.sample P ∅ V (fun y => X.parent V y) Z
      let s : StepState n G G' := ⟨P, ∅, V, q⟩
      ((X.att s R * X.graphMask s E : ℝ) : 𝕜) * X.F x Q E q) (X.noise n P ∅) := by
  classical
  let : IsProbabilityMeasure (X.noise n P ∅) := ExpInvariant.probability_noise X P ∅
  let q : (X.free P ∅ × Fin n → ℝ) → Config G n :=
    X.sample P ∅ V (fun y => X.parent V y)
  have hm : Measurable q :=
    (IntegrandBounded.measurable_sample X P ∅ V).comp (measurable_const.prodMk measurable_id)
  open IntegrandBounded BoundedMeasurable in
  have hb : BoundedMeasurable (fun q : Config G n =>
      ((X.att ⟨P, ∅, V, q⟩ R * X.graphMask ⟨P, ∅, V, q⟩ E : ℝ) : 𝕜) *
        X.F x Q E q) := by
    have he : (fun q : Config G n =>
        ((X.att ⟨P, ∅, V, q⟩ R * X.graphMask ⟨P, ∅, V, q⟩ E : ℝ) : 𝕜) *
          X.F x Q E q) = fun q =>
        ((X.att ⟨P, ∅, V, q⟩ R * X.graphMask ⟨P, ∅, V, q⟩ E : ℝ) : 𝕜) *
          (if X.T.Short X.u E q then X.F x Q E q else 0) := by
      funext q
      split_ifs with h
      · rfl
      · simp [graphMask_zero X P ∅ V hu h]
    rw [he]
    exact ((bm_att X P ∅ V R).mul (bm_graphMask X P ∅ V E)).ofReal.mul
      (bm_smoothTerm X hF hu x Q E)
  obtain ⟨M, hM⟩ := hb.2
  exact Integrable.of_bound (hb.1.comp hm).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun Z => hM (q Z))

theorem weight_expand {r : ℕ} {δ : ℝ}
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ) (hu : 0 < X.u)
    (Y : G') (R P : Finset G') (V : Config G' n)
    (hn : 0 < n) (hP : X.supp (.term .smooth Y R 0) = P)
    (hV : ∀ e ∈ X.T'.bondsIn P, ‖X.T'.diff V e‖ < 4 * X.u') :
    -X.weightIn P {StepLabel.term .smooth Y R 0} V =
      ∑ x ∈ X.sites {Y},
        ∑ Q ∈ (X.sites R).powerset.filter (fun Q => blocksOf X.g X.T X.T' Q = R),
          ∑ E ∈ (X.edges R).powerset, ∫ Z,
            let q := X.sample P ∅ V (fun y => X.parent V y) Z
            let s : StepState n G G' := ⟨P, ∅, V, q⟩
            ((X.att s (insert Y R) * X.graphMask s E : ℝ) : 𝕜) * X.F x Q E q
              ∂X.noise n P ∅ := by
  classical
  let q := X.sample P ∅ V (fun y => X.parent V y)
  let s := fun Z => (StepState.mk P ∅ V (q Z) : StepState n G G')
  let f := fun x Q E Z =>
    ((X.att (s Z) (insert Y R) * X.graphMask (s Z) E : ℝ) : 𝕜) * X.F x Q E (q Z)
  let A := X.sites {Y}
  let B := (X.sites R).powerset.filter (fun Q => blocksOf X.g X.T X.T' Q = R)
  let C := (X.edges R).powerset
  have hi (x Q E) : Integrable (f x Q E) (X.noise n P ∅) :=
    masked_integrable X hF hu P (insert Y R) V x Q E
  have hE (x Q) : Integrable (fun Z => ∑ E ∈ C, f x Q E Z) (X.noise n P ∅) :=
    integrable_finsetSum C fun E _ => hi x Q E
  have hQ (x) : Integrable (fun Z => ∑ Q ∈ B, ∑ E ∈ C, f x Q E Z) (X.noise n P ∅) :=
    integrable_finsetSum B fun Q _ => hE x Q
  calc
    _ = ∫ Z, ∑ x ∈ A, ∑ Q ∈ B, ∑ E ∈ C, f x Q E Z ∂X.noise n P ∅ := by
      rw [weight_single X Y R P V hn hP hV, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [] with Z
      simp only [StepOn.smoothExp, mul_neg, neg_neg, Finset.mul_sum, RCLike.ofReal_mul, mul_assoc,
        A, B, C, f, s, q]
    _ = _ := by
      rw [integral_finsetSum A (fun x _ => hQ x)]
      apply Finset.sum_congr rfl
      intro x _
      rw [integral_finsetSum B (fun Q _ => hE x Q)]
      apply Finset.sum_congr rfl
      intro Q _
      exact integral_finsetSum C (fun E _ => hi x Q E)

end SigmaModel.StepTail
