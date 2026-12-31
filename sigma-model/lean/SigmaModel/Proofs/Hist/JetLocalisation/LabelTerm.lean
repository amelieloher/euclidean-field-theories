module

public import SigmaModel.Proofs.Hist.JetLocalisation.LabelTransport

/-! Express the short insertion integral in the original occurrence labels, P2:L2278–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m k : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {E L : Set d.Word} {r : State X Y n}

@[expose] noncomputable def exponentialPolynomial
    (f : State X Y n → ℝ) (r : State X Y n) (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) (A : Finset (Fin m)) : ℝ :=
  ∑ Q : Finpartition A, ∏ K ∈ Q.parts, subsetJet f r I v K

theorem exponentialPolynomial_map (e : Fin k ↪o Fin m) (A : Finset (Fin k))
    (f : State X Y n → ℝ) :
    exponentialPolynomial f r (I ∘ e) (v ∘ e) A =
      exponentialPolynomial f r I v (A.map e.toEmbedding) := by
  unfold exponentialPolynomial
  refine Fintype.sum_equiv (partitionMapEquiv e.toEmbedding A) _ _ fun Q => ?_
  simp only [subsetJet_reindex, mapPartition, partitionMapEquiv, Equiv.coe_fn_mk]
  rw [Finset.prod_image]
  exact fun _ _ _ _ h => Finset.map_injective _ h

/-- The integrand on two specified label sets, for the exponent and the inserted weights. -/
@[expose] noncomputable def labelledIntegrand (E L : Set d.Word) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (γ : d.Collection)
    (A : Finset (Fin m)) {T : Finset (Fin m)} (P : Finpartition T)
    (g : P.parts → d.Word) : ℝ := by
  classical
  exact if insertionAllowed d g E L r I γ then
    Real.exp (d.exponent r (insertMany d g γ) - d.exponent r γ) *
      exponentialPolynomial (fun z => d.exponent z (insertMany d g γ)) r I v A *
      ∏ K : P.parts, subsetJet (d.localWeight (g K)) r I v K.val
    else 0

omit [NeZero R] in
theorem labelledIntegrand_map (e : Fin k ↪o Fin m) (γ : d.Collection)
    (A T : Finset (Fin k)) (P : Finpartition T)
    (g : (mapPartition e.toEmbedding P).parts → d.Word) :
    labelledIntegrand E L r (I ∘ e) (v ∘ e) γ A P (g ∘ mapPartEquiv e.toEmbedding P) =
      labelledIntegrand E L r I v γ (A.map e.toEmbedding) (mapPartition e.toEmbedding P) g := by
  classical
  let p := mapPartEquiv e.toEmbedding P
  have hp (K : P.parts) : jetSites d (I ∘ e) K.val = jetSites d I (p K).val :=
    jetSites_reindex e.toEmbedding I K.val
  have hdom :
      insertionAllowed d (g ∘ p) E L r (I ∘ e) γ ↔ insertionAllowed d g E L r I γ := by
    unfold insertionAllowed
    simp only [Function.comp_apply, hp]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨fun i => ?_, fun i j hn => ?_⟩
      · simpa only [Equiv.apply_symm_apply] using h₁ (p.symm i)
      · simpa only [Equiv.apply_symm_apply] using h₂ (p.symm i) (p.symm j)
          (fun h => hn (p.symm.injective h))
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun i => h₁ (p i), fun i j hn => h₂ (p i) (p j) (fun h => hn (p.injective h))⟩
  unfold labelledIntegrand
  rw [hdom]
  split_ifs with hg
  · rw [insertMany_reindex p g γ (fun i => (hg.1 i).1) hg.2, exponentialPolynomial_map]
    congr 1
    exact Fintype.prod_equiv p _ _ (fun K => subsetJet_reindex e _ _ _ _ K.val)
  · rfl

@[expose] noncomputable def labelledTerm (E L : Set d.Word) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (γ : d.Collection)
    (A : Finset (Fin m)) {T : Finset (Fin m)} (P : Finpartition T) : ℝ :=
  ∫ g, labelledIntegrand E L r I v γ A P g
    ∂Measure.pi (fun _ : P.parts => historyReference (rules := d.rules) (budget := d.budget) d.cap)

omit [NeZero R] in
theorem labelledTerm_map (e : Fin k ↪o Fin m) (γ : d.Collection)
    (A T : Finset (Fin k)) (P : Finpartition T)
    (hfin : IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)) :
    labelledTerm E L r (I ∘ e) (v ∘ e) γ A P =
      labelledTerm E L r I v γ (A.map e.toEmbedding) (mapPartition e.toEmbedding P) := by
  unfold labelledTerm
  let μ := historyReference (rules := d.rules) (budget := d.budget) d.cap
  let p := mapPartEquiv e.toEmbedding P
  let ep := MeasurableEquiv.piCongrLeft
    (fun _ : (mapPartition e.toEmbedding P).parts => d.Word) p
  have hmp : MeasurePreserving ep (Measure.pi (fun _ : P.parts => μ))
      (Measure.pi (fun _ : (mapPartition e.toEmbedding P).parts => μ)) :=
    measurePreserving_piCongrLeft (fun _ => μ) p
  rw [← hmp.integral_comp' (labelledIntegrand E L r I v γ
    (A.map e.toEmbedding) (mapPartition e.toEmbedding P))]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have he : ep g ∘ p = g := by funext K; simp [ep, MeasurableEquiv.piCongrLeft]
  dsimp only
  rw [← labelledIntegrand_map e γ A T P (ep g), he]

end SigmaModel.HistoryJetLocalisation
