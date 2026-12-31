module

public import Phi44.Proofs.Foundations.GPPS.Limit.OrientedBonds
public import Phi44.Proofs.Foundations.GPPS.Limit.MixingEvents

/-! # Translation of exact lattice assignments -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

open GPPS

@[expose] public def moveEdge (a : Site) : Edge (Option Site) → Edge (Option Site) :=
  Sym2.map (Option.map (· + a))

public theorem moveEdge_neg (a : Site) (e : Edge (Option Site)) :
    moveEdge (-a) (moveEdge a e) = e := by
  induction e using Sym2.ind with
  | h x y =>
    cases x <;> cases y <;> simp [moveEdge, add_assoc]

@[expose] public def edgeTranslation (a : Site) : Edge (Option Site) ≃ Edge (Option Site) :=
  ⟨moveEdge a, moveEdge (-a), moveEdge_neg a, fun e => by simpa only [neg_neg] using moveEdge_neg (-a) e⟩

@[expose] public def orientedTranslation (a : Site) : (Site × Fin 4) ≃ Site × Fin 4 :=
  Equiv.prodCongr (Equiv.addRight a) (Equiv.refl _)

@[expose] public def shiftBonds (a : Site) (E : Finset (Site × Fin 4)) : Finset (Site × Fin 4) :=
  E.map (orientedTranslation a).toEmbedding

public theorem positiveBond_shift (a : Site) (e : Site × Fin 4) :
    positiveBond (orientedTranslation a e) = moveEdge a (positiveBond e) := by
  change s(some (e.1 + a), some (e.1 + a + unitVec e.2)) =
    s(some (e.1 + a), some (e.1 + unitVec e.2 + a))
  rw [add_right_comm e.1 a (unitVec e.2)]

@[expose] public noncomputable def translatedAssignment (a : Site)
    (n : Current (Option Site)) : Current (Option Site) :=
  n.embDomain (edgeTranslation a).toEmbedding

public theorem translatedAssignment_apply (a : Site) (n : Current (Option Site))
    (e : Edge (Option Site)) : translatedAssignment a n (moveEdge a e) = n e :=
  Finsupp.embDomain_apply_self (edgeTranslation a).toEmbedding n e

public theorem shifted_assignment_supported (a : Site) {E : Finset (Site × Fin 4)}
    {n : Current (Option Site)} (hn : ∀ e, n e ≠ 0 → e ∈ E.image positiveBond) :
    ∀ e, translatedAssignment a n e ≠ 0 → e ∈ (shiftBonds a E).image positiveBond := by
  intro e he
  let e' := moveEdge (-a) e
  have h : moveEdge a e' = e := (edgeTranslation a).apply_symm_apply e
  rw [← h, translatedAssignment_apply] at he
  obtain ⟨p, hp, hp'⟩ := Finset.mem_image.mp (hn e' he)
  exact Finset.mem_image.mpr ⟨orientedTranslation a p, Finset.mem_map.mpr ⟨p, hp, rfl⟩,
    (positiveBond_shift a p).trans ((congrArg (moveEdge a) hp').trans h)⟩

public theorem orientedWeight_shift (a : Site) (E : Finset (Site × Fin 4)) (n : Current (Option Site)) :
    orientedWeight (shiftBonds a E) (translatedAssignment a n) = orientedWeight E n := by
  unfold orientedWeight shiftBonds
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro e _
  change ((translatedAssignment a n (positiveBond (orientedTranslation a e))).factorial : ℝ)⁻¹ = _
  rw [positiveBond_shift, translatedAssignment_apply]

public theorem orientedTest_shift (a : Site) (E : Finset (Site × Fin 4))
    (n : Current (Option Site)) (φ : Field) :
    orientedTest (shiftBonds a E) (translatedAssignment a n) φ =
      orientedTest E n (shiftField a φ) := by
  have hb (e : Site × Fin 4) : bondValue (orientedTranslation a e) φ = bondValue e (shiftField a φ) := by
    change φ (e.1 + a) * φ (e.1 + a + unitVec e.2) = φ (e.1 + a) * φ (e.1 + unitVec e.2 + a)
    rw [add_right_comm e.1 a (unitVec e.2)]
  unfold orientedTest weakeningLog shiftBonds
  rw [Finset.prod_map, Finset.sum_map]
  congr 1
  · apply Finset.prod_congr rfl
    intro e _
    change bondValue (orientedTranslation a e) φ ^
      translatedAssignment a n (positiveBond (orientedTranslation a e)) = _
    rw [positiveBond_shift, translatedAssignment_apply, hb]
  · congr 2
    exact Finset.sum_congr rfl fun e _ => by simpa only [one_mul, bondValue, Equiv.toEmbedding_apply] using hb e

public theorem oriented_atom_preimage (a : Site) (E : Finset (Site × Fin 4))
    (n m : Current (Option Site)) :
    shiftTangled a ⁻¹' {q | q.1 ∈ bareAtom (E.image positiveBond) n m} =
      {q | q.1 ∈ bareAtom ((shiftBonds a E).image positiveBond)
        (translatedAssignment a n) (translatedAssignment a m)} := by
  classical
  ext q
  have H (k : Current (Option Site)) (l : Edge (Option Site) → ℕ) :
      (∀ e ∈ E.image positiveBond, l (moveEdge a e) = k e) ↔
        ∀ e ∈ (shiftBonds a E).image positiveBond, l e = translatedAssignment a k e := by
    simp only [shiftBonds, Finset.mem_image, Finset.mem_map]
    constructor
    · rintro h _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
      change l (positiveBond (orientedTranslation a e)) =
        translatedAssignment a k (positiveBond (orientedTranslation a e))
      rw [positiveBond_shift, translatedAssignment_apply]
      exact h _ ⟨e, he, rfl⟩
    · rintro h _ ⟨e, he, rfl⟩
      have hh := h _ ⟨orientedTranslation a e, ⟨e, he, rfl⟩, rfl⟩
      rwa [positiveBond_shift, translatedAssignment_apply] at hh
  exact and_congr (H n q.1.1) (H m q.1.2)

/-- Fixed finite bond patterns and a moved finite pattern are disjoint
outside a finite set of translations. -/
public theorem eventually_disjoint_shiftBonds (E F : Finset (Site × Fin 4)) :
    ∀ᶠ a : Site in cofinite, Disjoint E (shiftBonds a F) := by
  classical
  let bad := E.biUnion fun e => F.image fun f => e.1 - f.1
  filter_upwards [bad.eventually_cofinite_notMem] with a ha
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨f, hf, h⟩ := Finset.mem_map.mp hf
  have h' : f.1 + a = e.1 := congrArg Prod.fst h
  exact ha (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image.mpr ⟨f, hf, by
    rw [← h', add_sub_cancel_left]⟩⟩)

end Phi44.Proofs.GPPSLimit
