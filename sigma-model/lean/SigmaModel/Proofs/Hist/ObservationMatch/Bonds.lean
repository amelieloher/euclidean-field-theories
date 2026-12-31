module

public import SigmaModel.Proofs.Moves.PenaltyJets.Bonds
public import SigmaModel.Defs.Compact.Tests

/-!
# Transport of bonds supported in finite site sets

P2:L1769 and P2:L2176. In an induced patch, the unordered endpoints
determine each transported bond, including across a reflection.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPenaltyRegularity

namespace SigmaModel.HistoryObservationMatch

variable {R R' : ℕ} [NeZero R] [NeZero R'] {D : Site R R → Prop} {D' : Site R' R' → Prop}

variable (E : Subtype D ≃ Subtype D')

/-- An adjacency-preserving patch equivalence induces an equivalence of its contained bonds. -/
theorem exists_bond_equiv (hR : 3 ≤ R) (hR' : 3 ≤ R')
    (hE : ∀ x y, siteDist (E x).val (E y).val = 1 ↔ siteDist x.val y.val = 1) :
    ∃ β : {e : Bond R // D e.1 ∧ D e.tip} ≃ {e : Bond R' // D' e.1 ∧ D' e.tip},
      ∀ e, Joins (β e).val (E ⟨e.val.1, e.property.1⟩).val (E ⟨e.val.tip, e.property.2⟩).val := by
  have liftBond {Q T : ℕ} [NeZero Q] [NeZero T] {U : Site Q Q → Prop}
      {V : Site T T → Prop} (f : Subtype U ≃ Subtype V) (hQ : 3 ≤ Q)
      (hf : ∀ x y, siteDist x.val y.val = 1 → siteDist (f x).val (f y).val = 1)
      (e : {e : Bond Q // U e.1 ∧ U e.tip}) :
      ∃ e' : {e : Bond T // V e.1 ∧ V e.tip},
        Joins e'.val (f ⟨e.val.1, e.property.1⟩).val (f ⟨e.val.tip, e.property.2⟩).val := by
    obtain ⟨e', he⟩ := exists_joins
      (hf ⟨e.val.1, e.property.1⟩ ⟨e.val.tip, e.property.2⟩ (siteDist_tip hQ e.val))
    refine ⟨⟨e', ?_⟩, he⟩
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      exact ⟨Subtype.property _, Subtype.property _⟩
  choose β hβ using liftBond E hR (fun x y => (hE x y).mpr)
  choose γ hγ using liftBond E.symm hR' (fun x y h => by
    rw [← hE, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h)
  have back (e : {e : Bond R // D e.1 ∧ D e.tip}) : γ (β e) = e := by
    apply Subtype.ext
    refine joins_unique hR ?_ (Or.inl ⟨rfl, rfl⟩ : Joins e.val e.val.1 e.val.tip)
    have hh := hγ (β e)
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hβ e
    · have h1' : (E.symm ⟨(β e).val.1, (β e).property.1⟩).val = e.val.1 := by
        have hh : (⟨(β e).val.1, (β e).property.1⟩ : Subtype D') =
            E ⟨e.val.1, e.property.1⟩ := Subtype.ext h1
        rw [hh, Equiv.symm_apply_apply]
      have h2' : (E.symm ⟨(β e).val.tip, (β e).property.2⟩).val = e.val.tip := by
        have hh : (⟨(β e).val.tip, (β e).property.2⟩ : Subtype D') =
            E ⟨e.val.tip, e.property.2⟩ := Subtype.ext h2
        rw [hh, Equiv.symm_apply_apply]
      rwa [h1', h2'] at hh
    · have h1' : (E.symm ⟨(β e).val.1, (β e).property.1⟩).val = e.val.tip := by
        have hh : (⟨(β e).val.1, (β e).property.1⟩ : Subtype D') =
            E ⟨e.val.tip, e.property.2⟩ := Subtype.ext h1
        rw [hh, Equiv.symm_apply_apply]
      have h2' : (E.symm ⟨(β e).val.tip, (β e).property.2⟩).val = e.val.1 := by
        have hh : (⟨(β e).val.tip, (β e).property.2⟩ : Subtype D') =
            E ⟨e.val.1, e.property.1⟩ := Subtype.ext h2
        rw [hh, Equiv.symm_apply_apply]
      rw [h1', h2'] at hh
      exact hh.symm
  have forth (e : {e : Bond R' // D' e.1 ∧ D' e.tip}) : β (γ e) = e := by
    apply Subtype.ext
    refine joins_unique hR' ?_ (Or.inl ⟨rfl, rfl⟩ : Joins e.val e.val.1 e.val.tip)
    have hh := hβ (γ e)
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hγ e
    · have h1' : (E ⟨(γ e).val.1, (γ e).property.1⟩).val = e.val.1 := by
        have hh : (⟨(γ e).val.1, (γ e).property.1⟩ : Subtype D) =
            E.symm ⟨e.val.1, e.property.1⟩ := Subtype.ext h1
        rw [hh, Equiv.apply_symm_apply]
      have h2' : (E ⟨(γ e).val.tip, (γ e).property.2⟩).val = e.val.tip := by
        have hh : (⟨(γ e).val.tip, (γ e).property.2⟩ : Subtype D) =
            E.symm ⟨e.val.tip, e.property.2⟩ := Subtype.ext h2
        rw [hh, Equiv.apply_symm_apply]
      rwa [h1', h2'] at hh
    · have h1' : (E ⟨(γ e).val.1, (γ e).property.1⟩).val = e.val.tip := by
        have hh : (⟨(γ e).val.1, (γ e).property.1⟩ : Subtype D) =
            E.symm ⟨e.val.tip, e.property.2⟩ := Subtype.ext h1
        rw [hh, Equiv.apply_symm_apply]
      have h2' : (E ⟨(γ e).val.tip, (γ e).property.2⟩).val = e.val.1 := by
        have hh : (⟨(γ e).val.tip, (γ e).property.2⟩ : Subtype D) =
            E.symm ⟨e.val.1, e.property.1⟩ := Subtype.ext h2
        rw [hh, Equiv.apply_symm_apply]
      rw [h1', h2'] at hh
      exact hh.symm
  exact ⟨⟨β, γ, back, forth⟩, hβ⟩

omit [NeZero R] [NeZero R'] in
/-- The chord value only reads the spins at the transported endpoints. -/
theorem chord_of_joins {n : ℕ} {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    {e : Bond R} {e' : Bond R'} {a' b' : Site R' R'} (h : Joins e' a' b')
    (h₁ : q e.1 = q' a') (h₂ : q e.tip = q' b') : chord q e = chord q' e' := by
  unfold chord
  rw [h₁, h₂]
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
  · rw [ha, hb, norm_sub_rev]

end SigmaModel.HistoryObservationMatch
