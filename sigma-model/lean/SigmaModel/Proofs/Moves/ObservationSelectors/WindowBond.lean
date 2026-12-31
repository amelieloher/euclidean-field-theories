module

public import SigmaModel.Proofs.Moves.ObservationSelectors.BondMatch

/-!
# Reading bonds inside matched windows for CompactObservationSelectors
P2:L1726–1738, L1769.

The graph adjacency of two read windows determines their unoriented bonds.
A matching pair of spin fields therefore gives the same chord at each bond.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPenaltyRegularity

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {R R' n : ℕ} [NeZero R] [NeZero R']
variable {A : Finset (Site R R)} {A' : Finset (Site R' R')}

/-- Bonds whose two ends are read. -/
abbrev InnerBond (A : Finset (Site R R)) := {e : Bond R // e.1 ∈ A ∧ e.tip ∈ A}

theorem exists_innerBond_equiv (hR : 3 ≤ R) (hR' : 3 ≤ R') (σ : A ≃ A')
    (hσ : ∀ x y : A, siteDist (σ x).val (σ y).val = 1 ↔ siteDist x.val y.val = 1) :
    ∃ E : InnerBond A ≃ InnerBond A',
      ∀ e, Joins (E e).val (σ ⟨e.val.1, e.2.1⟩).val (σ ⟨e.val.tip, e.2.2⟩).val := by
  have lift : ∀ e : InnerBond A, ∃ e' : InnerBond A',
      Joins e'.val (σ ⟨e.val.1, e.2.1⟩).val (σ ⟨e.val.tip, e.2.2⟩).val := by
    intro e
    let a : A := ⟨e.val.1, e.2.1⟩
    let b : A := ⟨e.val.tip, e.2.2⟩
    obtain ⟨f, hf⟩ := exists_joins ((hσ a b).mpr (siteDist_tip hR e.val))
    refine ⟨⟨f, ?_⟩, hf⟩
    rcases hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨h₁ ▸ (σ a).2, h₂ ▸ (σ b).2⟩
    · exact ⟨h₁ ▸ (σ b).2, h₂ ▸ (σ a).2⟩
  choose E hE using lift
  have inj (a b : A) (h : (σ a).val = (σ b).val) : a.val = b.val :=
    congrArg Subtype.val (σ.injective (Subtype.ext h))
  have hEinj : Function.Injective E := by
    intro e f h
    have h₁ := hE e
    have h₂ := hE f
    rw [← h] at h₂
    apply Subtype.ext
    refine joins_unique hR (Or.inl ⟨rfl, rfl⟩) ?_
    rcases h₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h₂ with ⟨c, d⟩ | ⟨c, d⟩
    · exact Or.inl ⟨inj _ _ (c.symm.trans a), inj _ _ (d.symm.trans b)⟩
    · exact Or.inr ⟨inj _ _ (d.symm.trans b), inj _ _ (c.symm.trans a)⟩
    · exact Or.inr ⟨inj _ _ (c.symm.trans a), inj _ _ (d.symm.trans b)⟩
    · exact Or.inl ⟨inj _ _ (d.symm.trans b), inj _ _ (c.symm.trans a)⟩
  have hEsurj : Function.Surjective E := by
    intro e
    let a' : A' := ⟨e.val.1, e.2.1⟩
    let b' : A' := ⟨e.val.tip, e.2.2⟩
    let a := σ.symm a'
    let b := σ.symm b'
    have ha : σ a = a' := σ.apply_symm_apply a'
    have hb : σ b = b' := σ.apply_symm_apply b'
    have hadj : siteDist a.val b.val = 1 := by
      apply (hσ a b).mp
      rw [ha, hb]
      exact siteDist_tip hR' e.val
    obtain ⟨f, hf⟩ := exists_joins hadj
    have hmem : f.1 ∈ A ∧ f.tip ∈ A := by
      rcases hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨h₁ ▸ a.2, h₂ ▸ b.2⟩
      · exact ⟨h₁ ▸ b.2, h₂ ▸ a.2⟩
    let u : InnerBond A := ⟨f, hmem⟩
    have h := hE u
    refine ⟨u, Subtype.ext (joins_unique hR' ?_ (Or.inl ⟨rfl, rfl⟩))⟩
    rcases hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [show (⟨f.1, hmem.1⟩ : A) = a from Subtype.ext h₁, ha,
        show (⟨f.tip, hmem.2⟩ : A) = b from Subtype.ext h₂, hb] at h
      exact h
    · rw [show (⟨f.1, hmem.1⟩ : A) = b from Subtype.ext h₁, hb,
        show (⟨f.tip, hmem.2⟩ : A) = a from Subtype.ext h₂, ha] at h
      exact h.symm
  exact ⟨Equiv.ofBijective E ⟨hEinj, hEsurj⟩, hE⟩

omit [NeZero R] [NeZero R'] in
theorem chord_innerBond {σ : A ≃ A'} {q : Config (Site R R) n} {v : Config (Site R' R') n}
    (h : ∀ x : A, q x.val = v (σ x).val) (e : InnerBond A) {f : Bond R'}
    (hf : Joins f (σ ⟨e.val.1, e.2.1⟩).val (σ ⟨e.val.tip, e.2.2⟩).val) :
    chord q e.val = chord v f := by
  unfold chord
  rw [h ⟨e.val.1, e.2.1⟩, h ⟨e.val.tip, e.2.2⟩]
  rcases hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, norm_sub_rev]

/-- A sum supported on internal bonds is a sum over the corresponding finite subtype. -/
theorem sum_innerBond (A : Finset (Site R R)) (f : Bond R → ℝ)
    (h : ∀ e, ¬ (e.1 ∈ A ∧ e.tip ∈ A) → f e = 0) :
    ∑ e : Bond R, f e = ∑ e : InnerBond A, f e.val := by
  classical
  let B : Finset (Bond R) := Finset.univ.filter fun e : Bond R => e.1 ∈ A ∧ e.tip ∈ A
  let e : B ≃ InnerBond A := Equiv.subtypeEquivRight (fun x => by simp [B])
  rw [← Fintype.sum_equiv e (fun x => f x.val) _ (fun _ => rfl), Finset.sum_coe_sort]
  exact (Finset.sum_subset (Finset.subset_univ B)
    (fun x _ hx => h x
      (by simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using hx))).symm

end
end SigmaModel.CompactObservationSelectors
