module

public import SigmaModel.Proofs.Moves.PenaltyJets.Bonds
public import SigmaModel.Proofs.Ends.Geometry

/-!
# Transport of bond tests for CompactObservationSelectors
P2:L1694–1696, L1724–1736, L1769.

A match carries the unoriented fine bonds incident to the changed set bijectively.
The construction extends the same-side bond increment argument in this repository's
`Moves/PenaltyJets/Increment.lean` to unequal sides.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors

noncomputable section

open CompactPenaltyRegularity Bg.PathGeometry

variable {R R' : ℕ} [NeZero R] [NeZero R']

/-- Finitely many grid bonds incident to a specified set of sites. -/
abbrev Incident (A : Finset (Site R R)) := {e : Bond R // e.1 ∈ A ∨ e.tip ∈ A}

private theorem ends_mem {A : Finset (Site R R)} {s : ℕ} (hR : 3 ≤ R)
    (hs : 1 ≤ s) (e : Incident A) :
    e.val.1 ∈ neighbourhood A s ∧ e.val.tip ∈ neighbourhood A s := by
  have self (x : Site R R) : siteDist x x ≤ s := by simp [siteDist]
  rcases e.2 with he | he
  · exact ⟨mem_nbhd.mpr ⟨_, he, self _⟩,
      mem_nbhd.mpr ⟨_, he, by rw [Bg.PathGeometry.dist_comm, siteDist_tip hR e.val]; exact hs⟩⟩
  · exact ⟨mem_nbhd.mpr ⟨_, he, (siteDist_tip hR e.val).le.trans hs⟩,
      mem_nbhd.mpr ⟨_, he, self _⟩⟩

private theorem joins_pair {R : ℕ} {e : Bond R} {x y x' y' : Site R R} (h : Joins e x y)
    (h' : Joins e x' y') : (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact Or.inl ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩
  · exact Or.inr ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩
  · exact Or.inr ⟨h₂.symm.trans h₄, h₁.symm.trans h₃⟩
  · exact Or.inl ⟨h₂.symm.trans h₄, h₁.symm.trans h₃⟩

variable {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ} (m : Match A A' s)

/-- The incident bonds of a match correspond, with their two ends possibly reversed. -/
theorem exists_incidentEquiv (hR : 3 ≤ R) (hR' : 3 ≤ R') (hs : 1 ≤ s) :
    ∃ E : Incident A ≃ Incident A', ∀ e : Incident A,
      ∃ a b : neighbourhood A s, a.val = e.val.1 ∧ b.val = e.val.tip ∧
        Joins (E e).val (m.equiv a).val (m.equiv b).val := by
  have fw (e : Incident A) : ∃ e' : Incident A', ∃ a b : neighbourhood A s,
      a.val = e.val.1 ∧ b.val = e.val.tip ∧ Joins e'.val (m.equiv a).val (m.equiv b).val := by
    let a : neighbourhood A s := ⟨e.val.1, (ends_mem hR hs e).1⟩
    let b : neighbourhood A s := ⟨e.val.tip, (ends_mem hR hs e).2⟩
    obtain ⟨e', he'⟩ := exists_joins ((m.adjacency a b).mpr (siteDist_tip hR e.val))
    have hi := (or_congr (m.changed a) (m.changed b)).mp e.2
    have ht : e'.1 ∈ A' ∨ e'.tip ∈ A' := by
      rcases he' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simpa only [ha, hb] using hi
      · rw [ha, hb]
        exact hi.symm
    exact ⟨⟨e', ht⟩, a, b, rfl, rfl, he'⟩
  choose F a b ha hb hF using fw
  have val_inj {x y : neighbourhood A s} (hxy : (m.equiv x).val = (m.equiv y).val) :
      x.val = y.val := congrArg Subtype.val (m.equiv.injective (Subtype.ext hxy))
  have hinj : Function.Injective F := by
    intro e f heq
    have hf := hF f
    rw [← heq] at hf
    have he₀ : Joins e.val (a e).val (b e).val := Or.inl ⟨(ha e).symm, (hb e).symm⟩
    have hf₀ : Joins f.val (a f).val (b f).val := Or.inl ⟨(ha f).symm, (hb f).symm⟩
    apply Subtype.ext
    refine joins_unique hR he₀ ?_
    rcases joins_pair (hF e) hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [val_inj h₁, val_inj h₂]
      exact hf₀
    · rw [val_inj h₁, val_inj h₂]
      exact hf₀.symm
  have hsurj : Function.Surjective F := by
    intro e'
    let x := m.equiv.symm ⟨e'.val.1, (ends_mem hR' hs e').1⟩
    let y := m.equiv.symm ⟨e'.val.tip, (ends_mem hR' hs e').2⟩
    have hx : (m.equiv x).val = e'.val.1 :=
      congrArg Subtype.val (m.equiv.apply_symm_apply _)
    have hy : (m.equiv y).val = e'.val.tip :=
      congrArg Subtype.val (m.equiv.apply_symm_apply _)
    have hdist : siteDist x.val y.val = 1 := by
      rw [← m.adjacency, hx, hy]
      exact siteDist_tip hR' e'.val
    obtain ⟨e, he⟩ := exists_joins hdist
    have hmem : x.val ∈ A ∨ y.val ∈ A := (or_congr (m.changed x) (m.changed y)).mpr
      (by rw [hx, hy]; exact e'.2)
    have hi : e.1 ∈ A ∨ e.tip ∈ A := by
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simpa only [h₁, h₂] using hmem
      · rw [h₁, h₂]
        exact hmem.symm
    let e₀ : Incident A := ⟨e, hi⟩
    refine ⟨e₀, Subtype.ext (joins_unique hR' ?_ (Or.inl ⟨rfl, rfl⟩))⟩
    have hval := hF e₀
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [show a e₀ = x from Subtype.ext ((ha e₀).trans h₁),
        show b e₀ = y from Subtype.ext ((hb e₀).trans h₂), hx, hy] at hval
      exact hval
    · rw [show a e₀ = y from Subtype.ext ((ha e₀).trans h₁),
        show b e₀ = x from Subtype.ext ((hb e₀).trans h₂), hx, hy] at hval
      exact hval.symm
  exact ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, fun e => ⟨a e, b e, ha e, hb e, hF e⟩⟩

private theorem sum_incident (h : ℝ → ℝ) {n : ℕ} {q₀ q₁ : Config (Site R R) n}
    (hq : ∀ x ∉ A, q₀ x = q₁ x) :
    ∑ e : Incident A, (h (chord q₁ e.val) - h (chord q₀ e.val)) =
      ∑ e : Bond R, (h (chord q₁ e) - h (chord q₀ e)) := by
  let S : Finset (Bond R) := Finset.univ.filter fun e => e.1 ∈ A ∨ e.tip ∈ A
  let E : Incident A ≃ S := Equiv.subtypeEquivRight (fun e => by simp [S])
  let F (e : Bond R) := h (chord q₁ e) - h (chord q₀ e)
  calc
    _ = ∑ e : S, F e.val := Fintype.sum_equiv E _ _ fun _ => rfl
    _ = ∑ e ∈ S, F e := Finset.sum_coe_sort S F
    _ = ∑ e : Bond R, F e := by
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
      have hne : e.1 ∉ A ∧ e.tip ∉ A := by simpa [S] using he
      simp only [F, chord, hq _ hne.1, hq _ hne.2, sub_self]

/-- The increment of a chord potential agrees across a patch match between arbitrary periods. -/
theorem matched_bond_increment (hR : 3 ≤ R) (hR' : 3 ≤ R') (hs : 1 ≤ s)
    (h : ℝ → ℝ) {n : ℕ} {q₀ q₁ : Config (Site R R) n} {v₀ v₁ : Config (Site R' R') n}
    (hq : ∀ x ∉ A, q₀ x = q₁ x) (hv : ∀ x ∉ A', v₀ x = v₁ x)
    (h₀ : m.agree q₀ v₀) (h₁ : m.agree q₁ v₁) :
    ∑ e : Bond R, (h (chord q₁ e) - h (chord q₀ e)) =
      ∑ e : Bond R', (h (chord v₁ e) - h (chord v₀ e)) := by
  rw [← sum_incident h hq, ← sum_incident h hv]
  obtain ⟨E, hE⟩ := exists_incidentEquiv m hR hR' hs
  refine Fintype.sum_equiv E _ _ fun e => ?_
  obtain ⟨a, b, ha, hb, he⟩ := hE e
  have hch {q : Config (Site R R) n} {v : Config (Site R' R') n} (h : m.agree q v) :
      chord q e.val = chord v (E e).val := by
    have hqa := h a
    have hqb := h b
    rw [ha] at hqa
    rw [hb] at hqb
    unfold chord
    rcases he with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
    · rw [hqa, hqb, he₁, he₂]
    · rw [hqa, hqb, he₁, he₂, norm_sub_rev]
  rw [hch h₁, hch h₀]

end
end SigmaModel.CompactObservationSelectors

