module

public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Moves.PenaltyJets.Bonds
public import SigmaModel.Proofs.Moves.InitialSelecting

/-!
# The match increment of a bond sum vanishes (P2:L1186, L1726)

A match of graph neighbourhoods carries the bonds touching the changed set bijectively to the
bonds touching the changed set of the target. All other bonds have zero increment.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactPenaltyRegularity

private theorem joins_pair {R : ℕ} {e : Bond R} {x y x' y' : Site R R} (h : Joins e x y)
    (h' : Joins e x' y') : (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact Or.inl ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩
  · exact Or.inr ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩
  · exact Or.inr ⟨h₂.symm.trans h₄, h₁.symm.trans h₃⟩
  · exact Or.inl ⟨h₂.symm.trans h₄, h₁.symm.trans h₃⟩

/-- A function of the chord takes the same value on a bond joining the matched ends. -/
private theorem chord_joins {R n : ℕ} {e e' : Bond R} {q v : Config (Site R R) n}
    {a b : Site R R} (h : Joins e' a b) (h₁ : q e.1 = v a) (h₂ : q e.tip = v b) :
    chord q e = chord v e' := by
  unfold chord
  rcases h with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · rw [h₁, h₂, h₃, h₄]
  · rw [h₁, h₂, h₃, h₄, norm_sub_rev]

private theorem ends_mem {R : ℕ} [NeZero R] (hR : 3 ≤ R) {A : Finset (Site R R)} {s : ℕ}
    (hs : 1 ≤ s) {e : Bond R} (he : e.1 ∈ A ∨ e.tip ∈ A) :
    e.1 ∈ neighbourhood A s ∧ e.tip ∈ neighbourhood A s := by
  have self (x : Site R R) : siteDist x x ≤ s := by simp [siteDist]
  simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases he with he | he
  · exact ⟨⟨_, he, self _⟩, ⟨_, he, (siteDist_tip_le e).trans hs⟩⟩
  · exact ⟨⟨_, he, (siteDist_tip hR e).le.trans hs⟩, ⟨_, he, self _⟩⟩

private theorem sum_near {R n : ℕ} [NeZero R] (h : ℝ → ℝ) {A : Finset (Site R R)}
    {q₀ q₁ : Config (Site R R) n} (hq : ∀ x ∉ A, q₀ x = q₁ x) :
    ∑ e ∈ Finset.univ.filter (fun e : Bond R => e.1 ∈ A ∨ e.tip ∈ A),
        (h (chord q₁ e) - h (chord q₀ e)) =
      ∑ e : Bond R, (h (chord q₁ e) - h (chord q₀ e)) := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
  rw [Finset.mem_filter, not_and, not_or] at he
  obtain ⟨h₁, h₂⟩ := he (Finset.mem_univ _)
  simp only [chord, hq _ h₁, hq _ h₂, sub_self]

/-- The increments of a sum of a function of the chords agree on matched neighbourhoods. -/
theorem bond_increment_eq {R n : ℕ} [NeZero R] (hR : 3 ≤ R) (h : ℝ → ℝ)
    {A A' : Finset (Site R R)} {s : ℕ} (hs : 1 ≤ s) (m : Match A A' s)
    {q₀ q₁ v₀ v₁ : Config (Site R R) n} (hq : ∀ x ∉ A, q₀ x = q₁ x)
    (hv : ∀ x ∉ A', v₀ x = v₁ x) (h₀ : m.agree q₀ v₀) (h₁ : m.agree q₁ v₁) :
    ∑ e : Bond R, (h (chord q₁ e) - h (chord q₀ e)) =
      ∑ e : Bond R, (h (chord v₁ e) - h (chord v₀ e)) := by
  rw [← sum_near h hq, ← sum_near h hv]
  have image (e : Bond R)
      (he : e ∈ Finset.univ.filter (fun e : Bond R => e.1 ∈ A ∨ e.tip ∈ A)) :
      ∃ e' : Bond R, ∃ a b : neighbourhood A s, (a : Site R R) = e.1 ∧ (b : Site R R) = e.tip ∧
        Joins e' (m.equiv a : Site R R) (m.equiv b : Site R R) := by
    rw [Finset.mem_filter] at he
    obtain ⟨ha, hb⟩ := ends_mem hR hs he.2
    obtain ⟨e', he'⟩ := exists_joins
      ((m.adjacency ⟨e.1, ha⟩ ⟨e.tip, hb⟩).mpr (siteDist_tip hR e))
    exact ⟨e', ⟨e.1, ha⟩, ⟨e.tip, hb⟩, rfl, rfl, he'⟩
  choose F a b ha hb hF using image
  refine Finset.sum_bij F (fun e he => ?_) (fun e he f hf hef => ?_) (fun e' he' => ?_)
    (fun e he => ?_)
  · have hn := (Finset.mem_filter.mp he).2
    rw [← ha e he, ← hb e he, m.changed, m.changed] at hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hF e he with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · rwa [h₃, h₄]
    · rw [h₃, h₄]
      exact hn.symm
  · have hf' := hF f hf
    rw [← hef] at hf'
    have val_inj {x y : neighbourhood A s}
        (hxy : (m.equiv x : Site R R) = (m.equiv y : Site R R)) : (x : Site R R) = y :=
      congrArg Subtype.val (m.equiv.injective (Subtype.ext hxy))
    have he₂ : Joins e (a e he) (b e he) := Or.inl ⟨(ha e he).symm, (hb e he).symm⟩
    have hf₂ : Joins f (a f hf) (b f hf) := Or.inl ⟨(ha f hf).symm, (hb f hf).symm⟩
    refine joins_unique hR he₂ ?_
    rcases joins_pair (hF e he) hf' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · rw [val_inj h₃, val_inj h₄]
      exact hf₂
    · rw [val_inj h₃, val_inj h₄]
      exact hf₂.symm
  · have hn := (Finset.mem_filter.mp he').2
    obtain ⟨hx, hy⟩ := ends_mem hR hs hn
    let x := m.equiv.symm ⟨e'.1, hx⟩
    let y := m.equiv.symm ⟨e'.tip, hy⟩
    have hmx : (m.equiv x : Site R R) = e'.1 := by simp [x]
    have hmy : (m.equiv y : Site R R) = e'.tip := by simp [y]
    have hxy : siteDist (x : Site R R) y = 1 := by
      rw [← m.adjacency, hmx, hmy]
      exact siteDist_tip hR e'
    obtain ⟨e, he⟩ := exists_joins hxy
    have hnear : e ∈ Finset.univ.filter (fun e : Bond R => e.1 ∈ A ∨ e.tip ∈ A) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hmx, ← hmy, ← m.changed, ← m.changed] at hn
      rcases he with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
      · rwa [h₃, h₄]
      · rw [h₃, h₄]
        exact hn.symm
    refine ⟨e, hnear, joins_unique hR ?_ (Or.inl ⟨rfl, rfl⟩ : Joins e' e'.1 e'.tip)⟩
    rcases he with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · have h₅ : a e hnear = x := Subtype.ext ((ha e hnear).trans h₃)
      have h₆ : b e hnear = y := Subtype.ext ((hb e hnear).trans h₄)
      have := hF e hnear
      rwa [h₅, h₆, hmx, hmy] at this
    · have h₅ : a e hnear = y := Subtype.ext ((ha e hnear).trans h₃)
      have h₆ : b e hnear = x := Subtype.ext ((hb e hnear).trans h₄)
      have := hF e hnear
      rw [h₅, h₆, hmx, hmy] at this
      exact this.symm
  · have key (q v : Config (Site R R) n) (hag : m.agree q v) : chord q e = chord v (F e he) := by
      refine chord_joins (hF e he) ?_ ?_
      · rw [← ha e he]
        exact hag _
      · rw [← hb e he]
        exact hag _
    rw [key q₁ v₁ h₁, key q₀ v₀ h₀]

end SigmaModel.CompactPenaltyRegularity
