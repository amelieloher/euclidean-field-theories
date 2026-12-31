module

public import YMFlow.M1.Proofs.SiteRP.Refl

/-!
# Which links lie in `Λ_+`, and which reflected links (helper of SiteRP)
-/

@[expose] public section

namespace YMFlow.M1.SiteRP

open YMFlow

variable {L : ℕ+} (i : Dir) (k : ℤ)

/-- The links with both end points in `Λ_+`. -/
def halfLinks (L : ℕ+) (i : Dir) (k : ℤ) : Set (Link (Torus L)) := linksWithin (InHalf L i k)

theorem mem_halfLinks_iff (h4 : 4 ≤ (L : ℕ)) (e : Link (Torus L)) :
    e ∈ halfLinks L i k ↔ if e.2 = i then (e.1 i - (k : Torus L)).val + 1 ≤ (L : ℕ) / 2
      else (e.1 i - (k : Torus L)).val ≤ (L : ℕ) / 2 := by
  haveI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  obtain ⟨x, j⟩ := e
  have hz := ZMod.val_lt (x i - (k : Torus L))
  by_cases h : j = i
  · subst h
    have e1 : (x + (unit j : Pt (Torus L))) j - (k : Torus L) = (x j - (k : Torus L)) + 1 := by
      simp [unit_apply]; ring
    simp only [halfLinks, linksWithin, InHalf, Link.tgt, Set.mem_setOf_eq, e1, val_add_one', if_true]
    split_ifs <;> omega
  · have e1 : (x + (unit j : Pt (Torus L))) i - (k : Torus L) = x i - (k : Torus L) := by
      simp [unit_apply, Ne.symm h]
    simp only [halfLinks, linksWithin, InHalf, Link.tgt, Set.mem_setOf_eq, e1, h, if_false, and_self]

theorem mem_halfLinks_tau_iff (h4 : 4 ≤ (L : ℕ)) (hpar : (L : ℕ) % 2 = 0)
    (e : Link (Torus L)) :
    tau L i k e ∈ halfLinks L i k ↔ if e.2 = i then (L : ℕ) / 2 ≤ (e.1 i - (k : Torus L)).val
      else ((e.1 i - (k : Torus L)).val = 0 ∨ (L : ℕ) / 2 ≤ (e.1 i - (k : Torus L)).val) := by
  haveI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  obtain ⟨x, j⟩ := e
  have hz := ZMod.val_lt (x i - (k : Torus L))
  by_cases h : j = i
  · have e1 : (refl L i k x - (unit i : Pt (Torus L))) i - (k : Torus L) =
        -(x i - (k : Torus L)) - 1 := by
      simp [refl_apply, unit_apply]; ring
    rw [tau_def, mem_halfLinks_iff i k h4]
    simp only [h, if_true, e1, val_neg_sub_one]
    omega
  · have e1 : refl L i k x i - (k : Torus L) = -(x i - (k : Torus L)) := by
      simp [refl_apply]; ring
    rw [tau_def, mem_halfLinks_iff i k h4]
    simp only [h, if_false, e1, val_neg']
    split_ifs <;> omega

theorem halfLinks_or (h4 : 4 ≤ (L : ℕ)) (hpar : (L : ℕ) % 2 = 0) (e : Link (Torus L)) :
    e ∈ halfLinks L i k ∨ tau L i k e ∈ halfLinks L i k := by
  have hz := ZMod.val_lt (e.1 i - (k : Torus L))
  rw [mem_halfLinks_iff i k h4, mem_halfLinks_tau_iff i k h4 hpar]
  split_ifs <;> omega

theorem halfLinks_fix (h4 : 4 ≤ (L : ℕ)) (hpar : (L : ℕ) % 2 = 0) (e : Link (Torus L))
    (h1 : e ∈ halfLinks L i k) (h2 : tau L i k e ∈ halfLinks L i k) :
    tau L i k e = e ∧ sg L i k e = true := by
  haveI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  have hz := ZMod.val_lt (e.1 i - (k : Torus L))
  rw [mem_halfLinks_iff i k h4] at h1
  rw [mem_halfLinks_tau_iff i k h4 hpar] at h2
  obtain ⟨x, j⟩ := e
  have hj : j ≠ i := by
    intro h
    simp only [h, if_true] at h1 h2
    omega
  simp only [hj, if_false] at h1 h2
  refine ⟨?_, by simp [sg_def, hj]⟩
  have ht : 2 * (x i - (k : Torus L)) = 0 := by
    rcases h2 with h2 | h2
    · have : x i - (k : Torus L) = 0 := (ZMod.val_eq_zero _).mp h2
      rw [this]; ring
    · have h5 : (x i - (k : Torus L)).val = (L : ℕ) / 2 := by
        omega
      have h6 : (2 : ZMod (L : ℕ)) * (x i - (k : Torus L)) =
          (((2 * (x i - (k : Torus L)).val : ℕ) : ℕ) : ZMod (L : ℕ)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [h6, h5]
      have : 2 * ((L : ℕ) / 2) = (L : ℕ) := by omega
      rw [this, ZMod.natCast_self]
  rw [tau_def]
  simp only [hj, if_false]
  have : refl L i k x = x := by
    funext m
    by_cases hm : m = i
    · subst hm
      rw [refl_apply]
      simp only [if_true]
      push_cast
      linear_combination -ht
    · rw [refl_apply]; simp [hm]
  rw [this]

end YMFlow.M1.SiteRP
