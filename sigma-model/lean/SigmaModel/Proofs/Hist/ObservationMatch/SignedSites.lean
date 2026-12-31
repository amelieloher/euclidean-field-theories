module

public import SigmaModel.Proofs.Moves.FineMatch.Squares

/-!
# Transport of finite squares along partial torus maps

P2:L1769 and P2:L2176. This transport only needs a unit-step correspondence
on a square contained on either side of the partial map.
-/

public section

open SigmaModel.Compact SigmaModel.FineMatch

namespace SigmaModel.HistoryObservationMatch

variable {R R' : ℕ} {D : Site R R → Prop} {D' : Site R' R' → Prop}

/-- A signed partial correspondence of torus sites. -/
structure SignedSites (D : Site R R → Prop) (D' : Site R' R' → Prop) where
  equiv : Subtype D ≃ Subtype D'
  sign : Fin 2 → ℤ
  sign_ok : ∀ i, sign i = 1 ∨ sign i = -1
  unit_iff : ∀ (x y : Subtype D) i,
    y.val = x.val + offs R (unit i) ↔
      (equiv y).val = (equiv x).val + offs R' (turn sign (unit i))

variable (E : SignedSites D D')

/-- The inverse partial map moves unit steps by the same signs. -/
@[expose] def SignedSites.symm : SignedSites D' D where
  equiv := E.equiv.symm
  sign := E.sign
  sign_ok := E.sign_ok
  unit_iff := by
    intro x y i
    have hs (k : ℤ) (h : E.sign i = k) : turn E.sign (unit i) = k • unit i := by
      fin_cases i <;> simp_all [turn, unit]
    rcases E.sign_ok i with h | h
    · have h₁ : turn E.sign (unit i) = unit i := by simpa using hs 1 h
      simpa only [h₁, Equiv.apply_symm_apply] using (E.unit_iff (E.equiv.symm x)
        (E.equiv.symm y) i).symm
    · have h₁ : turn E.sign (unit i) = -unit i := by simpa using hs (-1) h
      have hflip {T : ℕ} (u v : Site T T) :
          v = u + offs T (-unit i) ↔ u = v + offs T (unit i) := by
        rw [offs_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
      rw [h₁, hflip]
      simpa only [Equiv.apply_symm_apply, h₁, hflip] using (E.unit_iff (E.equiv.symm y)
        (E.equiv.symm x) i).symm

/-- Points of a whole square move by the signed offsets of their centre. -/
theorem SignedSites.square_offset (x y : Subtype D) {r : ℕ}
    (hD : ∀ z ∈ ball x.val r, D z) (v : ℤ × ℤ)
    (h₁ : v.1.natAbs ≤ r) (h₂ : v.2.natAbs ≤ r)
    (hy : y.val = x.val + offs R v) :
    (E.equiv y).val = (E.equiv x).val + offs R' (turn E.sign v) := by
  induction h : v.1.natAbs + v.2.natAbs generalizing v y with
  | zero =>
    have h0 : v = 0 := by apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
    subst h0
    rw [offs_zero, add_zero] at hy
    rw [turn_zero, offs_zero, add_zero, Subtype.ext hy]
  | succ n ih =>
    obtain ⟨w, i, hw, hr₁, hr₂, hstep⟩ :
        ∃ (w : ℤ × ℤ) (i : Fin 2), w.1.natAbs + w.2.natAbs = n ∧
          w.1.natAbs ≤ r ∧ w.2.natAbs ≤ r ∧ (v = w + unit i ∨ w = v + unit i) := by
      by_cases hpos : 0 < v.1
      · exact ⟨(v.1 - 1, v.2), 0, by dsimp only; omega, by dsimp only; omega, h₂,
          Or.inl (by simp [unit])⟩
      by_cases hneg : v.1 < 0
      · exact ⟨(v.1 + 1, v.2), 0, by dsimp only; omega, by dsimp only; omega, h₂,
          Or.inr (by simp [unit, Prod.ext_iff])⟩
      by_cases hpos₂ : 0 < v.2
      · exact ⟨(v.1, v.2 - 1), 1, by dsimp only; omega, h₁, by dsimp only; omega,
          Or.inl (by simp [unit])⟩
      · exact ⟨(v.1, v.2 + 1), 1, by dsimp only; omega, h₁, by dsimp only; omega,
          Or.inr (by simp [unit, Prod.ext_iff])⟩
    let z : Subtype D := ⟨x.val + offs R w,
      hD _ ((mem_ball_iff_offs _ _ _).mpr ⟨w, hr₁, hr₂, rfl⟩)⟩
    have hz := ih z w hr₁ hr₂ rfl hw
    rcases hstep with rfl | hstep
    · have hh := (E.unit_iff z y i).mp (by rw [hy, offs_add, ← add_assoc])
      rw [hh, hz, turn_add, offs_add, add_assoc]
    · have hh := (E.unit_iff y z i).mp (by
        change x.val + offs R w = y.val + offs R (unit i)
        rw [hy, hstep, offs_add, add_assoc])
      rw [hz, hstep, turn_add, offs_add, ← add_assoc] at hh
      exact (add_right_cancel hh).symm

private theorem SignedSites.square_image (x : Subtype D) {r : ℕ}
    (hD : ∀ z ∈ ball x.val r, D z) :
    (∀ z ∈ ball (E.equiv x).val r, D' z) ∧
      (∀ y : Subtype D, y.val ∈ ball x.val r ↔ (E.equiv y).val ∈ ball (E.equiv x).val r) := by
  have hpre (z : Site R' R') (hz : z ∈ ball (E.equiv x).val r) :
      ∃ y : Subtype D, y.val ∈ ball x.val r ∧ (E.equiv y).val = z := by
    obtain ⟨v, h₁, h₂, hv⟩ := (mem_ball_iff_offs _ _ _).mp hz
    have ht₁ : (turn E.sign v).1.natAbs ≤ r := by rwa [natAbs_turn_fst E.sign_ok]
    have ht₂ : (turn E.sign v).2.natAbs ≤ r := by rwa [natAbs_turn_snd E.sign_ok]
    have hy : x.val + offs R (turn E.sign v) ∈ ball x.val r :=
      (mem_ball_iff_offs _ _ _).mpr ⟨turn E.sign v, ht₁, ht₂, rfl⟩
    let y : Subtype D := ⟨x.val + offs R (turn E.sign v), hD _ hy⟩
    refine ⟨y, hy, ?_⟩
    rw [E.square_offset x y hD (turn E.sign v) ht₁ ht₂ rfl, turn_turn E.sign_ok, ← hv]
  refine ⟨fun z hz => ?_, fun y => ⟨fun hy => ?_, fun h => ?_⟩⟩
  · obtain ⟨y, _, rfl⟩ := hpre z hz
    exact (E.equiv y).property
  · obtain ⟨v, h₁, h₂, hv⟩ := (mem_ball_iff_offs _ _ _).mp hy
    refine (mem_ball_iff_offs _ _ _).mpr ⟨turn E.sign v, ?_, ?_, E.square_offset x y hD v h₁ h₂ hv⟩
    · rwa [natAbs_turn_fst E.sign_ok]
    · rwa [natAbs_turn_snd E.sign_ok]
  · obtain ⟨z, hz, he⟩ := hpre _ h
    have hzy : z = y := E.equiv.injective (Subtype.ext he)
    exact hzy ▸ hz

/-- A square contained in either patch is contained in both, and the two squares correspond. -/
theorem SignedSites.square_match (x : Subtype D) {r : ℕ}
    (h : (∀ z ∈ ball x.val r, D z) ∨ (∀ z ∈ ball (E.equiv x).val r, D' z)) :
    (∀ z ∈ ball x.val r, D z) ∧ (∀ z ∈ ball (E.equiv x).val r, D' z) ∧
      (∀ y : Subtype D, y.val ∈ ball x.val r ↔ (E.equiv y).val ∈ ball (E.equiv x).val r) := by
  have hD : ∀ z ∈ ball x.val r, D z := by
    rcases h with h | h
    · exact h
    · simpa only [SignedSites.symm, Equiv.symm_apply_apply] using (E.symm.square_image
        (E.equiv x) h).1
  exact ⟨hD, E.square_image x hD⟩

variable [NeZero R] [NeZero R']

/-- Distance across a square of radius less than half of each period. -/
theorem SignedSites.square_dist (x y : Subtype D) {r : ℕ}
    (hD : ∀ z ∈ ball x.val r, D z) (hy : y.val ∈ ball x.val r)
    (ht : 2 * r ≤ R) (ht' : 2 * r ≤ R') :
    siteDist (E.equiv y).val (E.equiv x).val = siteDist y.val x.val := by
  obtain ⟨v, h₁, h₂, hv⟩ := (mem_ball_iff_offs _ _ _).mp hy
  rw [E.square_offset x y hD v h₁ h₂ hv, hv, siteDist_add_offs, siteDist_add_offs,
    natAbs_turn_fst E.sign_ok, natAbs_turn_snd E.sign_ok]
  all_goals first | (rw [natAbs_turn_fst E.sign_ok]; omega) |
    (rw [natAbs_turn_snd E.sign_ok]; omega) | omega

end SigmaModel.HistoryObservationMatch
