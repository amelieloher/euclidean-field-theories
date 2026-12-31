module

public import SigmaModel.Statements.Join.Cutoff
public import SigmaModel.Proofs.Compact.Fold.CenteredCast
public import SigmaModel.Proofs.Screen.PairScore.Geometry
public import SigmaModel.Proofs.Join.Cutoff.BoxGeometry

/-! JoinBoxShells, L1–L4 (P2:L4167–4169 replaced). -/

public section

namespace SigmaModel

open Compact

namespace JoinCutoff

theorem radius_eq_maxDist {p : ℕ} (o x : Site p p) :
    joinRadius o x = siteMaxDist x o := rfl

/-- The centered radius describes the coordinate box, even for wrapped boxes. -/
theorem mem_ball_iff {p : ℕ} (o x : Site p p) (r : ℕ) :
    x ∈ ball o r ↔ joinRadius o x ≤ r := by
  constructor
  · intro hx
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_product, Finset.mem_range] at hij
    unfold joinRadius
    rw [max_le_iff]
    constructor
    · have he : (o.1 - (r : ZMod p) + (i : ZMod p)) - o.1 =
          ((i : ℤ) - r : ℤ) := by push_cast; abel
      change ((o.1 - ↑r + ↑i) - o.1).valMinAbs.natAbs ≤ r
      rw [he]
      exact (CompactFold.natAbs_valMinAbs_intCast_le _).trans (by omega)
    · have he : (o.2 - (r : ZMod p) + (j : ZMod p)) - o.2 =
          ((j : ℤ) - r : ℤ) := by push_cast; abel
      change ((o.2 - ↑r + ↑j) - o.2).valMinAbs.natAbs ≤ r
      rw [he]
      exact (CompactFold.natAbs_valMinAbs_intCast_le _).trans (by omega)
  · intro h
    rw [joinRadius, max_le_iff] at h
    let i := ((r : ℤ) + (x.1 - o.1).valMinAbs).toNat
    let j := ((r : ℤ) + (x.2 - o.2).valMinAbs).toNat
    have hi : (i : ℤ) = (r : ℤ) + (x.1 - o.1).valMinAbs := by
      dsimp [i]; omega
    have hj : (j : ℤ) = (r : ℤ) + (x.2 - o.2).valMinAbs := by
      dsimp [j]; omega
    apply Finset.mem_image.mpr
    refine ⟨(i,j), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · have hci := congrArg (fun z : ℤ => (z : ZMod p)) hi
      have hcj := congrArg (fun z : ℤ => (z : ZMod p)) hj
      push_cast at hci hcj
      apply Prod.ext
      · change o.1 - ↑r + ↑i = x.1
        rw [hci]
        abel
      · change o.2 - ↑r + ↑j = x.2
        rw [hcj]
        abel

theorem mem_ring_iff {p : ℕ} (o x : Site p p) {r : ℕ} (hr : 1 ≤ r) :
    x ∈ joinRing o r ↔ joinRadius o x = r := by
  simp only [joinRing, Finset.mem_sdiff, mem_ball_iff]
  omega

private theorem abs_add_one {p : ℕ} (x : ZMod p) :
    (x + 1).valMinAbs.natAbs ≤ x.valMinAbs.natAbs + 1 := by
  have h := CompactFold.natAbs_valMinAbs_intCast_le (R := p) (x.valMinAbs + 1)
  simp only [Int.cast_add, Int.cast_one, ZMod.coe_valMinAbs] at h
  exact h.trans (by omega)

private theorem abs_add_one_rev {p : ℕ} (x : ZMod p) :
    x.valMinAbs.natAbs ≤ (x + 1).valMinAbs.natAbs + 1 := by
  have h := CompactFold.natAbs_valMinAbs_intCast_le (R := p) ((x + 1).valMinAbs - 1)
  simp only [Int.cast_sub, Int.cast_one, ZMod.coe_valMinAbs, add_sub_cancel_right] at h
  exact h.trans (by omega)

/-- A unit coordinate step changes the radius by at most one on every quotient. -/
theorem radius_step {p : ℕ} (o x : Site p p) (i : Fin 2) :
    joinRadius o (x + step p p i) ≤ joinRadius o x + 1 ∧
    joinRadius o x ≤ joinRadius o (x + step p p i) + 1 := by
  fin_cases i
  · change joinRadius o (x + (1, 0)) ≤ _ ∧ _ ≤ joinRadius o (x + (1, 0)) + 1
    simp only [joinRadius, Prod.fst_add, Prod.snd_add, add_zero, add_sub_right_comm]
    have h := abs_add_one (x.1 - o.1)
    have h' := abs_add_one_rev (x.1 - o.1)
    omega
  · change joinRadius o (x + (0, 1)) ≤ _ ∧ _ ≤ joinRadius o (x + (0, 1)) + 1
    simp only [joinRadius, Prod.fst_add, Prod.snd_add, add_zero, add_sub_right_comm]
    have h := abs_add_one (x.2 - o.2)
    have h' := abs_add_one_rev (x.2 - o.2)
    omega

end JoinCutoff

theorem JoinBoxShells.proof : JoinBoxShells.Stmt := by
  intro p r hp o
  have card_box (s : ℕ) (hs : s ≤ r) : (ball o s).card = (2 * s + 1) ^ 2 := by
    unfold ball
    have h : p = 0 ∨ 2 * s + 1 ≤ p := hp.imp id (fun h => by omega)
    exact ScreenPairScore.square_card h h _
  refine ⟨fun x => JoinCutoff.mem_ball_iff o x r, card_box r le_rfl, ?_, JoinCutoff.radius_step o⟩
  intro hr
  rw [joinRing, Finset.card_sdiff_of_subset (JoinBoxGeometry.proof p o _ _ (by omega)),
    card_box r le_rfl, card_box (r - 1) (by omega)]
  have he : r - 1 + 1 = r := by omega
  have h : (2 * r + 1) ^ 2 = (2 * (r - 1) + 1) ^ 2 + 8 * r := by nlinarith
  omega

end SigmaModel
