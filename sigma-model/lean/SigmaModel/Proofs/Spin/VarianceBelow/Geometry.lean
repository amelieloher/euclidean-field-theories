module

public import SigmaModel.Statements.Spin.VarianceSum
public import SigmaModel.Proofs.Spin.Means.Geometry

/-!
# Ancestor fibre sizes in a lifted square
The counts needed for L3761–L3764 on periods divisible by the square side.
-/

public section

namespace SigmaModel.SpinVarianceProof

open Classical

theorem support_card_le {L j : ℕ} {s : Finset Lattice}
    (hs : s ⊆ spinDescendants (L ^ j) 0 none) :
    (s.card : ℝ) ≤ ((L : ℝ) ^ j) ^ 2 := by
  have hc := Finset.card_le_card hs
  rw [SpinMeanProof.descendants_card] at hc
  simpa using (show (s.card : ℝ) ≤ (↑((L ^ j) ^ 2) : ℝ) by exact_mod_cast hc)

theorem support_fibre_card_le {L j R : ℕ} [NeZero R] (hL : 0 < L)
    (hR : L ^ j ∣ R) {i : ℕ} (hi : i ≤ j) (φ : ℝ → ℝ)
    {s : Finset Lattice} (hs : s ⊆ spinDescendants (L ^ j) 0 none) :
    ∀ y : Site (R / L ^ i) (R / L ^ i),
      ((s.filter fun x =>
        (Periods.square (R / L ^ i) (R / L ^ i)).proj
          (ancestor (fun _ => ordinaryGrid φ L) 0 x i) = y).card : ℝ) ≤
        ((L : ℝ) ^ i) ^ 2 := by
  obtain ⟨t, rfl⟩ := hR
  let _ : NeZero L := ⟨hL.ne'⟩
  let _ : NeZero t := ⟨by
    intro ht
    have hn := NeZero.ne (L ^ j * t)
    simp [ht] at hn⟩
  let side := towerSide L t j
  let X := rectChain side side
  have hX : X.IsCompatible (fun _ => ordinaryGrid φ L) j :=
    rectChain_isCompatible φ L side side j (fun _ hk => towerSide_eq_mul L t hk)
      (fun _ hk => towerSide_eq_mul L t hk)
  have hside : L ^ j * t / L ^ i = side i := by
    have he : L ^ j * t = L ^ i * side i := by
      dsimp [side, towerSide]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
    rw [he, Nat.mul_div_cancel_left _ (pow_pos hL _)]
  rw [hside]
  intro y
  have hf := SpinMeanProof.descendant_fibre_card_le hL hX
    (k := 0) (m := i) (h := j) hi (by omega) 0 none
  dsimp only [X, rectChain] at hf
  simp only [Option.isNone_none, ite_true] at hf
  rw [Nat.zero_add] at hf
  have hc : (s.filter fun x => (Periods.square (side i) (side i)).proj
      (ancestor (fun _ => ordinaryGrid φ L) 0 x i) = y).card ≤ (L ^ i) ^ 2 := by
    refine le_trans (Finset.card_le_card ?_) (hf y)
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hs hx.1, hx.2⟩
  exact_mod_cast hc

end SigmaModel.SpinVarianceProof
