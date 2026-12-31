module

public import SigmaModel.Proofs.Tilt.Positive.Geometry
public import SigmaModel.Proofs.Tilt.Positive.TranslatedSums

/-!
# From the trimmed rectangle sums to the target square (P2:L5375–5379)
-/

public section

open Finset
namespace SigmaModel.TiltPositive

open Tilt CostTuples

theorem square_sum_le_of_trimmed {R h b : ℕ} (o : Site R R)
    (hb : 100 ≤ b) (hbh : b ≤ h) (hR : 2*h ≤ R)
    (f : Site R R → ℝ) (hf : ∀ x, 0 ≤ f x) {ε : ℝ} (hε : 0 ≤ ε)
    (htrim : ∀ z : Site R R, (∑ i : Tile h b, ∑ x ∈ trimmed z i 2, f x) ≤
      (Fintype.card (Tile h b) : ℝ) * (b - 4*collar b : ℕ)^2 * ε) :
    (∑ x ∈ square o h, f x) / (square o h).card ≤ 9*ε := by
  classical
  let B := (univ : Finset (Tile h b)).biUnion fun i => trimmed (0 : Site R R) i 2
  let Q := square (o - ((h : ZMod R), (h : ZMod R))) (2*h+1)
  have hc : 0 < collar b := (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast
    (show 0 < b by omega))))
  have hgap : 0 < 2*2*collar b := by omega
  have hdis (z : Site R R) :
      (↑(univ : Finset (Tile h b)) : Set (Tile h b)).PairwiseDisjoint
        (fun i => trimmed z i 2) := fun _ _ _ _ hij => trimmed_disjoint hR hgap hij
  have hbR : b ≤ R := by omega
  have hcard : B.card = Fintype.card (Tile h b) * (b-4*collar b)^2 := by
    dsimp [B]
    rw [card_biUnion (hdis 0)]
    simp only [TiltRectangleMoments.trimmed_card 0 _ 2 hbR, sum_const, card_univ,
      nsmul_eq_mul, Nat.cast_id]
  have hh : 0 < h := by omega
  have hq : 0 < h/b := Nat.div_pos hbh (by omega)
  have hwidth : 0 < b-4*collar b := by have := TiltRectangleMoments.collar_eight_le hb; omega
  have hB : B.Nonempty := by
    rw [← card_pos, hcard]
    simp only [Tile, Fintype.card_prod, Fintype.card_fin]
    positivity
  have hBsub : B ⊆ square 0 h := by
    intro x hx
    obtain ⟨i, _, hx⟩ := mem_biUnion.mp hx
    exact trimmed_subset_square i hx
  have htrans (z : Site R R) : ∑ y ∈ B, f (z+y) ≤ B.card * ε := by
    rw [hcard, Nat.cast_mul, Nat.cast_pow]
    calc
      _ = ∑ i : Tile h b, ∑ y ∈ trimmed z i 2, f y := by
        dsimp [B]
        rw [sum_biUnion (hdis 0)]
        refine sum_congr rfl fun i _ => ?_
        rw [trimmed_translate z i, sum_image (fun a _ b _ h => add_left_cancel h)]
      _ ≤ _ := htrim z
  have hs := sum_le_of_translated_sums (square o h) B Q hB f hf ε
    (fun x hx y hy => square_sub_mem hx (hBsub hy)) (fun z _ => htrans z)
  have hd : (0 : ℝ) < (square o h).card := by
    rw [square_card o (by omega)]
    positivity
  apply (div_le_iff₀ hd).mpr
  refine hs.trans ?_
  have hQ : (Q.card : ℝ) ≤ 9 * (square o h).card := by
    rw [square_card o (by omega)]
    exact_mod_cast card_shift_square_le o hh
  exact (mul_le_mul_of_nonneg_right hQ hε).trans_eq (by ring)

end SigmaModel.TiltPositive
