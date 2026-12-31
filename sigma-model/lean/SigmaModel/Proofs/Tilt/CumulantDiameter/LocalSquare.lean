module

public import SigmaModel.Proofs.Tilt.CumulantDiameter.BandGeometry

/-! Containment in a common square for the localized band estimate, P2:L5249. -/

public section

open Finset SigmaModel.TiltPathTranslates

namespace SigmaModel.TiltCumulantDiameter

private theorem row_in_square {m B H d : ℕ} [NeZero m] (hB : 0 < B) (x x₀ : ZMod m)
    {δ : ℤ} (hd : (x - x₀).valMinAbs.natAbs ≤ d) (hδ : δ.natAbs ≤ H * B) :
    let f := scaleHom m B (m * B) (Nat.mul_comm _ _)
    ∃ k < (2 * (d + H) + 1) * B, f x + (δ : ZMod (m * B)) =
      f x₀ - (((d + H) * B : ℕ) : ZMod (m * B)) + (k : ZMod (m * B)) := by
  dsimp only
  let z := (x - x₀).valMinAbs + (d : ℤ)
  have hz : 0 ≤ z := by dsimp [z]; omega
  have hzt : z.toNat ≤ 2 * d := by omega
  obtain ⟨k, hk, he⟩ := enlarged_interval (B := B) (H := H) (lo := 0)
    (Nat.zero_le z.toNat) hzt hδ
  rw [Int.toNat_of_nonneg hz] at he
  simp only [Nat.sub_zero, Nat.cast_zero, zero_sub] at he hk
  refine ⟨k, ?_, ?_⟩
  · refine hk.trans_lt ?_
    apply Nat.mul_lt_mul_of_pos_right _ hB
    omega
  · have he' : (B : ℤ) * (x - x₀).valMinAbs + δ = -((((d + H : ℕ) * B : ℕ) : ℤ)) + k := by
      push_cast
      dsimp [z] at he
      linarith only [he]
    have hx : x = x₀ + ((x - x₀).valMinAbs : ZMod m) := by
      rw [ZMod.coe_valMinAbs, add_sub_cancel]
    conv_lhs => rw [hx, map_add, scaleHom_intCast]
    rw [add_assoc, ← Int.cast_add, he', Int.cast_add, Int.cast_neg, Int.cast_natCast,
      Int.cast_natCast, sub_eq_add_neg, add_assoc]

/-- A square of side `(2(d+H)+1) B` covers every enlarged footprint of
anchors within graph distance `d` of one anchor. -/
theorem footprints_subset_square {m B p H d : ℕ} [NeZero m] (hB : 0 < B) (x : Fin p → Site m m)
    (F : Fin p → Finset (Site (m * B) (m * B))) (i : Fin p)
    (hd : ∀ j, siteDist (x j) (x i) ≤ d)
    (hF : ∀ j, ∀ y ∈ F j, ∃ δ₁ δ₂ : ℤ, δ₁.natAbs ≤ H * B ∧ δ₂.natAbs ≤ H * B ∧
      y.1 = scaleHom m B _ (Nat.mul_comm _ _) (x j).1 + δ₁ ∧
      y.2 = scaleHom m B _ (Nat.mul_comm _ _) (x j).2 + δ₂) :
    ∃ o, bandSites F univ ⊆ square o ((2 * (d + H) + 1) * B) := by
  let f := scaleHom m B (m * B) (Nat.mul_comm _ _)
  let v := (d + H) * B
  refine ⟨(f (x i).1 - (v : ZMod (m * B)), f (x i).2 - (v : ZMod (m * B))), ?_⟩
  intro y hy
  obtain ⟨j, _, hj⟩ := mem_bandSites.mp hy
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hy₁, hy₂⟩ := hF j y hj
  have hd := hd j
  unfold siteDist at hd
  obtain ⟨k₁, hk₁, he₁⟩ := row_in_square hB (x j).1 (x i).1
    (Nat.le_of_add_right_le hd) hδ₁
  obtain ⟨k₂, hk₂, he₂⟩ := row_in_square hB (x j).2 (x i).2
    (Nat.le_of_add_left_le hd) hδ₂
  exact mem_image.mpr ⟨(k₁, k₂), mem_product.mpr ⟨mem_range.mpr hk₁, mem_range.mpr hk₂⟩,
    Prod.ext (he₁.symm.trans hy₁.symm) (he₂.symm.trans hy₂.symm)⟩

end SigmaModel.TiltCumulantDiameter
