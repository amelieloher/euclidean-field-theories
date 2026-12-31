module

public import SigmaModel.Defs.Gap.Vertex

/-! Cyclic rectangle enlargements for GapRatioUpgrade, P2:L6040–6046. -/

public section

namespace SigmaModel.GapRatioUpgrade

open Gap

theorem expand_expand {w : ℕ} (D : Rectangle w) (s t : ℕ) :
    (D.expand s).expand t = D.expand (s+t) := by
  cases D
  simp [Rectangle.expand, Nat.mul_add, Nat.cast_add, sub_sub, add_assoc]

theorem expand_zero {w : ℕ} (D : Rectangle w) : D.expand 0 = D := by
  cases D
  simp [Rectangle.expand]

theorem longest_expand {w : ℕ} (D : Rectangle w) (s : ℕ) :
    (D.expand s).longest = D.longest + 2*s := by
  simp [Rectangle.longest, Rectangle.expand, max_add_add_right]

theorem card_expand_le {w : ℕ} (D : Rectangle w) (s : ℕ) :
    (D.expand s).sites.card ≤ (D.longest + 2*s)^2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range, pow_two]
  exact Nat.mul_le_mul
    (Nat.add_le_add_right (le_max_left _ _) _) (Nat.add_le_add_right (le_max_right _ _) _)

private theorem cast_shift_index {w a k : ℕ} {b : ℤ} (hb : b.natAbs ≤ k) :
    (↑((a + (k : ℤ) + b).toNat) : ZMod w) = (a : ZMod w) + k + b := by
  have h : 0 ≤ (a : ℤ) + k + b := by omega
  simpa only [Int.cast_natCast, Int.cast_add] using
    congrArg (fun z : ℤ => (z : ZMod w)) (Int.toNat_of_nonneg h)

theorem mem_expand_of_dist_le {w : ℕ} (D : Rectangle w) {x y : Site w w} {k : ℕ}
    (hx : x ∈ D.sites) (h : siteDist x y ≤ k) : y ∈ (D.expand k).sites := by
  obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  simp only [Finset.mem_range] at hi hj
  let x := D.origin + ((i : ZMod w),(j : ZMod w))
  let a := (x.1 - y.1).valMinAbs
  let b := (x.2 - y.2).valMinAbs
  change a.natAbs + b.natAbs ≤ k at h
  have ha : (-a).natAbs ≤ k := by rw [Int.natAbs_neg]; omega
  have hb : (-b).natAbs ≤ k := by rw [Int.natAbs_neg]; omega
  have hae : (a : ZMod w) = x.1 - y.1 := ZMod.coe_valMinAbs _
  have hbe : (b : ZMod w) = x.2 - y.2 := ZMod.coe_valMinAbs _
  refine Finset.mem_image.mpr ⟨
    (((i : ℤ)+k-a).toNat, ((j : ℤ)+k-b).toNat), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_range.mpr (by change _ < D.width + 2*k; omega)
  · exact Finset.mem_range.mpr (by change _ < D.height + 2*k; omega)
  · apply Prod.ext
    · change D.origin.1 - (k : ZMod w) + (↑(((i : ℤ)+k-a).toNat) : ZMod w) = y.1
      rw [show (i : ℤ)+k-a = (i : ℤ)+k+(-a) by abel, cast_shift_index ha, Int.cast_neg, hae]
      change D.origin.1 - (k : ZMod w) + (i + k + -(D.origin.1 + i - y.1)) = y.1
      abel
    · change D.origin.2 - (k : ZMod w) + (↑(((j : ℤ)+k-b).toNat) : ZMod w) = y.2
      rw [show (j : ℤ)+k-b = (j : ℤ)+k+(-b) by abel, cast_shift_index hb, Int.cast_neg, hbe]
      change D.origin.2 - (k : ZMod w) + (j + k + -(D.origin.2 + j - y.2)) = y.2
      abel

theorem expand_mono {w : ℕ} (D : Rectangle w) {s t : ℕ} (hst : s ≤ t) :
    (D.expand s).sites ⊆ (D.expand t).sites := by
  intro x hx
  rw [← Nat.add_sub_of_le hst, ← expand_expand]
  exact mem_expand_of_dist_le _ hx (by simp [siteDist])

theorem expand_separated {w : ℕ} (D : Rectangle w) (s t : ℕ)
    {x y : Site w w} (hx : x ∈ (D.expand s).sites) (hy : y ∉ (D.expand (s+t)).sites) :
    t ≤ siteDist x y := by
  by_contra! h
  exact hy (expand_expand D s t ▸ mem_expand_of_dist_le (D.expand s) hx h.le)

end SigmaModel.GapRatioUpgrade
