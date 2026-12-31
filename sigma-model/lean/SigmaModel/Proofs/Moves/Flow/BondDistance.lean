module

public import SigmaModel.Proofs.Compact.Margins.Distance

/-! Bond-to-centre distance comparison for P2:L1602, L1645–1648. -/

public section

namespace SigmaModel.CompactFlow

open Compact Bg.PathGeometry

/-- The distance to a bond differs from the distance to a centre by at most
the radius containing both endpoints. -/
theorem bondDistance_sub_le {R : ℕ} (x y : Site R R) (e : Bond R) (k : ℕ)
    (hbase : siteDist y e.1 ≤ k) (htip : siteDist y e.tip ≤ k) :
    |(siteDist x y : ℝ) - bondDistance x e| ≤ k := by
  have hup : bondDistance x e ≤ siteDist x y + k :=
    (CompactMargins.bondDistance_triangle x y e).trans
      (Nat.add_le_add_left ((min_le_left _ _).trans hbase) _)
  have hlo : siteDist x y ≤ bondDistance x e + k := by
    unfold bondDistance
    rcases le_total (siteDist x e.1) (siteDist x e.tip) with h | h
    · rw [min_eq_left h]
      have ht := dist_triangle x e.1 y
      rw [dist_comm e.1 y] at ht
      omega
    · rw [min_eq_right h]
      have ht := dist_triangle x e.tip y
      rw [dist_comm e.tip y] at ht
      omega
  apply abs_le.mpr
  constructor
  · have hc : (bondDistance x e : ℝ) ≤ (siteDist x y : ℝ) + k := by exact_mod_cast hup
    linarith
  · have hc : (siteDist x y : ℝ) ≤ (bondDistance x e : ℝ) + k := by exact_mod_cast hlo
    linarith

end SigmaModel.CompactFlow
