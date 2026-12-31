module

public import SigmaModel.Defs.Tilt.Rectangles
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Tilt.RectangleMoments.Geometry

/-!
# Tile geometry for TiltPositive (P2:L5305–5309, P2:L5370–5375)
-/

public section

open Finset

namespace SigmaModel.TiltPositive

open Tilt CostTuples

private theorem tile_offset_lt {h b t q v : ℕ} (hq : q < h/b)
    (hv : v < b-2*t*collar b) : b*q+t*collar b+v < h := by
  have hh : b*(q+1) ≤ h :=
    (Nat.mul_le_mul_left b (Nat.succ_le_of_lt hq)).trans (Nat.mul_div_le h b)
  have ht : 2*t*collar b = 2*(t*collar b) := by ring
  rw [Nat.mul_succ] at hh
  omega

theorem trimmed_subset_square {R h b t : ℕ} {o : Site R R} (i : Tile h b) :
    trimmed o i t ⊆ square o h := by
  intro x hx
  unfold trimmed at hx
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_square_coords.mp hx
  exact mem_square_coords.mpr ⟨_, tile_offset_lt i.1.isLt ha, _, tile_offset_lt i.2.isLt hc,
    by simp [squareCorner, add_assoc]⟩

theorem square_side_div_bound {b h : ℕ} (hb : 0 < b) (hbh : b ≤ h) :
    h ^ 2 ≤ 4 * b ^ 2 * Fintype.card (Tile h b) := by
  have hq : 0 < h/b := Nat.div_pos hbh hb
  have hd := Nat.mod_add_div h b
  have hr := Nat.mod_lt h hb
  have h1 : b ≤ b*(h/b) := by
    simpa using Nat.mul_le_mul_left b (show 1 ≤ h/b by omega)
  have h2 : h ≤ 2 * (b*(h/b)) := by omega
  calc
    h^2 ≤ (2 * (b*(h/b)))^2 := Nat.pow_le_pow_left h2 _
    _ = _ := by simp only [Tile, Fintype.card_prod, Fintype.card_fin]; ring

theorem trimmed_disjoint {R h b t : ℕ} {o : Site R R} {i j : Tile h b}
    (hR : 2*h ≤ R) (hgap : 0 < 2*t*collar b) (hij : i ≠ j) :
    Disjoint (trimmed o i t) (trimmed o j t) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h := TiltRectangleMoments.trimmed_dist o hR hij hx hy
  exact (Nat.not_lt_zero _ (hgap.trans_le (by simpa [siteDist] using h)))

theorem trimmed_translate {R h b t : ℕ} (z : Site R R) (i : Tile h b) :
    trimmed z i t = (trimmed (0 : Site R R) i t).image (fun y => z+y) := by
  unfold trimmed square
  rw [Finset.image_image]
  simp [add_assoc, Function.comp_def]

theorem square_sub_mem {R h : ℕ} {o x y : Site R R}
    (hx : x ∈ square o h) (hy : y ∈ square 0 h) :
    x-y ∈ square (o - ((h : ZMod R), (h : ZMod R))) (2*h+1) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_square_coords.mp hx
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_square_coords.mp hy
  refine mem_square_coords.mpr ⟨h+a-c, by omega, h+b-d, by omega, ?_⟩
  apply Prod.ext
  · change o.1 + (a : ZMod R) - (0 + (c : ZMod R)) = o.1 - (h : ZMod R) + _
    push_cast [Nat.cast_sub (show c ≤ h+a by omega)]
    abel
  · change o.2 + (b : ZMod R) - (0 + (d : ZMod R)) = o.2 - (h : ZMod R) + _
    push_cast [Nat.cast_sub (show d ≤ h+b by omega)]
    abel

theorem card_shift_square_le {R h : ℕ} (o : Site R R) (hh : 0 < h) :
    (square (o - ((h : ZMod R), (h : ZMod R))) (2*h+1)).card ≤ 9*h^2 := by
  unfold square
  apply Finset.card_image_le.trans
  simp only [card_product, card_range]
  exact (Nat.mul_le_mul (show 2*h+1 ≤ 3*h by omega) (show 2*h+1 ≤ 3*h by omega)).trans_eq
    (by ring)

end SigmaModel.TiltPositive
