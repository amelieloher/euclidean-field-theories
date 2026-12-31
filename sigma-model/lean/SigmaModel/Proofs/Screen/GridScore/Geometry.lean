module

public import SigmaModel.Statements.Screen.Grid
public import SigmaModel.Proofs.Cost.Separation.Partition
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
Grid strips in an embedded square, L6102–L6109 of ScreenGridProjectedScore.
Counting uses the reduction homomorphism to coordinates modulo the grid spacing.
-/

public section

namespace SigmaModel.ScreenGridScore

variable {t w S : ℕ}

private theorem grid_coord {p S : ℕ} (hd : S ∣ p) (x : ZMod p)
    (hx : x.valMinAbs % (S : ℤ) = 0) : ZMod.castHom hd (ZMod S) x = 0 := by
  rw [← ZMod.coe_valMinAbs x, map_intCast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero hx)

private theorem near_coord {p S R : ℕ} (hd : S ∣ p) (o x z : ZMod p)
    (hz : (z - o).valMinAbs % (S : ℤ) = 0)
    (h : (x - z).valMinAbs.natAbs ≤ R) :
    ∃ d ∈ Finset.Icc (-(R : ℤ)) R, ZMod.castHom hd (ZMod S) (x - o) = (d : ZMod S) := by
  refine ⟨(x - z).valMinAbs, Finset.mem_Icc.mpr (by omega), ?_⟩
  have he := grid_coord hd (z - o) hz
  rw [← sub_add_sub_cancel x z o, map_add, he, add_zero]
  exact (congrArg (ZMod.castHom hd (ZMod S)) (ZMod.coe_valMinAbs (x - z))).symm.trans
    (map_intCast _ _)

private def residues (S R : ℕ) (a : ZMod S) : Finset (ZMod S) :=
  (Finset.Icc (-(R : ℤ)) R).image (fun d : ℤ => (d : ZMod S) - a)

private theorem residues_card (S R : ℕ) (a : ZMod S) :
    (residues S R a).card ≤ 2 * R + 1 := by
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

private theorem coordinate_count {S R : ℕ} (hS : 0 < S) (a : ZMod S) :
    ((Finset.range (10 * S)).filter (fun i : ℕ => (i : ZMod S) ∈ residues S R a)).card ≤
      10 * (2 * R + 1) := by
  let : NeZero S := ⟨hS.ne'⟩
  let f (i : ℕ) := (i / S, (i : ZMod S))
  have hf (i : ℕ) (hi : i ∈ (Finset.range (10 * S)).filter
      (fun i : ℕ => (i : ZMod S) ∈ residues S R a)) :
      f i ∈ Finset.range 10 ×ˢ residues S R a := by
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hi.1)), hi.2⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have h₁ := congrArg Prod.fst hij
    have h₂ := congrArg (fun z : ℕ × ZMod S => z.2.val) hij
    simp only [f, ZMod.val_natCast] at h₁ h₂
    rw [← Nat.mod_add_div i S, ← Nat.mod_add_div j S, h₁, h₂]
  refine (Finset.card_le_card_of_injOn f hf hinj.injOn).trans ?_
  rw [Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul_left _ (residues_card S R a)

theorem grid_strip_card (hS : 0 < S) (ht : S ∣ t) (hw : S ∣ w)
    (a o : Site t w) (R : ℕ) (D : Finset (Site t w))
    (hD : D ⊆ square a (10 * S))
    (hnear : ∀ x ∈ D, ∃ z, onScreenGrid o S z ∧ siteDist x z ≤ R) :
    D.card ≤ 200 * S * (2 * R + 1) := by
  classical
  let av := ZMod.castHom ht (ZMod S) (a.1 - o.1)
  let aw := ZMod.castHom hw (ZMod S) (a.2 - o.2)
  let V := (Finset.range (10 * S)).filter (fun i : ℕ => (i : ZMod S) ∈ residues S R av)
  let H := (Finset.range (10 * S)).filter (fun i : ℕ => (i : ZMod S) ∈ residues S R aw)
  let P := V ×ˢ Finset.range (10 * S) ∪ Finset.range (10 * S) ×ˢ H
  let f (ij : ℕ × ℕ) : Site t w := a + ((ij.1 : ZMod t), (ij.2 : ZMod w))
  have hd : D ⊆ P.image f := by
    intro x hx
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp (hD hx)
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    obtain ⟨z, hz, hdist⟩ := hnear _ hx
    have hcoord :
        ((f ij).1 - z.1).valMinAbs.natAbs ≤ R ∧
          ((f ij).2 - z.2).valMinAbs.natAbs ≤ R := by
      change ((f ij).1 - z.1).valMinAbs.natAbs +
        ((f ij).2 - z.2).valMinAbs.natAbs ≤ R at hdist
      exact ⟨by omega, by omega⟩
    refine Finset.mem_image.mpr ⟨ij, ?_, rfl⟩
    rcases hz with hz | hz
    · obtain ⟨d, hd, he⟩ := near_coord ht o.1 (f ij).1 z.1 hz hcoord.1
      have he' : ZMod.castHom ht (ZMod S) ((f ij).1 - o.1) =
          av + (ij.1 : ZMod S) := by
        change ZMod.castHom ht (ZMod S) (a.1 + (ij.1 : ZMod t) - o.1) = _
        rw [add_sub_right_comm, map_add, map_natCast]
      rw [he'] at he
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hi, Finset.mem_image.mpr
          ⟨d, hd, by rw [← he, add_comm, add_sub_cancel_right]⟩⟩, hj⟩))
    · obtain ⟨d, hd, he⟩ := near_coord hw o.2 (f ij).2 z.2 hz hcoord.2
      have he' : ZMod.castHom hw (ZMod S) ((f ij).2 - o.2) =
          aw + (ij.2 : ZMod S) := by
        change ZMod.castHom hw (ZMod S) (a.2 + (ij.2 : ZMod w) - o.2) = _
        rw [add_sub_right_comm, map_add, map_natCast]
      rw [he'] at he
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr
        ⟨hi, Finset.mem_filter.mpr ⟨hj, Finset.mem_image.mpr
          ⟨d, hd, by rw [← he, add_comm, add_sub_cancel_right]⟩⟩⟩))
  calc
    D.card ≤ (P.image f).card := Finset.card_le_card hd
    _ ≤ P.card := Finset.card_image_le
    _ ≤ (V ×ˢ Finset.range (10 * S)).card + (Finset.range (10 * S) ×ˢ H).card :=
      Finset.card_union_le _ _
    _ ≤ (10 * (2 * R + 1)) * (10 * S) + (10 * S) * (10 * (2 * R + 1)) := by
      simp only [Finset.card_product, Finset.card_range]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (coordinate_count hS av))
        (Nat.mul_le_mul_left _ (coordinate_count hS aw))
    _ = _ := by ring

end SigmaModel.ScreenGridScore

