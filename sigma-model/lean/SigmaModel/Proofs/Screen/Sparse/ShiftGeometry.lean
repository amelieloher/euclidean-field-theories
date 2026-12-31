module

public import SigmaModel.Statements.Screen.Sparse
public import SigmaModel.Proofs.Cost.Tuples.Geometry

/-!
# Good diagonal shifts for the sparse trace product (L6134)

A diagonal shift is bad for a coordinate only at one of the next
`ℓ + 1` residues. Counting their union gives the needed frequency.
-/

public section

namespace SigmaModel.ScreenSparse

private theorem good_residue {v W : ℕ} [NeZero W] (x k : ZMod W)
    (hk : ∀ l : Fin (v + 1), k ≠ x + (l.val : ZMod W)) :
    0 < (x - k).val ∧ (x - k).val + v < W := by
  let d := (x - k).val
  have hd : (d : ZMod W) = x - k := ZMod.natCast_zmod_val _
  have hdW : d < W := ZMod.val_lt _
  have hd0 : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    have he : k = x + ((⟨0, by omega⟩ : Fin (v + 1)).val : ZMod W) := by
      rw [hz, Nat.cast_zero] at hd
      simp [sub_eq_zero.mp hd.symm]
    exact hk ⟨0, by omega⟩ he
  refine ⟨hd0, ?_⟩
  by_contra! h
  let l : Fin (v + 1) := ⟨W - d, by omega⟩
  have he : (d : ZMod W) + (l.val : ZMod W) = 0 := by
    rw [← Nat.cast_add, show d + l.val = W by dsimp [l]; omega, ZMod.natCast_self]
  rw [hd] at he
  exact hk l (by linear_combination -he)

/-- The shifts avoiding either of the coordinate seam intervals. -/
def goodShifts {t w W : ℕ} [NeZero W] (ht : W ∣ t) (hw : W ∣ w)
    (a : Site t w) (v : ℕ) : Finset (ZMod W) :=
  Finset.univ \ (Finset.univ : Finset (Fin 2 × Fin (v + 1))).image fun p =>
    (if p.1 = 0 then ZMod.castHom ht (ZMod W) a.1
      else ZMod.castHom hw (ZMod W) a.2) + (p.2.val : ZMod W)

theorem goodShifts_card {t w W : ℕ} [NeZero W] (ht : W ∣ t) (hw : W ∣ w)
    (a : Site t w) (v : ℕ) :
    W ≤ (goodShifts ht hw a v).card + 2 * (v + 1) := by
  classical
  unfold goodShifts
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2 × Fin (v + 1))))
    (f := fun p => (if p.1 = 0 then ZMod.castHom ht (ZMod W) a.1
      else ZMod.castHom hw (ZMod W) a.2) + (p.2.val : ZMod W))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  omega

private theorem red_val {t W : ℕ} [NeZero t] [NeZero W] (ht : W ∣ t) (a : ZMod t) :
    (ZMod.castHom ht (ZMod W) a).val = a.val % W := by
  rw [ZMod.castHom_apply]
  cases t with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ t => exact ZMod.val_natCast W _

theorem goodShifts_fit {t w W : ℕ} [NeZero t] [NeZero w] [NeZero W]
    (ht : W ∣ t) (hw : W ∣ w) (a : Site t w) (v : ℕ)
    {k : ZMod W} (hk : k ∈ goodShifts ht hw a v) :
    let o : Site t w := ((k.val : ZMod t), (k.val : ZMod w))
    (0 < (a - o).1.val % W ∧ (a - o).1.val % W + v < W) ∧
    (0 < (a - o).2.val % W ∧ (a - o).2.val % W + v < W) := by
  have h (p : Fin 2) (l : Fin (v + 1)) :
      k ≠ (if p = 0 then ZMod.castHom ht (ZMod W) a.1
        else ZMod.castHom hw (ZMod W) a.2) + (l.val : ZMod W) := by
    intro he
    exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_image.mpr ⟨(p,l), Finset.mem_univ _, he.symm⟩)
  dsimp only
  constructor
  · have hg := good_residue (ZMod.castHom ht (ZMod W) a.1) k (fun l => by simpa using h 0 l)
    have he : (ZMod.castHom ht (ZMod W)) (a.1 - (k.val : ZMod t)) =
        (ZMod.castHom ht (ZMod W)) a.1 - k := by rw [map_sub, map_natCast, ZMod.natCast_zmod_val]
    rw [← he, red_val ht] at hg
    exact hg
  · have hg := good_residue (ZMod.castHom hw (ZMod W) a.2) k (fun l => by simpa using h 1 l)
    have he : (ZMod.castHom hw (ZMod W)) (a.2 - (k.val : ZMod w)) =
        (ZMod.castHom hw (ZMod W)) a.2 - k := by rw [map_sub, map_natCast, ZMod.natCast_zmod_val]
    rw [← he, red_val hw] at hg
    exact hg

end SigmaModel.ScreenSparse
