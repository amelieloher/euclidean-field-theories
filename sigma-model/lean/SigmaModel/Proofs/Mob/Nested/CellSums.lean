module

public import SigmaModel.Defs.Mob.Geometry
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Reindexing embedded square sums, including planar cells (L5152–L5156, L5261). -/

public section

namespace SigmaModel.MobNested

private theorem cast_val {p s i : ℕ} (hp : p = 0 ∨ s ≤ p) (hi : i < s) :
    (i : ZMod p).val = i := by
  rcases hp with rfl | hp
  · exact Int.natAbs_natCast i
  · exact ZMod.val_natCast_of_lt (hi.trans_le hp)

/-- Embedded offsets index the square injectively, also for zero periods. -/
theorem site_injective {t w s : ℕ} (a : Site t w)
    (ht : t = 0 ∨ s ≤ t) (hw : w = 0 ∨ s ≤ w) :
    Function.Injective (mobSite (s := s) a) := by
  intro x y he
  have h := add_left_cancel he
  apply Prod.ext
  · apply Fin.ext
    simpa [cast_val ht x.1.isLt, cast_val ht y.1.isLt] using
      congrArg (fun z : Site t w => z.1.val) h
  · apply Fin.ext
    simpa [cast_val hw x.2.isLt, cast_val hw y.2.isLt] using
      congrArg (fun z : Site t w => z.2.val) h

/-- The square is the image of its lifted offsets. -/
theorem square_image {t w s : ℕ} (a : Site t w) :
    square a s = Finset.univ.image (mobSite (s := s) a) := by
  ext z
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i,j⟩, ⟨hi,hj⟩, rfl⟩
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩), rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x.1.val,x.2.val), ⟨x.1.isLt,x.2.isLt⟩, rfl⟩

/-- Sums over embedded squares can be taken over their lifted offsets. -/
theorem square_sum {t w s : ℕ} {E : Type*} [AddCommMonoid E]
    (a : Site t w) (ht : t = 0 ∨ s ≤ t) (hw : w = 0 ∨ s ≤ w)
    (f : Site t w → E) :
    ∑ x ∈ square a s, f x = ∑ x : MobOffset s, f (mobSite a x) := by
  rw [square_image, Finset.sum_image (site_injective a ht hw).injOn]

private def splitEquiv (s d : ℕ) : MobOffset d × MobOffset s ≃ MobOffset (s * d) :=
  (Equiv.prodProdProdComm (Fin d) (Fin d) (Fin s) (Fin s)).trans
    (Equiv.prodCongr
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm d s)))
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm d s))))

/-- The double sum over child cells is the sum over the parent offsets. -/
theorem nested_sum {t w s d : ℕ} {E : Type*} [AddCommMonoid E]
    (a : Site t w) (f : Site t w → E) :
    (∑ x : MobOffset d, ∑ y : MobOffset s,
      f (mobSite (a + (((s * x.1.val : ℕ) : ZMod t),
        ((s * x.2.val : ℕ) : ZMod w))) y)) =
    ∑ z : MobOffset (s * d), f (mobSite a z) := by
  rw [← Fintype.sum_prod_type (fun x : MobOffset d × MobOffset s =>
    f (mobSite (a + (((s * x.1.1.val : ℕ) : ZMod t),
      ((s * x.1.2.val : ℕ) : ZMod w))) x.2))]
  apply Fintype.sum_equiv (splitEquiv s d)
  intro x
  congr 1
  ext <;> simp [splitEquiv, mobSite, finProdFinEquiv, add_assoc, add_comm]

end SigmaModel.MobNested
