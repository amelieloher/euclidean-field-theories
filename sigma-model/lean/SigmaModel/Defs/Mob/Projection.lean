module

public import SigmaModel.Defs.Mob.Direction

/-!
# Projection products for the direction Gram matrix

p.mob.direction/ii, L5313–L5348. Each factor uses the parent direction and the
length of the averaged microscopic child directions. The last factor uses the
single microscopic spin at the bottom of the selected path.
-/

@[expose] public section

namespace SigmaModel

noncomputable section

/-- Mean of the child directions, with the same zero convention as `meanDir`. -/
def mobChildDirections {n s d sParent : ℕ} [NeZero sParent]
    (q : Config (MobOffset sParent) n) : Amb n :=
  ((d : ℝ) ^ 2)⁻¹ • ∑ a : MobOffset d,
    meanDir (fun x : MobOffset s => q (mobChild a x)) Finset.univ

/-- Product of the projected factors along the path to a microscopic offset.
The child product already begins with projection onto the child tangent space. -/
def mobProjectionProduct {n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    (j : ℕ) (q : Config (MobOffset (L ^ j)) n) (x : MobOffset (L ^ j)) :
    Matrix (Fin n) (Fin n) ℝ :=
  if _hj : j = 0 then mobProjection (q x : Amb n)
  else
    let k := costNextLevel B j
    let s := L ^ k
    let d := L ^ (j - k)
    let a : MobOffset d := (Fin.ofNat d (x.1.val / s), Fin.ofNat d (x.2.val / s))
    let y : MobOffset s := (Fin.ofNat s x.1.val, Fin.ofNat s x.2.val)
    let m := ‖mobChildDirections (s := s) (d := d) q‖
    let P := mobProjection (meanDir q Finset.univ)
    (Real.sqrt (B j / B k) / mobDenom ρ c (B j) m) •
      (mobProjectionProduct (L := L) ρ c B k (fun x' => q (mobChild a x')) y * P)
termination_by j
decreasing_by
  have hstep : 0 < max 1 ⌈B j ^ (2 / 3 : ℝ)⌉₊ :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact Nat.sub_lt (Nat.pos_of_ne_zero _hj) hstep

/-- The `x` block of the normalized adjoint derivative in L5339, before averaging over x. -/
def mobJacobianBlock {n : ℕ} {ι : Type*} [Fintype ι] (t : ℝ)
    (y : (ι → Amb n) → Amb n) (q : Config ι n) (x : ι) : Matrix (Fin n) (Fin n) ℝ :=
  (Real.sqrt t * Fintype.card ι) • Matrix.of (fun i j => mobJacobian y q j (x, i))

end

end SigmaModel
