module

public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Proofs.Foundations.GaussianDomination.Maximiser
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.S5.KernelRP.Reflection
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel

/-!
# Reflections of the torus across a bond

`paper/phi44eps.tex`, line 1095: the reflections of a torus of even side in the pairs of parallel planes `x_i = c + ½`, `x_i = c + ½ + N/2`. For `c ∈ ℤ/N`, `mirror i c` is `x_i ↦ 2c + 1 - x_i`, with the half
`x_i - c ∈ {1, …, N/2}`. By translation the matrix `-A(x,ϑy)` on the half is positive semidefinite (`posSemidef_mirror`), from the case `c = 0` in `torusKernelReflectionPositive`. Every nearest-neighbour bond is cut by one of these
reflections (`exists_reflection`).
-/

public section

open Finset

namespace Phi44Eps.Proofs

namespace GaussianDomination

variable {N : ℕ}

/-- The reflection `x_i ↦ 2c + 1 - x_i`. -/
@[expose] def mirror (i : Fin 3) (c : ZMod N) (x : TorusSite N) : TorusSite N := fun j => if j = i then c + (1 - (x j - c)) else x j

/-- The half `x_i - c ∈ {1, …, N/2}`. -/
@[expose] def InHalf (i : Fin 3) (c : ZMod N) (x : TorusSite N) : Prop := 0 < (x i - c).val ∧ (x i - c).val < N / 2 + 1

/-- Nearest neighbours on the torus. -/
@[expose] def Bond (x y : TorusSite N) : Prop := ∃ j : Fin 3, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1

/-- The matrix of `-A` on the torus. -/
@[expose] noncomputable def kineticMatrix (N : ℕ) [NeZero N] (ε : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ := fun x y => -torusKineticKernel N ε (x - y)

/-! ### One coordinate -/

section Coordinate

variable [NeZero N]

private theorem val_one_sub (hN : Even N) (t : ZMod N) : (1 - t).val + t.val = 1 ∨ (1 - t).val + t.val = N + 1 := by
  obtain ⟨m, hm⟩ := hN
  have h0 : 0 < N := NeZero.pos N
  have h : ((1 - t).val + t.val) % N = 1 := by rw [← ZMod.val_add, sub_add_cancel, ZMod.val_one'' (by omega)]
  have h1 := ZMod.val_lt (1 - t)
  have h2 := ZMod.val_lt t
  obtain hs | hs := lt_or_ge ((1 - t).val + t.val) N
  · rw [Nat.mod_eq_of_lt hs] at h
    exact .inl h
  · rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (by omega)] at h
    omega

private theorem val_add_one (hN : Even N) (t : ZMod N) : (t + 1).val = t.val + 1 ∨ (t + 1).val = 0 ∧ t.val + 1 = N := by
  obtain ⟨m, hm⟩ := hN
  have h0 : 0 < N := NeZero.pos N
  have h : (t + 1).val = (t.val + 1) % N := by rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  have h2 := ZMod.val_lt t
  obtain hs | hs := lt_or_ge (t.val + 1) N
  · rw [Nat.mod_eq_of_lt hs] at h
    exact .inl h
  · have he : t.val + 1 = N := by omega
    rw [he, Nat.mod_self] at h
    exact .inr ⟨h, he⟩

private theorem half_flip (hN : Even N) (t : ZMod N) : (0 < (1 - t).val ∧ (1 - t).val < N / 2 + 1) ↔ ¬(0 < t.val ∧ t.val < N / 2 + 1) := by
  have h := val_one_sub hN t
  have h1 := ZMod.val_lt (1 - t)
  have h2 := ZMod.val_lt t
  obtain ⟨m, hm⟩ := hN
  omega

private theorem half_cross (hN : Even N) (t : ZMod N) (h : ¬((0 < t.val ∧ t.val < N / 2 + 1) ↔ (0 < (t + 1).val ∧ (t + 1).val < N / 2 + 1))) :
    1 - t = t + 1 := by
  refine ZMod.val_injective N ?_
  have h3 := val_one_sub hN t
  have h4 := val_add_one hN t
  have h5 := ZMod.val_lt (t + 1)
  have h1 := ZMod.val_lt (1 - t)
  have h2 := ZMod.val_lt t
  obtain ⟨m, hm⟩ := hN
  omega

private theorem half_first (hN : Even N) (t : ZMod N) (ht : t = 0) : ¬((0 < t.val ∧ t.val < N / 2 + 1) ↔ (0 < (t + 1).val ∧ (t + 1).val < N / 2 + 1)) := by
  have h0 : 0 < N := NeZero.pos N
  obtain ⟨m, hm⟩ := hN
  rw [ht, zero_add, ZMod.val_zero, ZMod.val_one'' (by omega)]
  omega

end Coordinate

/-! ### The reflections -/

private theorem mirror_mirror (i : Fin 3) (c : ZMod N) (x : TorusSite N) : mirror i c (mirror i c x) = x := by
  funext j
  by_cases h : j = i
  · simp only [mirror, h, ite_true]
    abel
  · simp only [mirror, h, ite_false]

private theorem mirror_add_single (i j : Fin 3) (c : ZMod N) (x : TorusSite N) :
    mirror i c (x + Pi.single j 1) = if j = i then mirror i c x - Pi.single j 1 else mirror i c x + Pi.single j 1 := by
  funext k
  by_cases hj : j = i
  · subst hj
    by_cases hk : k = j
    · subst hk
      simp only [mirror, ite_true, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      abel
    · simp [mirror, hk]
  · by_cases hk : k = i
    · subst hk
      simp [mirror, hj, Ne.symm hj]
    · simp [mirror, hj, hk]

private theorem bond_mirror (i : Fin 3) (c : ZMod N) {x y : TorusSite N} (h : Bond x y) : Bond (mirror i c x) (mirror i c y) := by
  have key (x : TorusSite N) (j : Fin 3) : Bond (mirror i c x) (mirror i c (x + Pi.single j 1)) := by
    refine ⟨j, ?_⟩
    rw [mirror_add_single]
    split_ifs
    · exact .inr (sub_add_cancel _ _).symm
    · exact .inl rfl
  obtain ⟨j, rfl | rfl⟩ := h
  · exact key x j
  · obtain ⟨k, hk⟩ := key y j
    exact ⟨k, hk.symm⟩

variable [NeZero N]

private theorem inHalf_mirror (hN : Even N) (i : Fin 3) (c : ZMod N) (x : TorusSite N) : InHalf i c (mirror i c x) ↔ ¬InHalf i c x := by
  simp only [InHalf, mirror, ite_true, add_sub_cancel_left]
  exact half_flip hN _

private theorem mirror_eq_of_cross (hN : Even N) (i j : Fin 3) (c : ZMod N) (x : TorusSite N) (h : ¬(InHalf i c x ↔ InHalf i c (x + Pi.single j 1))) :
    mirror i c x = x + Pi.single j 1 := by
  by_cases hj : j = i
  · subst hj
    simp only [InHalf, Pi.add_apply, Pi.single_eq_same, add_sub_right_comm] at h
    have h1 := half_cross hN _ h
    funext k
    by_cases hk : k = j
    · subst hk
      simp only [mirror, ite_true, Pi.add_apply, Pi.single_eq_same, h1]
      abel
    · simp [mirror, hk]
  · exact absurd (by simp [InHalf, Ne.symm hj]) h

private theorem isBondReflection_mirror (hN : Even N) (i : Fin 3) (c : ZMod N) : IsBondReflection Bond (mirror i c) (InHalf i c) where
  involutive := mirror_mirror i c
  swap := inHalf_mirror hN i c
  map _ _ := bond_mirror i c
  cross x y h hP := by
    obtain ⟨j, rfl | rfl⟩ := h
    · exact mirror_eq_of_cross hN i j c x hP
    · rw [← mirror_eq_of_cross hN i j c y fun h => hP h.symm, mirror_mirror]

/-- Every bond is cut by a reflection. -/
theorem exists_reflection (hN : Even N) {x y : TorusSite N} (h : Bond x y) :
    ∃ (i : Fin 3) (c : ZMod N), IsBondReflection Bond (mirror i c) (InHalf i c) ∧ ¬(InHalf i c x ↔ InHalf i c y) := by
  have key (x : TorusSite N) (j : Fin 3) : ¬(InHalf j (x j) x ↔ InHalf j (x j) (x + Pi.single j 1)) := by
    simp only [InHalf, Pi.add_apply, Pi.single_eq_same, add_sub_right_comm]
    exact half_first hN _ (sub_self _)
  obtain ⟨j, rfl | rfl⟩ := h
  · exact ⟨j, x j, isBondReflection_mirror hN j _, key x j⟩
  · exact ⟨j, y j, isBondReflection_mirror hN j _, fun h => key y j h.symm⟩

/-- A function that is constant along the bonds is constant. -/
theorem eq_of_bond {u : TorusField N} (hu : ∀ x y, Bond x y → u x = u y) (x : TorusSite N) : u x = u 0 := by
  have key (y : TorusSite N) (j : Fin 3) (n : ℕ) : u (y + Pi.single j (n : ZMod N)) = u y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, Nat.cast_succ, Pi.single_add, ← add_assoc]
      exact (hu _ _ ⟨j, .inl rfl⟩).symm
  have hx : x = 0 + Pi.single 0 (((x 0).val : ℕ) : ZMod N) + Pi.single 1 (((x 1).val : ℕ) : ZMod N) + Pi.single 2 (((x 2).val : ℕ) : ZMod N) := by
    simp only [ZMod.natCast_zmod_val]
    funext k
    fin_cases k <;> simp
  rw [hx, key, key, key]

/-! ### The matrix of `-A` -/

/-- The sign change of one coordinate. -/
private def flip (i : Fin 3) (x : TorusSite N) : TorusSite N := fun j => if j = i then -x j else x j

omit [NeZero N] in
private theorem flip_flip (i : Fin 3) (x : TorusSite N) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

private theorem torusLaplaceKernel_flip (F : ℝ → ℝ) (i : Fin 3) (x : TorusSite N) : torusLaplaceKernel N F (flip i x) = torusLaplaceKernel N F x := by
  apply Complex.ofReal_injective
  rw [Fourier.torusLaplaceKernel_eq_sum_char, Fourier.torusLaplaceKernel_eq_sum_char]
  congr 1
  let e : TorusSite N ≃ TorusSite N := ⟨flip i, flip i, flip_flip i, flip_flip i⟩
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun k _ => ?_
  have h1 : Fourier.torusChar (flip i k) (flip i x) = Fourier.torusChar k x := by
    refine prod_congr rfl fun j _ => ?_
    by_cases h : j = i <;> simp [flip, h]
  have h2 : lapSymbol (torusMomentum (flip i k)) = lapSymbol (torusMomentum k) := by
    simp only [lapSymbol, Fourier.cos_torusMomentum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · simp only [flip, h, ite_true, AddChar.map_neg_eq_conj, Complex.conj_re]
    · simp only [flip, h, ite_false]
  change (F (lapSymbol (torusMomentum (flip i k))) : ℂ) * Fourier.torusChar (flip i k) (flip i x) = _
  rw [h1, h2]

theorem kineticMatrix_mirror (ε : ℝ) (i : Fin 3) (c : ZMod N) (x y : TorusSite N) :
    kineticMatrix N ε (mirror i c x) (mirror i c y) = kineticMatrix N ε x y := by
  have h : mirror i c x - mirror i c y = flip i (x - y) := by
    funext j
    by_cases h : j = i
    · simp only [mirror, flip, h, ite_true, Pi.sub_apply]
      abel
    · simp only [mirror, flip, h, ite_false, Pi.sub_apply]
  rw [kineticMatrix, kineticMatrix, h, torusKineticKernel, torusLaplaceKernel_flip, torusKineticKernel]

theorem kineticMatrix_isSymm (ε : ℝ) : (kineticMatrix N ε).IsSymm := by
  refine Matrix.IsSymm.ext fun x y => ?_
  have h (z : TorusSite N) : torusKineticKernel N ε (-z) = torusKineticKernel N ε z := (torusFourier N).2.2.2.2.2.1 _ z
  rw [kineticMatrix, kineticMatrix, ← h, neg_sub]

/-- `-A(x,ϑy)` is positive semidefinite on the half, for every reflection. -/
theorem posSemidef_mirror {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hN : Even N) (i : Fin 3) (c : ZMod N) :
    Matrix.PosSemidef fun x y : {x : TorusSite N // InHalf i c x} => kineticMatrix N ε x (mirror i c y) := by
  classical
  refine .of_dotProduct_mulVec_nonneg ?_ fun a => ?_
  · ext x y
    change kineticMatrix N ε y (mirror i c x) = kineticMatrix N ε x (mirror i c y)
    rw [← kineticMatrix_mirror ε i c, mirror_mirror]
    exact (kineticMatrix_isSymm ε).apply _ _
  · let τ : TorusSite N := Pi.single i c
    let a' : TorusField N := fun x => if h : InHalf i c (x + τ) then a ⟨x + τ, h⟩ else 0
    have hs (x : TorusSite N) (h : a' x ≠ 0) : 0 < (x i).val ∧ (x i).val < N / 2 + ((1 : Fin 2) : ℕ) := by
      by_cases h' : InHalf i c (x + τ)
      · simpa [InHalf, τ] using h'
      · exact absurd (dite_eq_right h') h
    have hpos := torusKernelReflectionPositive ε hε N hN i 1 a' hs
    have hsum (f : TorusSite N → ℝ → ℝ) (hf : ∀ x, f x 0 = 0) : ∑ x, f (x + τ) (a' x) = ∑ x : {x // InHalf i c x}, f x (a x) := by
      let a₁ : TorusField N := fun x => if h : InHalf i c x then a ⟨x, h⟩ else 0
      have h1 : ∑ x, f (x + τ) (a' x) = ∑ x, f x (a₁ x) := Equiv.sum_comp (Equiv.addRight τ) fun x => f x (a₁ x)
      rw [h1, ← Fintype.sum_subtype_add_sum_subtype (InHalf i c) fun x => f x (a₁ x)]
      have h2 : ∑ x : {x // ¬InHalf i c x}, f x (a₁ x) = 0 := sum_eq_zero fun x _ => by simp only [a₁, dite_eq_right x.2, hf]
      rw [h2, add_zero]
      exact sum_congr rfl fun x _ => by simp only [a₁, dite_eq_left x.2]
    have hk (x y : TorusSite N) : -torusKineticKernel N ε (x - fun j => if j = i then (((1 : Fin 2) : ℕ) : ZMod N) - y j else y j) =
        kineticMatrix N ε (x + τ) (mirror i c (y + τ)) := by
      rw [kineticMatrix]
      congr 2
      funext j
      by_cases h : j = i
      · subst h
        simp only [mirror, ite_true, Pi.sub_apply, Pi.add_apply, τ, Pi.single_eq_same, Fin.val_one, Nat.cast_one]
        abel
      · simp [mirror, h, τ]
    simp only [hk] at hpos
    have e1 (x : TorusSite N) (t : ℝ) : ∑ y, t * kineticMatrix N ε x (mirror i c (y + τ)) * a' y =
        ∑ y : {x // InHalf i c x}, t * kineticMatrix N ε x (mirror i c y) * a y :=
      hsum (fun y s => t * kineticMatrix N ε x (mirror i c y) * s) fun _ => mul_zero _
    simp only [e1] at hpos
    rw [hsum (fun x t => ∑ y : {x // InHalf i c x}, t * kineticMatrix N ε x (mirror i c y) * a y) fun _ => by simp only [zero_mul, sum_const_zero]] at hpos
    refine hpos.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, star_trivial, mul_sum, mul_assoc]

end GaussianDomination

end Phi44Eps.Proofs
