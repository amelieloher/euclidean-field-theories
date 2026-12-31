module

public import SigmaModel.Proofs.Mob.Radial.ReferenceTest
public import SigmaModel.Proofs.Mob.Radial.Cells
public import SigmaModel.Proofs.Mob.Radial.Translation

/-!
# Restoring the reference averages
L5173–L5184 and L5257–L5261. The alignment of the common reference
is the average of the microscopic amplitude ratios.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinMeanProof MobRadialTranslation
open scoped ENNReal

/-- Normalization at the origin and its translations. -/
theorem normalized_reference {n L r : ℕ} {φ : ℝ → ℝ} {g : ℕ → StepGrid}
    {b B : ℕ → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {A s : ℝ} {K : ℕ}
    (hL : 0 < L) (hg : g = fun _ => ordinaryGrid φ L) (hA : 0 ≤ A)
    (hs : 0 < s) (_hB : 0 < B r)
    (T : SpinPredictionData n 1 g b 0) (hT : SpinPredictionTests C B r A K T)
    (hratio : ∀ x, |T.amplitude r x / s - 1| ≤ A / B r)
    (hshift : ∀ x z (q : Config Lattice n),
      T.test r (x + ((L:ℤ)^r) • z) (fun y => q y.1) =
        T.test r x (fun y => q (y.1+z)))
    (hamp : ∀ x z, T.amplitude r (x + ((L:ℤ)^r) • z) = T.amplitude r x) :
    ∃ (v : ℝ) (V : ReferenceTest (n := n) (l := 1)
        (S := spinWindow 0 (spinRadius 1 (b r))) A
        (fun y => A * spinDecay (euclNorm (y.1-0)))),
      0 < v ∧ |v-1| ≤ A/B r ∧
      ∀ (q : Config Lattice n) (z : Lattice),
        s⁻¹ • spinCellMean (L^r) z none (fun x =>
          T.amplitude r x • T.test r x (fun y => q y.1)) =
          v • V.val (fun y => q (y.1+z)) := by
  obtain ⟨V,hpos,hV⟩ := referenceTest_at hL hg hA T hT 0
  let S := spinDescendants (L^r) 0 none
  let a := ∑ x ∈ S, T.amplitude r x
  let N := (S.card : ℝ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Finset.card_pos.mpr (descendants_nonempty (pow_pos hL r) 0 none))
  let v := s⁻¹ * N⁻¹ * a
  have hv : 0 < v := by dsimp [v]; exact mul_pos (mul_pos (inv_pos.mpr hs) (inv_pos.mpr hN)) hpos
  have heq : v-1 = N⁻¹ * (∑ x ∈ S, (T.amplitude r x / s - 1)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    change s⁻¹ * N⁻¹ * a - 1 = N⁻¹ * (a*s⁻¹ - N)
    field_simp
  refine ⟨v,V,hv,?_,?_⟩
  · rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le)]
    calc
      _ ≤ N⁻¹ * (∑ x ∈ S, |T.amplitude r x / s - 1|) :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ N⁻¹ * (∑ _x ∈ S, A/B r) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hratio x) (by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  · intro q z
    have hz : z = 0+z := (zero_add z).symm
    nth_rw 1 [hz]
    rw [cellMean_translate]
    have he : (fun x => T.amplitude r (x + ((L^r : ℕ) : ℤ) • z) •
          T.test r (x + ((L^r : ℕ) : ℤ) • z) (fun y => q y.1)) =
        (fun x => T.amplitude r x • T.test r x (fun y => q (y.1+z))) := by
      funext x
      rw [Nat.cast_pow, hamp x z, hshift x z q]
    rw [he]
    change s⁻¹ • spinCellMean (L^r) 0 none (fun x =>
      T.amplitude r x • T.test r x (fun y => q (y.1+z))) = _
    unfold spinCellMean
    dsimp only
    rw [smul_smul, ← hV (fun y => q (y+z)), smul_smul]

/-- Group the reference test over any larger lifted cell, using the same normalization. -/
theorem normalized_reference_mean {n L r k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {A s v : ℝ} (hr : r ≤ k) (T : SpinPredictionData n 1 g b 0)
    (V : ReferenceTest (n := n) (l := 1) (S := spinWindow 0 (spinRadius 1 (b r))) A
        (fun y => A * spinDecay (euclNorm (y.1-0))))
    (hV : ∀ (q : Config Lattice n) (z : Lattice),
        s⁻¹ • spinCellMean (L^r) z none (fun x =>
          T.amplitude r x • T.test r x (fun y => q y.1)) =
          v • V.val (fun y => q (y.1+z)))
    (q : Config Lattice n) (a : Lattice) :
    s⁻¹ • spinCellMean (L^k) a none (fun x =>
      T.amplitude r x • T.test r x (fun y => q y.1)) =
      v • spinCellMean (L^(k-r)) a none (fun z => V.val (fun y => q (y.1+z))) := by
  have hpow : L^r * L^(k-r) = L^k := by rw [← pow_add, Nat.add_sub_of_le hr]
  have hsmul (c : ℝ) (d : ℕ) (f : Lattice → Tensor n 1) :
      c • spinCellMean d a none f = spinCellMean d a none (fun x => c • f x) := by
    unfold spinCellMean
    dsimp only
    rw [smul_comm c, Finset.smul_sum]
  rw [← hpow, ← cellMean_nested, hsmul]
  simp_rw [hV]
  rw [← hsmul]

end SigmaModel.MobRadialBounds
