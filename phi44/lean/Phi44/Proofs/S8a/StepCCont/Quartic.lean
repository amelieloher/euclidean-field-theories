module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8a.StepCCont.Symmetry
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-! # The translation symmetry and total of the quartic coordinate remainder -/

open Finset Matrix Real
open scoped ContDiff

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}

private theorem profile_scale_add (s : ℕ) (x y : TorusSite N) :
    scaleSite s (x + y) = scaleSite s x + scaleSite s y := by
  ext i
  change (((x i + y i).val * s : ℕ) : ZMod (s * N)) =
    (((x i).val * s : ℕ) : ZMod (s * N)) + (((y i).val * s : ℕ) : ZMod (s * N))
  rw [← Nat.cast_add, ← Nat.add_mul, ZMod.val_add, ZMod.natCast_eq_natCast_iff]
  change ((x i).val + (y i).val) % N * s % (s * N) =
    ((x i).val + (y i).val) * s % (s * N)
  rw [Nat.mul_comm s N, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]

private theorem mean_translation (hm : 0 < ν) (ht : 0 < t) (a : TorusSite N)
    (x : TorusSite (b ^ m * N)) (y : TorusSite N) :
    condMean b 0 m N ν t (x + scaleSite (b ^ m) a) (y + a) = condMean b 0 m N ν t x y := by
  let s := b ^ m
  let e := Equiv.addRight a
  let f := Equiv.addRight (scaleSite s a)
  let u := t / ((b : ℝ)^m)^2
  let C := refCov b 0 (s * N) ν u
  let A := (refCov b m N ν t)⁻¹
  let T := blockAvg s N
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos ht (pow_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _) _)
  have hCpos : C.PosDef := (referenceMatricesPosDef (s * N)).2 b 0 ν u hm hu |>.2
  have hApos := (referenceMatricesPosDef N).2 b m ν t hm ht |>.2
  have hC : C.submatrix f f = C := by
    ext x y
    exact (stepCCont_translation hCpos (scaleSite s a)).1 x y
  have hA : A.submatrix e e = A := by
    ext x y
    exact (stepCCont_translation hApos a).2.1 x y
  have hT : T.submatrix e f = T := by
    ext y x
    have hd : torusDistInf (x + scaleSite s a) (scaleSite s (y + a)) =
        torusDistInf x (scaleSite s y) := by
      rw [profile_scale_add]
      simp only [torusDistInf, cdist, Pi.add_apply, add_sub_add_right_eq_sub]
    simp only [T, submatrix_apply, Equiv.coe_addRight, blockAvg, of_apply, inBlock, hd, e, f]
  have hTt : Tᵀ.submatrix f e = Tᵀ := congrArg transpose hT
  have hh : (C * Tᵀ * A).submatrix f e = C * Tᵀ * A := by
    rw [← submatrix_mul_equiv _ _ f e e, ← submatrix_mul_equiv _ _ f f e, hC, hTt, hA]
  exact congrArg (fun M : Matrix (TorusSite (s * N)) (TorusSite N) ℝ => M x y) hh

/-- Translating the four arguments of the reference profile translates
the summation site on the fine torus. -/
private theorem stepCCont_quarticProfile_translation (hν : 0 < ν) (ht : 0 < t) :
    TensorTranslationInvariant (quarticProfile b m N ν t) := by
  intro a xs
  change (∑ x : TorusSite (b^m * N), ∏ i : Fin 4, condMean b 0 m N ν t x (xs i + a)) =
    ∑ x : TorusSite (b^m * N), ∏ i : Fin 4, condMean b 0 m N ν t x (xs i)
  rw [← Equiv.sum_comp (Equiv.addRight (scaleSite (b^m) a))
    (fun x => ∏ i, condMean b 0 m N ν t x (xs i + a))]
  exact sum_congr rfl fun x _ => prod_congr rfl fun i _ =>
    mean_translation hν ht a x (xs i)

/-- The normalized quartic remainder has zero total and the translation
invariance used by the order-four improvement in Lemma 8.9 (i). -/
public theorem stepCCont_coordF4_properties {θ r g : ℝ} {H : TorusField N → ℝ}
    (hc : IsCoords b m N θ t H ν r g) (hC : (refCov b m N ν t).PosDef) :
    TensorTranslationInvariant (coordF4 b m N t H ν g) ∧
      tensorTotal (coordF4 b m N t H ν g) = 0 := by
  constructor
  · intro a xs
    have hh : ContDiff ℝ 4 H := hc.1.2.2.1.of_le (by norm_num)
    have h := stepCCont_avg_relabel (Equiv.addRight a) hh (hc.1.2.2.2.2.1.1 a) hC
      (stepCCont_translation hC a).1 xs
    have hp := stepCCont_quarticProfile_translation (b := b) (m := m) (N := N)
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hc.2.1.1) hc.1.1.1 a xs
    simp only [Equiv.coe_addRight] at h
    simp only [coordF4, h, hp]
  · have hg := hc.2.2.2.2.2.2
    simpa only [coordF4, tensorTotal, sum_sub_distrib, ← mul_sum] using sub_eq_zero.mpr hg.symm

/-- Summing the tensor envelope over the free indices costs one exponential
row sum for each index. -/
public theorem stepCCont_tensorTotal_bound {k : ℕ} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (F : (Fin (k + 1) → TorusSite N) → ℝ)
    (hF : ∀ xs, |F xs| ≤ D * env R 1 xs) :
    |tensorTotal F| ≤ D * convexExpMass R ^ (k + 1) := by
  classical
  unfold tensorTotal
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => hF (Fin.cons 0 y)).trans ?_)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hD
  simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_add, exp_add]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hh (x : TorusSite N) :
      ∑ y : Fin k → TorusSite N, exp (-R * ∑ i, torusDist x (y i)) ≤ convexExpMass R ^ k := by
    simp only [mul_sum, exp_sum] 
    rw [← Fintype.prod_sum (f := fun (_ : Fin k) (y : TorusSite N) => exp (-R * torusDist x y)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => exp_nonneg _) (convex_sum_exp R hR x) _
  calc
    _ ≤ ∑ x : TorusSite N, exp (-R * torusDist x 0) * convexExpMass R ^ k :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh x) (exp_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, pow_succ']
      apply mul_le_mul_of_nonneg_right _ ((convexExpMass_pos hR).le |> fun hh => pow_nonneg hh _)
      simpa only [torusDist_comm _ (0 : TorusSite N)] using convex_sum_exp R hR (0 : TorusSite N)

end Phi44.Proofs
