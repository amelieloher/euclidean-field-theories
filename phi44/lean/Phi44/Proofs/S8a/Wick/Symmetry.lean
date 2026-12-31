module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.S8b.Exports.ReferenceTranslation

/-! Simultaneous fine and coarse translations for the totals of line 1929. -/

open Finset Matrix

namespace Phi44.Proofs.StepWick

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ} {ν t : ℝ}

public theorem levelZeroCov_symm (hC : (refCov b m N ν t).PosDef) :
    (levelZeroCov b m N ν t).IsSymm := by
  unfold Matrix.IsSymm levelZeroCov
  rw [transpose_mul, transpose_mul, transpose_transpose, hC.isHermitian.isSymm.eq, Matrix.mul_assoc]

public theorem stepDecrease_symm (hC : (refCov b m (b * N) ν t).PosDef)
    (hC' : (refCov b (m + 1) N ν ((b : ℝ) ^ 2 * t)).PosDef) (j : ℕ) :
    (stepDecrease b m N ν t j).IsSymm := by
  ext x y
  simp only [transpose_apply, stepDecrease, of_apply, (levelZeroCov_symm hC).apply,
    (levelZeroCov_symm hC').apply]

private theorem cast_add {D E : ℕ} (h : D = E) (x y : TorusSite D) :
    siteCast h (x + y) = siteCast h x + siteCast h y := by
  subst E
  rfl

private theorem cast_nat {D E : ℕ} (h : D = E) (x : Fin 4 → ℕ) :
    siteCast h (fun i => (x i : ZMod D)) = fun i => (x i : ZMod E) := by
  subst E
  rfl

private theorem scale_val {s L : ℕ} [NeZero s] [NeZero L] (v : TorusSite L) (i : Fin 4) :
    (scaleSite s v i).val = (v i).val * s := by
  rw [scaleSite, ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [Nat.mul_comm s L]
  exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (v i)) (NeZero.pos s)

private theorem cast_scale_step (a : TorusSite N) :
    (siteCast (levelZero_side_eq b m N)).symm (scaleSite (b ^ (m + 1)) a) =
      scaleSite (b ^ m) (scaleSite b a) := by
  change siteCast (levelZero_side_eq b m N).symm (fun i => ↑((a i).val * b ^ (m + 1))) = _
  rw [cast_nat]
  funext i
  simp only [scaleSite] at ⊢
  change (↑((a i).val * b ^ (m + 1)) : ZMod (b ^ m * (b * N))) =
    ↑((scaleSite b a i).val * b ^ m)
  rw [scale_val, pow_succ]
  congr 1
  ac_rfl

private theorem levelZeroCov_translate (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (a : TorusSite N)
    (x y : TorusSite (b ^ (m - 0) * N)) :
    levelZeroCov b m N ν t (x + scaleSite (b ^ m) a) (y + scaleSite (b ^ m) a) =
      levelZeroCov b m N ν t x y := by
  let e := Equiv.addRight a
  simp only [levelZeroCov, Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  symm
  refine Fintype.sum_equiv e _ _ fun q => Fintype.sum_equiv e _ _ fun p => ?_
  change _ = condMean b 0 m N ν t (x + scaleSite (b ^ m) a) (p + a) *
    refCov b m N ν t (p + a) (q + a) * condMean b 0 m N ν t (y + scaleSite (b ^ m) a) (q + a)
  rw [exports_condMean_translate gaussianReferenceAlias hb ho hN m hν ht a p x,
    exports_condMean_translate gaussianReferenceAlias hb ho hN m hν ht a q y,
    (exports_refCov_translate gaussianReferenceAlias hb ho hN m hν ht a p q).1]

public theorem step_translation (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (ht' : (b : ℝ) ^ 2 * t ∈ Set.Ioc (0 : ℝ) 1)
    (j : ℕ) (a : TorusSite N) :
    let J := condMean b 0 (m + 1) N ν ((b : ℝ) ^ 2 * t)
    let e := Equiv.addRight (scaleSite (b ^ (m + 1)) a)
    (∀ x y, J (e x) (y + a) = J x y) ∧
      ∀ x y, stepDecrease b m N ν t j (e x) (e y) = stepDecrease b m N ν t j x y := by
  intro J e
  refine ⟨fun x y => exports_condMean_translate gaussianReferenceAlias hb ho hN (m + 1) hν ht' a y x, ?_⟩
  intro x y
  let a' := scaleSite (b ^ (m + 1)) a
  let u := (siteCast (levelZero_side_eq b m N)).symm
  change levelZeroCov b m (b * N) ν t (u (x + a')) (u (y + a')) ^ j -
      levelZeroCov b (m + 1) N ν ((b : ℝ) ^ 2 * t) (x + a') (y + a') ^ j =
    levelZeroCov b m (b * N) ν t (u x) (u y) ^ j -
      levelZeroCov b (m + 1) N ν ((b : ℝ) ^ 2 * t) x y ^ j
  have he (z : TorusSite (b ^ (m + 1 - 0) * N)) :
      u (z + a') = u z + scaleSite (b ^ m) (scaleSite b a) := by
    change siteCast (levelZero_side_eq b m N).symm (z + a') = _
    rw [cast_add]
    exact congrArg (fun w => u z + w) (cast_scale_step (m := m) a)
  rw [he, he, levelZeroCov_translate hb ho (hN.mul_left _) hν ht,
    levelZeroCov_translate hb ho hN hν ht' a]

end Phi44.Proofs.StepWick
