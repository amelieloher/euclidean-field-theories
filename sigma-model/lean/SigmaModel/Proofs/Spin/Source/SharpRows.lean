module

public import SigmaModel.Proofs.Spin.Linear.Row
public import SigmaModel.Proofs.Tools.Kernels.Folding
public import SigmaModel.Proofs.Exp.BondTerms.Fold

/-!
# Weighted mass of the restored harmonic rows
L3479 and L3491–L3494. Truncating a row and restoring the mass at its
centre preserves an exponential budget; pushing the row to the
auxiliary torus does not increase that budget.
-/

public section

namespace SigmaModel.SpinSource

open ObsTorus

/-- The finite restored row has a uniform exponential absolute coefficient sum. -/
theorem sharp_exponential_mass {S : Finset Lattice} (o : S) {c C r : ℝ}
    {p : Lattice → ℝ} (hc : 0 < c) (hp : StarLe c o.1 p C) (hm : HasSum p 1) :
    ∑ y : S, Real.exp (c * euclNorm (y.1 - o.1)) * |spinSharp o r p y| ≤ 1 + 2 * C := by
  classical
  let q := fun y : S => if euclNorm (y.1 - o.1) ≤ r / 10 then p y.1 else 0
  let w := fun y : S => Real.exp (c * euclNorm (y.1 - o.1))
  have hq : (∑ y, w y * |q y|) ≤ C := by
    calc
      _ ≤ ∑ y : S, (1 + euclNorm (y.1 - o.1)) ^ 3 * w y * |p y.1| := by
        apply Finset.sum_le_sum
        intro y _
        have hdist := euclNorm_nonneg (y.1 - o.1)
        have hpow : 1 ≤ (1 + euclNorm (y.1 - o.1)) ^ 3 := one_le_pow₀ (by linarith)
        have hw : 0 ≤ w y := Real.exp_nonneg _
        have hh : |q y| ≤ |p y.1| := by unfold q; split <;> simp
        exact (mul_le_mul_of_nonneg_left hh hw).trans (by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) hpow)
      _ ≤ C := by
        let f := fun y : Lattice =>
          (1 + euclNorm (y - o.1)) ^ 3 * Real.exp (c * euclNorm (y - o.1)) * |p y|
        change (∑ y : S, f y.1) ≤ C
        rw [← Finset.sum_subtype S (fun _ => Iff.rfl) f]
        exact hp S
  have hqa : |∑ y, q y| ≤ C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans hq)
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hc.le (euclNorm_nonneg _)))
  have ho : w o = 1 := by simp [w, euclNorm]
  let M := 1 - ∑ y, q y
  have hM : |M| ≤ 1 + C := (abs_sub _ _).trans (by rw [abs_one]; linarith)
  calc
    _ ≤ ∑ y : S, w y * (|q y| + if y = o then |M| else 0) := by
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      change |q y + if y = o then (∑' z, p z) - ∑ z, q z else 0| ≤ _
      rw [hm.tsum_eq]
      convert abs_add_le (q y) (if y = o then M else 0) using 1
      split <;> simp [M]
    _ = (∑ y, w y * |q y|) + |M| := by
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, ho, one_mul]
    _ ≤ _ := by linarith

/-- Pushing a finite row through any label map preserves mass and its
exponential budget with respect to a smaller distance. -/
theorem finite_row_pushforward {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (ι : I → J) (d : I → ℝ) (d' : J → ℝ) (c C : ℝ)
    (hD : ∀ i, c * d' (ι i) ≤ c * d i)
    (hC : ∑ i, Real.exp (c * d i) * |p i| ≤ C) :
    ∃ q : J → ℝ,
      (∑ j, q j) = ∑ i, p i ∧
      (∑ j, Real.exp (c * d' j) * |q j|) ≤ C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (f : J → E), (∑ j, q j • f j) = ∑ i, p i • f (ι i) := by
  classical
  let K := fun (_ : Unit) i => p i
  let q := foldKernel (fun (_ : Unit) => ()) ι K ()
  have hp : Summable (fun i => ‖p i‖) := (hasSum_fintype _).summable
  have hq := Tools.fold_weighted_row_bound (fun (_ : Unit) => ()) ι K
    (fun _ => d) (fun _ => d') () hD
      ⟨(hasSum_fintype _).summable, by simpa [K, Real.norm_eq_abs, tsum_fintype] using hC⟩
  have hsum := Tools.fold_row_hasSum (fun (_ : Unit) => ()) ι K () hp
  refine ⟨q, ?_, ?_, ?_⟩
  · simpa [q, K, tsum_fintype] using hsum.tsum_eq
  · simpa [q, Real.norm_eq_abs, tsum_fintype] using hq.2
  · intro E _ _ _ f
    have hK : BondTerms.RowLe K (∑ i, ‖p i‖) := fun _ =>
      ⟨hp, by simp [K, tsum_fintype]⟩
    let B := ∑ j, ‖f j‖
    have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => norm_nonneg _
    have hF (j : J) : ‖f j‖ ≤ B :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have H := BondTerms.fold_action (fun (_ : Unit) => ()) ι hK f hB hF ()
    simpa [q, K, BondTerms.action, tsum_fintype] using H

end SigmaModel.SpinSource
