module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Laplace.Laplace02
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Torus.Torus10

/-!
# YMFlow.Lib.Laplace.Laplace07

Library subject `Laplace`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.PertStep.Maxwell`
- `YMFlow.M2.Proofs.PertStep.StepF`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Laplace

open YMFlow
variable {N : ℕ}

theorem hasMaxwell_smul (r : ℝ) {X : Kern} {π : ℝ} (hX : X.HasMaxwell π) :
    (r • X).HasMaxwell (r * π) := by
  obtain ⟨hX1, C, hX2⟩ := hX
  refine ⟨fun i i' => ?_, |r| * C, fun k => ?_⟩
  · refine ((hX1 i i').mul_left |r|).congr fun z => ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  · rw [YMFlow.Lib.Torus.symbol_smul]
    have e : (r : ℂ) • X.symbolK k - (((r * π : ℝ)) : ℂ) • symbolK0 k =
        (r : ℂ) • (X.symbolK k - (π : ℂ) • symbolK0 k) := by
      push_cast
      rw [smul_sub, smul_smul]
    rw [e, YMFlow.Lib.Misc.mnorm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hX2 k) (abs_nonneg r)

theorem hasMaxwell_sum {ι : Type} (s : Finset ι) (r : ι → ℝ) (K : ι → Kern) (π : ι → ℝ)
    (h : ∀ i ∈ s, (K i).HasMaxwell (π i)) :
    (∑ i ∈ s, r i • K i).HasMaxwell (∑ i ∈ s, r i * π i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasMaxwell_zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact hasMaxwell_add (hasMaxwell_smul _ (h j (Finset.mem_insert_self j s)))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem hasMaxwell_sub {X Y : Kern} {π₁ π₂ : ℝ} (hX : X.HasMaxwell π₁) (hY : Y.HasMaxwell π₂) :
    (X - Y).HasMaxwell (π₁ - π₂) := by
  have := hasMaxwell_add hX (hasMaxwell_smul (-1) hY)
  rw [neg_one_smul, ← sub_eq_add_neg, neg_one_mul, ← sub_eq_add_neg] at this
  exact this

end YMFlow.Lib.Laplace
