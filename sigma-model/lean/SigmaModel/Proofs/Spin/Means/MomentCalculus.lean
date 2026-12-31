module

public import SigmaModel.Proofs.Cost.AngleTensor.Lp
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Summation of full and projected moments
L3624–L3629. The terminal error estimate is valid for arbitrary unit-vector
valued axes, and is stable under averaging.
-/

public section

namespace SigmaModel.SpinMeanProof

open MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace

/-- Moment bounds on a vector and its projection onto a common axis. -/
structure AxisBound {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure Ω) (p : ℝ≥0) (U f : Ω → E) (A B : ℝ) : Prop where
  full : SpinLpLe μ p f A
  parallel : SpinLpLe μ p (fun q => inner ℝ (f q) (U q)) B

section Calculus

variable {Ω E ι : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0} {U f g : Ω → E} {A B C D : ℝ}

theorem AxisBound.mono (h : AxisBound μ p U f A B) (hA : A ≤ C) (hB : B ≤ D) :
    AxisBound μ p U f C D :=
  ⟨h.full.mono hA, h.parallel.mono hB⟩

theorem AxisBound.add (hp : 1 ≤ p) (h : AxisBound μ p U f A B)
    (hg : AxisBound μ p U g C D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) :
    AxisBound μ p U (f+g) (A+C) (B+D) := by
  refine ⟨h.full.add hp hg.full hA hC, ?_⟩
  simpa only [Pi.add_apply, Pi.add_def, inner_add_left] using h.parallel.add hp hg.parallel hB hD

theorem AxisBound.smul (a : ℝ) (h : AxisBound μ p U f A B) :
    AxisBound μ p U (a • f) (|a| * A) (|a| * B) := by
  refine ⟨h.full.smul a, ?_⟩
  convert h.parallel.smul a using 1
  funext q
  simp only [Pi.smul_apply, real_inner_smul_left, smul_eq_mul]

theorem AxisBound.sum (hp : 1 ≤ p) (S : Finset ι) (f : ι → Ω → E) (a b : ι → ℝ)
    (hf : ∀ i ∈ S, AxisBound μ p U (f i) (a i) (b i))
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) :
    AxisBound μ p U (∑ i ∈ S, f i) (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  refine ⟨SpinLpLe.sum hp S f a (fun i hi => (hf i hi).full) ha, ?_⟩
  convert SpinLpLe.sum hp S (fun i q => inner ℝ (f i q) (U q)) b
    (fun i hi => (hf i hi).parallel) hb using 1
  funext q
  simp only [Finset.sum_apply, sum_inner]

theorem AxisBound.average (hp : 1 ≤ p) (S : Finset ι) (hS : S.Nonempty)
    (f : ι → Ω → E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i ∈ S, AxisBound μ p U (f i) A B) :
    AxisBound μ p U ((S.card : ℝ)⁻¹ • ∑ i ∈ S, f i) A B := by
  have h := (AxisBound.sum hp S f (fun _ => A) (fun _ => B) hf
    (fun _ _ => hA) (fun _ _ => hB)).smul (S.card : ℝ)⁻¹
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  simpa only [abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ)⁻¹), Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h

/-- Multiplication of a terminal test by its normalized amplitude. -/
theorem terminal_axis [IsProbabilityMeasure μ] (hp : 1 ≤ p)
    {F : Ω → E} (hU : StronglyMeasurable U) (hu : ∀ q, ‖U q‖ = 1)
    {w a C : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hC : 0 ≤ C)
    (hw : |w| ≤ 3) (hw' : |w-1| ≤ 2*C*a^2)
    (hf : SpinLpLe μ p (F-U) (C*a))
    (hpar : SpinLpLe μ p (fun q => inner ℝ (F q) (U q)-1) (C*a^2)) :
    AxisBound μ p U (w • F - U) (5*C*a) (5*C*a^2) := by
  have hself q : inner ℝ (U q) (U q) = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h₁ : AxisBound μ p U (F-U) (C*a) (C*a^2) := by
    refine ⟨hf, ?_⟩
    simpa only [Pi.sub_apply, inner_sub_left, hself] using hpar
  have h₂ : AxisBound μ p U U 1 1 := by
    refine ⟨SpinLpLe.uniform hU (fun q => (hu q).le), ?_⟩
    simp only [hself]
    exact SpinLpLe.uniform stronglyMeasurable_const (by simp)
  have hs := (h₁.smul w).add hp (h₂.smul (w-1)) (by positivity) (by positivity)
    (by positivity) (by positivity)
  have he : w • (F-U) + (w-1) • U = w • F - U := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [he] at hs
  apply hs.mono
  · simp only [mul_one]
    have hca := mul_le_mul_of_nonneg_right hw (mul_nonneg hC ha)
    have hsq : a^2 ≤ a := by nlinarith
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2*C)
    nlinarith
  · simp only [mul_one]
    have hca := mul_le_mul_of_nonneg_right hw (mul_nonneg hC (sq_nonneg a))
    nlinarith

end Calculus

end SigmaModel.SpinMeanProof
