module

public import Phi44.Proofs.S12.Bochner.Tests
public import Phi44.Proofs.S12.OneForm.WeightedApproximation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Dilated compact cutoffs and strong convergence of their multiplier operators. -/

public section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology

namespace Phi44.Proofs.Bochner

open OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

private def bump : ContDiffBump (0 : X → ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

private theorem scale_le (n : ℕ) : scale n ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))

private theorem scale_limit : Tendsto scale atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))

noncomputable def fieldCutoff (n : ℕ) (z : X → ℝ) : ℝ :=
  (bump (X := X)) (scale n • z)

omit [DecidableEq X] in
theorem fieldCutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (fieldCutoff (X := X) n) :=
  (bump (X := X)).contDiff.comp (contDiff_id.const_smul _)

omit [DecidableEq X] in
theorem fieldCutoff_support (n : ℕ) : HasCompactSupport (fieldCutoff (X := X) n) :=
  (bump (X := X)).hasCompactSupport.comp_smul (scale_pos n).ne'

private theorem partial_scaled {a : (X → ℝ) → ℝ} (ha : Differentiable ℝ a)
    (r : ℝ) (i : X) (z : X → ℝ) :
    partialAt (fun y => a (r • y)) i z = r * partialAt a i (r • z) := by
  let T : (X → ℝ) →L[ℝ] (X → ℝ) := r • ContinuousLinearMap.id ℝ _
  change fderiv ℝ (a ∘ T) z (Pi.single i 1) = _
  rw [fderiv_comp _ (ha (T z)) T.differentiableAt, ContinuousLinearMap.comp_apply, T.fderiv]
  change fderiv ℝ a (T z) (r • Pi.single i 1) = _
  rw [map_smul]
  rfl

private theorem partial_constant_mul {a : (X → ℝ) → ℝ} (ha : Differentiable ℝ a)
    (r : ℝ) (i : X) (z : X → ℝ) :
    partialAt (fun y => r * a y) i z = r * partialAt a i z := by
  rw [partial_mul (differentiable_const _) ha]
  simp [partialAt]

private theorem cutoff_first (n : ℕ) (i : X) (z : X → ℝ) :
    partialAt (fieldCutoff n) i z = scale n * partialAt (↑(bump (X := X)) : (X → ℝ) → ℝ) i (scale n • z) :=
  partial_scaled ((bump (X := X)).contDiff.differentiable (n := ∞) (by simp)) _ _ _

private theorem cutoff_second (n : ℕ) (i : X) (z : X → ℝ) :
    partialAt (partialAt (fieldCutoff n) i) i z =
      scale n ^ 2 * partialAt (partialAt (↑(bump (X := X)) : (X → ℝ) → ℝ) i) i (scale n • z) := by
  rw [funext (cutoff_first n i)]
  have hs : ContDiff ℝ ∞ (partialAt (↑(bump (X := X)) : (X → ℝ) → ℝ) i) := smoothPartial (bump (X := X)).contDiff i
  have hc : ContDiff ℝ ∞ (fun y : X → ℝ => partialAt (↑(bump (X := X))) i (scale n • y)) :=
    hs.comp (contDiff_id.const_smul (scale n))
  rw [partial_constant_mul (hc.differentiable (by simp)), partial_scaled (hs.differentiable (by simp)),
    pow_two, mul_assoc]

omit [DecidableEq X] in
/-- Strong convergence of multiplication by uniformly bounded scalar functions. -/
private theorem scalarMultiplier_limit {μ : Measure (X → ℝ)} {a : (X → ℝ) → ℂ}
    (ha : MemLp a 2 μ) {p : ℕ → (X → ℝ) → ℝ} {c : ℝ} {M : ℝ}
    (hp : ∀ n, Continuous (p n)) (hc : ∀ n, HasCompactSupport (p n))
    (hM : ∀ n z, |p n z| ≤ M)
    (ht : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 c)) :
    Tendsto (fun n => (compactMultiplierMemLp ha (hp n) (hc n)).toLp (fun z => p n z • a z))
      atTop (𝓝 (c • ha.toLp a)) := by
  rw [← MemLp.toLp_const_smul]
  refine tendstoLpOfDominated _ _ ((integrableNormSq ha).const_mul ((M + |c|) ^ 2))
    (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z =>
      (ht z).smul (tendsto_const_nhds (x := a z)))
  rw [Pi.smul_apply, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left (hM n z) _)) 2)
    (sq_nonneg _)

omit [DecidableEq X] in
theorem fieldCutoff_limit {μ : Measure (X → ℝ)} {a : (X → ℝ) → ℂ} (ha : MemLp a 2 μ) :
    Tendsto (fun n => (compactMultiplierMemLp ha (fieldCutoff_smooth n).continuous
        (fieldCutoff_support n)).toLp (fun z => fieldCutoff n z • a z))
      atTop (𝓝 (ha.toLp a)) := by
  have h (z : X → ℝ) : Tendsto (fun n => fieldCutoff n z) atTop (𝓝 1) := by
    have hz : Tendsto (fun n => scale n • z) atTop (𝓝 (0 : X → ℝ)) := by
      simpa only [zero_smul] using scale_limit.smul (tendsto_const_nhds (x := z))
    have hb0 : (bump (X := X)) 0 = 1 :=
      (bump (X := X)).one_of_mem_closedBall (mem_closedBall_self zero_le_one)
    rw [← hb0]
    exact (bump (X := X)).continuous.continuousAt.tendsto.comp hz
  simpa only [one_smul] using scalarMultiplier_limit ha (c := 1) (M := 1)
    (fun n => (fieldCutoff_smooth n).continuous) fieldCutoff_support
    (fun n z => (abs_of_nonneg ((bump (X := X)).nonneg (x := scale n • z))).trans_le (bump (X := X)).le_one) h

theorem fieldCutoff_first_limit {μ : Measure (X → ℝ)} {a : (X → ℝ) → ℂ}
    (ha : MemLp a 2 μ) (i : X) :
    Tendsto (fun n => (compactMultiplierMemLp ha (smoothPartial (fieldCutoff_smooth n) i).continuous
        (compactPartial (fieldCutoff_support n) i)).toLp (fun z => partialAt (fieldCutoff n) i z • a z))
      atTop (𝓝 0) := by
  let A := partialAt (↑(bump (X := X)) : (X → ℝ) → ℝ) i
  have haS : ContDiff ℝ ∞ A := smoothPartial (bump (X := X)).contDiff i
  obtain ⟨M, hM⟩ := haS.continuous.bounded_above_of_compact_support (compactPartial (bump (X := X)).hasCompactSupport i)
  have lim (z : X → ℝ) : Tendsto (fun n => partialAt (fieldCutoff n) i z) atTop (𝓝 0) := by
    have hz : Tendsto (fun n => scale n • z) atTop (𝓝 (0 : X → ℝ)) := by
      simpa only [zero_smul] using scale_limit.smul (tendsto_const_nhds (x := z))
    simp_rw [cutoff_first]
    simpa only [zero_mul, A, Function.comp_apply] using scale_limit.mul (haS.continuous.continuousAt.tendsto.comp hz)
  have h (n : ℕ) (z : X → ℝ) : |partialAt (fieldCutoff n) i z| ≤ M := by
    rw [cutoff_first, abs_mul, abs_of_pos (scale_pos n)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (scale_le n)).trans (hM _)
  simpa only [zero_smul] using scalarMultiplier_limit ha
    (fun n => (smoothPartial (fieldCutoff_smooth n) i).continuous)
    (fun n => compactPartial (fieldCutoff_support n) i) h lim

theorem fieldCutoff_second_limit {μ : Measure (X → ℝ)} {a : (X → ℝ) → ℂ}
    (ha : MemLp a 2 μ) (i : X) :
    Tendsto (fun n => (compactMultiplierMemLp ha
        (smoothPartial (smoothPartial (fieldCutoff_smooth n) i) i).continuous
        (compactPartial (compactPartial (fieldCutoff_support n) i) i)).toLp
          (fun z => partialAt (partialAt (fieldCutoff n) i) i z • a z)) atTop (𝓝 0) := by
  let A := partialAt (partialAt (↑(bump (X := X)) : (X → ℝ) → ℝ) i) i
  have haS : ContDiff ℝ ∞ A := smoothPartial (smoothPartial (bump (X := X)).contDiff i) i
  obtain ⟨M, hM⟩ := haS.continuous.bounded_above_of_compact_support
    (compactPartial (compactPartial (bump (X := X)).hasCompactSupport i) i)
  have lim (z : X → ℝ) : Tendsto (fun n => partialAt (partialAt (fieldCutoff n) i) i z) atTop (𝓝 0) := by
    have hz : Tendsto (fun n => scale n • z) atTop (𝓝 (0 : X → ℝ)) := by
      simpa only [zero_smul] using scale_limit.smul (tendsto_const_nhds (x := z))
    simp_rw [cutoff_second]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, A, Function.comp_apply] using
      (scale_limit.pow 2).mul (haS.continuous.continuousAt.tendsto.comp hz)
  have h (n : ℕ) (z : X → ℝ) : |partialAt (partialAt (fieldCutoff n) i) i z| ≤ M := by
    rw [cutoff_second, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (scale_pos n).le (scale_le n))).trans (hM _)
  simpa only [zero_smul] using scalarMultiplier_limit ha
    (fun n => (smoothPartial (smoothPartial (fieldCutoff_smooth n) i) i).continuous)
    (fun n => compactPartial (compactPartial (fieldCutoff_support n) i) i) h lim

end Phi44.Proofs.Bochner
