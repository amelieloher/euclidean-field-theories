module

public import Phi44.Defs.P1.Continuum
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The finite-test lower bound on transport cost (paper lines 3407–3411). -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.W2

variable {s : ℝ} {Q : Set (Fin 4 → ℝ)}

private theorem eval_sub_sum {ι : Type*} (I : Finset ι) (u : ι → TestFn Q)
    (a : ι → ℝ) (U V : SobolevDual s Q) :
    evalDual U (∑ i ∈ I, a i • u i) - evalDual V (∑ i ∈ I, a i • u i) =
      ∑ i ∈ I, a i * (evalDual U (u i) - evalDual V (u i)) := by
  let L : TestFn Q →ₗ[ℝ] ℝ := U.2.1.mk' U.1
  let M : TestFn Q →ₗ[ℝ] ℝ := V.2.1.mk' V.1
  change (L - M) (∑ i ∈ I, a i • u i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

/-- The dual cost dominates the sum of squared evaluation differences whenever the
primal Sobolev norm on the span obeys the corresponding upper bound. -/
theorem finiteTestDistSq {ι : Type*} (I : Finset ι) (u : ι → TestFn Q)
    {B : ℝ} (hB : 0 < B)
    (hspan : ∀ a : ι → ℝ, sobolevNorm s (⇑(∑ i ∈ I, a i • u i) : _ → ℝ) ^ 2 ≤
      ENNReal.ofReal (B * ∑ i ∈ I, a i ^ 2))
    (U V : SobolevDual s Q) :
    ENNReal.ofReal ((∑ i ∈ I, (evalDual U (u i) - evalDual V (u i)) ^ 2) / B) ≤
      sobolevDualDistSq U V := by
  let a : ι → ℝ := fun i => evalDual U (u i) - evalDual V (u i)
  let A : ℝ := ∑ i ∈ I, a i ^ 2
  let w : TestFn Q := ∑ i ∈ I, a i • u i
  have hw : evalDual U w - evalDual V w = A := by
    rw [eval_sub_sum]
    simp only [A, pow_two]
    rfl
  have hn := hspan a
  change sobolevNorm s w ^ 2 ≤ ENNReal.ofReal (B * A) at hn
  change ENNReal.ofReal (A / B) ≤ _
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hA.eq_or_lt with h | h
  · simp [← h]
  have hc : A ^ 2 / (B * A) = A / B := by
    field_simp [h.ne', hB.ne']
  calc
    ENNReal.ofReal (A / B) = ENNReal.ofReal (A ^ 2) / ENNReal.ofReal (B * A) := by
      rw [← ENNReal.ofReal_div_of_pos (mul_pos hB h), hc]
    _ ≤ ENNReal.ofReal ((U.1 w - V.1 w) ^ 2) / sobolevNorm s w ^ 2 := by
      change _ ≤ ENNReal.ofReal ((evalDual U w - evalDual V w) ^ 2) / _
      rw [hw]
      exact ENNReal.div_le_div le_rfl hn
    _ ≤ sobolevDualDistSq U V := le_iSup (fun v =>
      ENNReal.ofReal ((U.1 v - V.1 v) ^ 2) / sobolevNorm s v ^ 2) w

/-- Evaluation is measurable for the coordinate σ-algebra of the dual. -/
theorem measurable_readout (u : TestFn Q) :
    Measurable (fun U : SobolevDual s Q => evalDual U u) :=
  (measurable_pi_apply u).comp measurable_evalDual

private theorem lintegral_evalDiffSq {π : Measure (SobolevDual s Q × SobolevDual s Q)}
    (u : TestFn Q) :
    (∫⁻ z, ENNReal.ofReal ((evalDual z.1 u - evalDual z.2 u) ^ 2) ∂π) ^ (1 / 2 : ℝ) =
      eLpNorm (fun z => evalDual z.1 u - evalDual z.2 u) 2 π := by
  have hm : Measurable (fun z : SobolevDual s Q × SobolevDual s Q =>
      evalDual z.1 u - evalDual z.2 u) :=
    ((measurable_readout u).comp measurable_fst).sub
    ((measurable_readout u).comp measurable_snd)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  congr 1
  apply lintegral_congr
  intro z
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem evalGap {P₁ P₂ : Measure (SobolevDual s Q)}
    {π : Measure (SobolevDual s Q × SobolevDual s Q)} (hπ : IsCoupling π P₁ P₂)
    (u : TestFn Q) :
    eLpNorm (fun U => evalDual U u) 2 P₁ - eLpNorm (fun U => evalDual U u) 2 P₂ ≤
      eLpNorm (fun z => evalDual z.1 u - evalDual z.2 u) 2 π := by
  let f : SobolevDual s Q × SobolevDual s Q → ℝ := fun z => evalDual z.1 u
  let g : SobolevDual s Q × SobolevDual s Q → ℝ := fun z => evalDual z.2 u
  have h₁ : eLpNorm (fun U => evalDual U u) 2 P₁ = eLpNorm f 2 π := by
    rw [← hπ.2.1, eLpNorm_map_measure (measurable_readout u).aestronglyMeasurable
      measurable_fst.aemeasurable]
    rfl
  have h₂ : eLpNorm (fun U => evalDual U u) 2 P₂ = eLpNorm g 2 π := by
    rw [← hπ.2.2, eLpNorm_map_measure (measurable_readout u).aestronglyMeasurable
      measurable_snd.aemeasurable]
    rfl
  rw [h₁, h₂, tsub_le_iff_right]
  have hadd := eLpNorm_add_le (μ := π) (f := f - g) (g := g)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rwa [sub_add_cancel] at hadd

/-- Lower bound by the sum of squared, one-sided gaps of the marginal evaluation
`L²` norms. For centred fields these norms are standard deviations. -/
theorem wassersteinLowerFromTests {ι : Type*} (I : Finset ι) (u : ι → TestFn Q)
    {B : ℝ} (hB : 0 < B)
    (hspan : ∀ a : ι → ℝ, sobolevNorm s (⇑(∑ i ∈ I, a i • u i) : _ → ℝ) ^ 2 ≤
      ENNReal.ofReal (B * ∑ i ∈ I, a i ^ 2))
    (P₁ P₂ : Measure (SobolevDual s Q)) :
    ((∑ i ∈ I, (eLpNorm (fun U => evalDual U (u i)) 2 P₁ -
      eLpNorm (fun U => evalDual U (u i)) 2 P₂) ^ 2) / ENNReal.ofReal B) ^ (1 / 2 : ℝ) ≤
      dualWasserstein2 P₁ P₂ := by
  unfold dualWasserstein2
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine le_iInf fun π => le_iInf fun hπ => ?_
  let D (i : ι) (z : SobolevDual s Q × SobolevDual s Q) :=
    ENNReal.ofReal ((evalDual z.1 (u i) - evalDual z.2 (u i)) ^ 2)
  have hm (i : ι) : Measurable (D i) :=
    (((measurable_readout (u i)).comp measurable_fst).sub
      ((measurable_readout (u i)).comp measurable_snd) |>.pow_const 2).ennreal_ofReal
  have h₁ (i : ι) : (eLpNorm (fun U => evalDual U (u i)) 2 P₁ -
      eLpNorm (fun U => evalDual U (u i)) 2 P₂) ^ 2 ≤ ∫⁻ z, D i z ∂π := by
    have h := evalGap hπ (u i)
    rw [← lintegral_evalDiffSq (π := π) (u i)] at h
    have hp := pow_le_pow_left' h 2
    have he (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rwa [he] at hp
  calc
    _ ≤ (∑ i ∈ I, ∫⁻ z, D i z ∂π) / ENNReal.ofReal B :=
      ENNReal.div_le_div (Finset.sum_le_sum fun i _ => h₁ i) le_rfl
    _ = ∫⁻ z, (∑ i ∈ I, D i z) / ENNReal.ofReal B ∂π := by
      simp only [div_eq_mul_inv]
      rw [mul_comm, ← lintegral_finsetSum I (fun i _ => hm i), ← lintegral_const_mul _
        (Finset.measurable_sum _ fun i _ => hm i)]
      exact lintegral_congr fun z => mul_comm _ _
    _ ≤ _ := by
      apply lintegral_mono
      intro z
      have h := finiteTestDistSq I u hB hspan z.1 z.2
      rwa [ENNReal.ofReal_div_of_pos hB,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h

end Phi44.Proofs.W2
