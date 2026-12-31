module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Covariance under bounded approximation

The (L^1) cost of confining the tests to moving tubes controls the difference of
their covariances, as used in Step 4 of the proof of Lemma 9.10.
-/

open Filter MeasureTheory ProbabilityTheory

namespace KPZ.LocalTest

public theorem integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → ℝ} (hF : AEStronglyMeasurable F P)
    {B : ℝ} (hB : ∀ ω, 0 ≤ F ω ∧ F ω ≤ B) : Integrable F P :=
  Integrable.of_bound hF B (Eventually.of_forall fun ω => by
    simpa only [Real.norm_of_nonneg (hB ω).1] using (hB ω).2)

private theorem abs_mean_le_mean_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ} : |∫ ω, F ω ∂P| ≤ ∫ ω, |F ω| ∂P := by
  simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm F)

private theorem abs_mul_sub_mul_le {a b c d B : ℝ}
    (ha : 0 ≤ a ∧ a ≤ B) (hd : 0 ≤ d ∧ d ≤ B) :
    |a * b - c * d| ≤ B * (|a - c| + |b - d|) := by
  calc
    _ = |a * (b - d) + (a - c) * d| := by congr 1; ring
    _ ≤ |a * (b - d)| + |(a - c) * d| := abs_add_le _ _
    _ ≤ B * (|b - d|) + B * (|a - c|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hd.1, mul_comm |a - c| d]
      exact add_le_add (mul_le_mul_of_nonneg_right ha.2 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hd.2 (abs_nonneg _))
    _ = _ := by ring

/-- Bounded tests have covariance stable under (L^1) approximation of both inputs. -/
public theorem covariance_perturbation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g F G : Ω → ℝ} {B : ℝ}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hF : AEStronglyMeasurable F P) (hG : AEStronglyMeasurable G P)
    (hfB : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B) (hgB : ∀ ω, 0 ≤ g ω ∧ g ω ≤ B)
    (hFB : ∀ ω, 0 ≤ F ω ∧ F ω ≤ B) (hGB : ∀ ω, 0 ≤ G ω ∧ G ω ≤ B) :
    |((∫ ω, f ω * g ω ∂P) - (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P)) -
      ((∫ ω, F ω * G ω ∂P) - (∫ ω, F ω ∂P) * (∫ ω, G ω ∂P))| ≤
      2 * B * ((∫ ω, |f ω - F ω| ∂P) + (∫ ω, |g ω - G ω| ∂P)) := by
  have hfI := integrable_of_mem_Icc hf hfB
  have hgI := integrable_of_mem_Icc hg hgB
  have hFI := integrable_of_mem_Icc hF hFB
  have hGI := integrable_of_mem_Icc hG hGB
  have hfg := hgI.bdd_mul hf (Eventually.of_forall fun ω => by
    simpa only [Real.norm_of_nonneg (hfB ω).1] using (hfB ω).2)
  have hFG := hGI.bdd_mul hF (Eventually.of_forall fun ω => by
    simpa only [Real.norm_of_nonneg (hFB ω).1] using (hFB ω).2)
  have ⟨ω⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hB : 0 ≤ B := (hfB ω).1.trans (hfB ω).2
  let L := (∫ ω, |f ω - F ω| ∂P) + (∫ ω, |g ω - G ω| ∂P)
  have hL₁ : |(∫ ω, f ω * g ω ∂P) - (∫ ω, F ω * G ω ∂P)| ≤ B * L := by
    rw [← integral_sub hfg hFG]
    refine abs_mean_le_mean_abs.trans ?_
    have hΔ := (hfg.sub hFG).abs
    have hR := ((hfI.sub hFI).abs.add (hgI.sub hGI).abs).const_mul B
    calc
      _ ≤ ∫ ω, B * (|f ω - F ω| + |g ω - G ω|) ∂P :=
        integral_mono hΔ hR (fun ω => abs_mul_sub_mul_le (hfB ω) (hGB ω))
      _ = _ := by
        have hfFI : Integrable (fun ω => |f ω - F ω|) P := (hfI.sub hFI).abs
        have hgGI : Integrable (fun ω => |g ω - G ω|) P := (hgI.sub hGI).abs
        rw [integral_const_mul, integral_add hfFI hgGI]
  have hmean {j : Ω → ℝ} (hj : Integrable j P) (h : ∀ ω, 0 ≤ j ω ∧ j ω ≤ B) :
      0 ≤ (∫ ω, j ω ∂P) ∧ (∫ ω, j ω ∂P) ≤ B := by
    refine ⟨integral_nonneg (fun ω => (h ω).1), ?_⟩
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using
      integral_mono hj (integrable_const B) (fun ω => (h ω).2)
  have hL₂ : |(∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) - (∫ ω, F ω ∂P) * (∫ ω, G ω ∂P)| ≤ B * L := by
    refine (abs_mul_sub_mul_le (hmean hfI hfB) (hmean hGI hGB)).trans ?_
    rw [← integral_sub hfI hFI, ← integral_sub hgI hGI]
    exact mul_le_mul_of_nonneg_left (add_le_add abs_mean_le_mean_abs abs_mean_le_mean_abs) hB
  calc
    _ ≤ |(∫ ω, f ω * g ω ∂P) - (∫ ω, F ω * G ω ∂P)| +
        |(∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) - (∫ ω, F ω ∂P) * (∫ ω, G ω ∂P)| := by
      have h (a b c d : ℝ) : |(a - b) - (c - d)| ≤ |a - c| + |b - d| := by
        rw [show (a - b) - (c - d) = (a - c) - (b - d) by ring]
        exact abs_sub _ _
      exact h _ _ _ _
    _ ≤ B * L + B * L := add_le_add hL₁ hL₂
    _ = _ := by dsimp [L]; ring

end KPZ.LocalTest
