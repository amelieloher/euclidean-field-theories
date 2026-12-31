module

public import SigmaModel.Proofs.Spin.Smoothing.ActiveWeight
public import SigmaModel.Proofs.Spin.Smoothing.Patch
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Transfer of score errors for SpinActionSmoothing

Combine the weighted average of the rough score error with the pointwise
Taylor error of the true score (L3282–L3285).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.SpinSmoothing

open Bg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [Fintype ι] in
private theorem fillConfig_continuous (S : Finset ι) (q : Config ι n) :
    Continuous (fillConfig S q) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ S
  · simpa only [fillConfig, dite_eq_left hx] using
      (continuous_apply (⟨x, hx⟩ : S) : Continuous (fun v : Config S n => v ⟨x, hx⟩))
  · simpa only [fillConfig, dite_eq_right hx] using continuous_const (y := q x)

theorem zonal_eq_active_of_local (S : Finset ι) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {f : Config ι n → ℝ} (hf : Continuous f) (hl : DependsOn f (S : Set ι)) (q : Config ι n) :
    zonalAverage ε f q = activeAverage S ε f q := by
  let e : S ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let F (v : Config S n) := f (fillConfig S q v)
  have hc : Continuous F := hf.comp (fillConfig_continuous S q)
  have he (v : Config ι n) : F (fun j => v (e j)) = f v :=
    hl fun x hx => by
      change x ∈ S at hx
      rw [fillConfig, dite_eq_left hx]
      rfl
  have h := zonalAverage_restrict e hε hε' hc.stronglyMeasurable q
  rw [funext he] at h
  exact h

private theorem activeAverage_sub (S : Finset ι) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {f g : Config ι n → ℝ} (hf : Continuous f) (hg : Continuous g) (q : Config ι n) :
    activeAverage S ε (f - g) q = activeAverage S ε f q - activeAverage S ε g q := by
  unfold activeAverage
  simp_rw [ZonalWeighted.zonalAverage_eq_integral _ hε hε']
  have : IsProbabilityMeasure (ZonalWeighted.zonalProductLaw (fun x : S => q x.1) ε) :=
    ZonalWeighted.zonalProductLaw_probability _ hε hε'
  exact integral_sub
    ((hf.comp (fillConfig_continuous S q)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hg.comp (fillConfig_continuous S q)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem signed_score_bound (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] (S : Finset ι)
        (ε c : J → ℝ) (p : ℝ≥0) (d U F : Config ι n → ℝ) (E R : ℝ),
        (∀ j, 0 < ε j ∧ ε j ≤ 1 / 2) → 1 ≤ p → 0 ≤ E → 0 ≤ R →
        Continuous d → Continuous U → Continuous F → (∀ q, 0 ≤ d q) →
        (∀ j q v, (∀ x ∉ S, q x = v x) →
          (∀ x ∈ S, dist (q x) (v x) ≤ 2 * ε j) → d q ≤ 2 * d v) →
        (∀ q, |U q - ∑ j, c j • activeAverage S (ε j) U q| ≤ E) →
        let μ := (productUnif ι n).withDensity (fun q => ENNReal.ofReal (d q))
        IsProbabilityMeasure μ →
        eLpNorm (U - F) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal R →
        eLpNorm (fun q => U q - ∑ j, c j • activeAverage S (ε j) F q) (p : ℝ≥0∞) μ ≤
          ENNReal.ofReal (E + C * (∑ j, |c j|) * R) := by
  obtain ⟨C, hC, hweight⟩ := weighted_activeAverage_norm n hn
  refine ⟨C * 2, by positivity, ?_⟩
  intro ι J _ _ _ S ε c p d U F E R hε hp hE hR hd hU hF hd₀ hratio hTaylor μ hμ hrough
  let a (q : Config ι n) := U q - ∑ j, c j • activeAverage S (ε j) U q
  let b (j : J) : Config ι n → ℝ := c j • activeAverage S (ε j) (U - F)
  have he : (fun q => U q - ∑ j, c j • activeAverage S (ε j) F q) = a + ∑ j, b j := by
    funext q
    simp only [a, b, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      activeAverage_sub S (hε _).1 (hε _).2 hU hF, smul_sub, Finset.sum_sub_distrib]
    ring
  have hpa : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have ha : Continuous a :=
    hU.sub (continuous_finsetSum _ fun j _ => by
      change Continuous (c j • activeAverage S (ε j) U)
      exact (continuous_activeAverage hn S (ε j) hU).const_smul _)
  have hnorm : eLpNorm a (p : ℝ≥0∞) μ ≤ ENNReal.ofReal E := by
    have : IsProbabilityMeasure μ := hμ
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
      (eLpNorm_le_of_ae_bound (p := (p : ℝ≥0∞)) (μ := μ) ha.stronglyMeasurable.aestronglyMeasurable
        (.of_forall fun q => by simpa only [a, Real.norm_eq_abs] using hTaylor q))
  rw [he, ENNReal.ofReal_add hE (by positivity)]
  apply (eLpNorm_add_le hpa).trans
  apply add_le_add hnorm
  refine (eLpNorm_sum_le hpa).trans ?_
  have hj (j : J) : eLpNorm (b j) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (|c j| * (C * 2) * R) := by
    have h := hweight S (ε j) 2 p d (U - F) (hε j).1 (hε j).2 hp (by norm_num)
      hd (hU.sub hF) hd₀ (hratio j)
    change eLpNorm (c j • activeAverage S (ε j) (U - F)) (p : ℝ≥0∞) μ ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
    rw [mul_assoc]
    gcongr
    exact h.trans (by gcongr)
  refine (Finset.sum_le_sum fun j _ => hj j).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
  congr 1
  simp only [← Finset.sum_mul]
  ring

end SigmaModel.SpinSmoothing
