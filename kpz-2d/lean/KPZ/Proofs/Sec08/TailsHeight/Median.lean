module

public import Mathlib.Probability.CDF
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Real

/-!
# Median estimates for the smoothed height

The two tangent inequalities and the uniform density bound in
Step 4 of the proof of Lemma 8.2 follow from concavity of the two log tails.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.TailsHeight

private theorem tangent_upper {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g) {x y k : ℝ}
    (hd : HasDerivAt g k x) : g y ≤ g x + k * (y - x) := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := hg.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field, (div_le_iff₀ (sub_pos.mpr h))] at hs
    linarith only [hs]
  · simp
  · have hs := hg.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field, (le_div_iff₀ (sub_pos.mpr h))] at hs
    linarith only [hs]

private theorem tangent_exp {G : ℝ → ℝ} (hG : ∀ x, 0 < G x)
    (hg : ConcaveOn ℝ univ (Real.log ∘ G)) {m k : ℝ}
    (hd : HasDerivAt (Real.log ∘ G) k m) (x : ℝ) :
    G x ≤ G m * Real.exp (k * (x - m)) := by
  have he := Real.exp_le_exp.mpr (tangent_upper hg hd (y := x))
  rw [Real.exp_add] at he
  simpa only [Function.comp_apply, Real.exp_log (hG x), Real.exp_log (hG m)] using he

/-- Two log-concave tails give exponential tails about a median and a pointwise density bound. -/
public theorem median_estimates (Q : Measure ℝ) [IsProbabilityMeasure Q] [NullSingletonClass Q]
    (f : ℝ → ℝ) (hf : ∀ z, 0 < f z)
    (hG : ∀ z, 0 < cdf Q z) (hS : ∀ z, 0 < Q.real (Ici z))
    (hGd : ∀ z, HasDerivAt (cdf Q : ℝ → ℝ) (f z) z)
    (hGc : ConcaveOn ℝ univ fun z => Real.log (cdf Q z))
    (hSc : ConcaveOn ℝ univ fun z => Real.log (Q.real (Ici z))) :
    ∃ m : ℝ, cdf Q m = 1 / 2 ∧
      (∀ u : ℝ, 0 ≤ u → Q.real {x | u < |x - m|} ≤ Real.exp (-(2 * f m) * u)) ∧
      ∀ z : ℝ, f z ≤ 2 * f m := by
  let G : ℝ → ℝ := cdf Q
  let S : ℝ → ℝ := fun z => Q.real (Ici z)
  have he (z : ℝ) : S z = 1 - G z := by
    change Q.real (Ici z) = 1 - cdf Q z
    rw [measureReal_congr Ioi_ae_eq_Ici.symm, ← compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  have hSd (z : ℝ) : HasDerivAt S (-f z) z := by
    simp_rw [show S = (fun z => 1 - G z) from funext he]
    exact (hGd z).const_sub 1
  have hGlog (z : ℝ) : HasDerivAt (Real.log ∘ G) (f z / G z) z :=
    (hGd z).log (hG z).ne'
  have hSlog (z : ℝ) : HasDerivAt (Real.log ∘ S) (-f z / S z) z :=
    (hSd z).log (hS z).ne'
  have hcont : Continuous G := continuous_iff_continuousAt.mpr fun t => (hGd t).continuousAt
  obtain ⟨m, _, hm⟩ := isPreconnected_univ.intermediate_value_Ioo
    (l₁ := atBot) (l₂ := atTop) (by simp only [principal_univ, le_top])
    (by simp only [principal_univ, le_top]) hcont.continuousOn
    (tendsto_cdf_atBot Q) (tendsto_cdf_atTop Q) (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
  have hSm : S m = 1 / 2 := by rw [he, hm]; norm_num
  have huG (u : ℝ) : G (m - u) ≤ 1 / 2 * Real.exp (-(2 * f m) * u) := by
    have hh := tangent_exp hG hGc (hGlog m) (m - u)
    change G (m - u) ≤ G m * Real.exp (f m / G m * (m - u - m)) at hh
    rw [hm, show f m / (1 / 2) * (m - u - m) = -(2 * f m) * u by ring] at hh
    exact hh
  have huS (u : ℝ) : S (m + u) ≤ 1 / 2 * Real.exp (-(2 * f m) * u) := by
    have hh := tangent_exp hS hSc (hSlog m) (m + u)
    change S (m + u) ≤ S m * Real.exp (-f m / S m * (m + u - m)) at hh
    rw [hSm, show -f m / (1 / 2) * (m + u - m) = -(2 * f m) * u by ring] at hh
    exact hh
  refine ⟨m, hm, fun u hu => ?_, fun z => ?_⟩
  · have hh : {x : ℝ | u < |x - m|} ⊆ Iic (m - u) ∪ Ici (m + u) := by
      intro x hx
      change u < |x - m| at hx
      rcases lt_abs.mp hx with hx | hx
      · exact Or.inr (show m + u ≤ x by linarith only [hx])
      · exact Or.inl (show x ≤ m - u by linarith only [hx])
    calc
      _ ≤ Q.real (Iic (m - u) ∪ Ici (m + u)) := measureReal_mono hh
      _ ≤ G (m - u) + S (m + u) := by
        rw [show G (m - u) = Q.real (Iic (m - u)) from cdf_eq_real Q _]
        exact measureReal_union_le _ _
      _ ≤ _ := by linarith only [huG u, huS u]
  · have hGanti := hGc.antitoneOn_deriv (fun z _ => (hGlog z).differentiableAt)
    have hSanti := hSc.antitoneOn_deriv (fun z _ => (hSlog z).differentiableAt)
    rcases le_total m z with hz | hz
    · have h := hGanti (mem_univ m) (mem_univ z) hz
      change deriv (Real.log ∘ G) z ≤ deriv (Real.log ∘ G) m at h
      rw [(hGlog z).deriv, (hGlog m).deriv, hm] at h
      have hh := (div_le_iff₀ (hG z)).mp h
      have hg1 : G z ≤ 1 := cdf_le_one Q z
      nlinarith only [hh, mul_nonneg (hf m).le (sub_nonneg.mpr hg1)]
    · have h := hSanti (mem_univ z) (mem_univ m) hz
      change deriv (Real.log ∘ S) m ≤ deriv (Real.log ∘ S) z at h
      rw [(hSlog z).deriv, (hSlog m).deriv, hSm] at h
      have hh := (le_div_iff₀ (hS z)).mp h
      have hs1 : S z ≤ 1 := by rw [he]; exact sub_le_self _ (hG z).le
      nlinarith only [hh, mul_nonneg (hf m).le (sub_nonneg.mpr hs1)]

end KPZ.TailsHeight
