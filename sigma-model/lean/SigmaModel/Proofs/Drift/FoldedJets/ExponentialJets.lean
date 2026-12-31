module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.IntervalCases

/-!
# Scalar exponential jets for the logarithmic cumulants, L2231–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets

open Filter
open scoped Topology

theorem exp_jets (f : ℝ → ℝ) (hf : ContDiffAt ℝ 4 f 0)
    (h0 : f 0 = 0) (h1 : deriv f 0 = 0) :
    ∀ j ≤ 4, iteratedDeriv j (fun t => Real.exp (f t)) 0 =
      if j = 0 then 1 else if j = 4 then iteratedDeriv 4 f 0 + 3*(iteratedDeriv 2 f 0)^2
      else iteratedDeriv j f 0 := by
  let F (t : ℝ) := Real.exp (f t)
  have hF : ContDiffAt ℝ 4 F 0 := hf.exp
  have hd : ContDiffAt ℝ 3 (deriv f) 0 := hf.derivWithin (by norm_num)
  have he : deriv F =ᶠ[𝓝 0] fun t => deriv f t * F t := by
    filter_upwards [hf.eventually (by norm_num)] with t ht
    have hh := (ht.differentiableAt (by norm_num)).hasDerivAt.exp
    simpa only [F, mul_comm] using hh.deriv
  have hF0 : F 0 = 1 := by simp [F,h0]
  have hF1 : deriv F 0 = 0 := by rw [he.eq_of_nhds, h1, zero_mul]
  have hjet (j : ℕ) (hj : j ≤ 3) :
      iteratedDeriv (j+1) F 0 = ∑ i ∈ Finset.range (j+1),
        (j.choose i : ℝ) * iteratedDeriv (i+1) f 0 * iteratedDeriv (j-i) F 0 := by
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq,
      iteratedDeriv_fun_mul (hd.of_le (by exact_mod_cast hj))
        (hF.of_le (by exact_mod_cast (show j ≤ 4 by omega)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [← iteratedDeriv_succ']
  have h2 : iteratedDeriv 2 F 0 = iteratedDeriv 2 f 0 := by
    have hh := hjet 1 (by decide)
    simpa [Finset.sum_range_succ, hF0, hF1, h1] using hh
  have h4 := hjet 3 (by decide)
  norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_zero, iteratedDeriv_one,
    hF0, hF1, h1, h2] at h4
  have h3 : iteratedDeriv 3 F 0 = iteratedDeriv 3 f 0 := by
    have hh := hjet 2 (by decide)
    simpa [Finset.sum_range_succ, Nat.choose, iteratedDeriv_zero, iteratedDeriv_one,
      hF0,hF1,h1,h2] using hh
  intro j hj
  interval_cases j
  · simp [h0]
  · simpa [iteratedDeriv_one,h1] using hF1
  · simpa using h2
  · simpa using h3
  · norm_num
    exact h4.trans (by ring)

theorem exp_jet_two_four (f : ℝ → ℝ) (hf : ContDiffAt ℝ 4 f 0)
    (h0 : f 0 = 0) (h1 : deriv f 0 = 0) :
    iteratedDeriv 2 (fun t => Real.exp (f t)) 0 = iteratedDeriv 2 f 0 ∧
    iteratedDeriv 4 (fun t => Real.exp (f t)) 0 =
      iteratedDeriv 4 f 0 + 3*(iteratedDeriv 2 f 0)^2 := by
  exact ⟨by simpa using exp_jets f hf h0 h1 2 (by decide),
    by simpa using exp_jets f hf h0 h1 4 (by decide)⟩

end SigmaModel.DriftFoldedJets
