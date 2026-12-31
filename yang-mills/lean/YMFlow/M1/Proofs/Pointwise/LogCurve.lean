module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public section

namespace YMFlow.M1.Pointwise

/-- If `G > 0` is `C²` and `G'² - κ G² ≤ G'' G`, then `(log G)'' ≥ -κ`. -/
theorem iteratedDeriv_two_log_ge {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (hpos : ∀ s, 0 < G s) {κ : ℝ}
    (h : ∀ s, (iteratedDeriv 1 G s) ^ 2 - κ * G s ^ 2 ≤ iteratedDeriv 2 G s * G s) (s : ℝ) :
    -κ ≤ iteratedDeriv 2 (fun σ => Real.log (G σ)) s := by
  have hd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv G) := by
    have := hG.differentiable_iteratedDeriv 1 (by norm_cast)
    rwa [iteratedDeriv_one] at this
  have hl : ∀ σ, HasDerivAt (fun σ => Real.log (G σ)) (deriv G σ / G σ) σ := fun σ =>
    (hd σ).hasDerivAt.log (hpos σ).ne'
  have hl1 : deriv (fun σ => Real.log (G σ)) = fun σ => deriv G σ / G σ :=
    funext fun σ => (hl σ).deriv
  have hl2 : HasDerivAt (deriv (fun σ => Real.log (G σ)))
      ((deriv (deriv G) s * G s - deriv G s * deriv G s) / G s ^ 2) s := by
    rw [hl1]
    exact (hd1 s).hasDerivAt.div (hd s).hasDerivAt (hpos s).ne'
  have e2 : iteratedDeriv 2 (fun σ => Real.log (G σ)) s =
      (deriv (deriv G) s * G s - deriv G s * deriv G s) / G s ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hl2.deriv
  have e3 : iteratedDeriv 2 G s = deriv (deriv G) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have e4 : iteratedDeriv 1 G s = deriv G s := by rw [iteratedDeriv_one]
  have hh := h s
  rw [e3, e4] at hh
  rw [e2, le_div_iff₀ (pow_pos (hpos s) 2)]
  nlinarith

/-- `log ∘ G` is `C²` when `G > 0` is. -/
theorem contDiff_log_comp {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (hpos : ∀ s, 0 < G s) :
    ContDiff ℝ 2 (fun σ => Real.log (G σ)) :=
  hG.log fun σ => (hpos σ).ne'

end YMFlow.M1.Pointwise
