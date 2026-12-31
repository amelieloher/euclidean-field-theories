module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two comparisons for differential inequalities in the length

Paper `paper/phi44eps.tex`, lines 2694–2712: "We integrate the inequalities one after the other". With `t = r/R`, an inequality `r ∂_r f ≤ a f + s t^q` gives `f ≤ B t^p` if `p ≥ a + 1/4`, `p ≥ q`, `B > 4s` and
`f(R) ≤ B`; and `r ∂_r f ≤ s t^{-1}` gives `f(r') - f(r) ≤ s R/r`.
-/

public section

open Set

namespace Phi44Eps.Proofs.BlockSpin

private theorem hasDerivAt_ratio_rpow {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (p : ℝ) : HasDerivAt (fun t : ℝ => (t / R) ^ p) (r⁻¹ * (p * (r / R) ^ p)) r := by
  have h := ((hasDerivAt_id r).div_const R).rpow_const (p := p) (Or.inl (div_pos hr hR).ne')
  refine h.congr_deriv ?_
  rw [id, Real.rpow_sub_one (div_pos hr hR).ne']
  field_simp

/-- A barrier with a larger exponent. -/
theorem le_barrier {f : ℝ → ℝ} {R a s p q B : ℝ} (hR : 0 < R) (hB : 0 < B) (hs : 4 * s < B) (hs0 : 0 ≤ s) (hap : a + 1 / 4 ≤ p) (hqp : q ≤ p) (h0 : f R ≤ B)
    (h : ∀ r, R ≤ r → ∃ d, HasDerivAt f (r⁻¹ * d) r ∧ d ≤ a * f r + s * (r / R) ^ q) : ∀ r, R ≤ r → f r ≤ B * (r / R) ^ p := by
  intro r₁ hr₁
  choose! d hd hle using h
  have hpos {r : ℝ} (hr : R ≤ r) : 0 < r := hR.trans_le hr
  have hB' {r : ℝ} (hr : R ≤ r) : HasDerivAt (fun r => B * (r / R) ^ p) (B * (r⁻¹ * (p * (r / R) ^ p))) r := (hasDerivAt_ratio_rpow hR (hpos hr) p).const_mul B
  have key := image_le_of_deriv_right_lt_deriv_boundary' (a := R) (b := r₁) (f := f) (f' := fun r => r⁻¹ * d r)
    (fun r hr => (hd r hr.1).continuousAt.continuousWithinAt) (fun r hr => (hd r hr.1).hasDerivWithinAt)
    (B := fun r => B * (r / R) ^ p) (B' := fun r => B * (r⁻¹ * (p * (r / R) ^ p))) (by simpa [div_self hR.ne'] using h0)
    (fun r hr => (hB' hr.1).continuousAt.continuousWithinAt) (fun r hr => (hB' hr.1).hasDerivWithinAt) fun r hr he => ?_
  · exact key ⟨hr₁, le_rfl⟩
  · have hr0 := hpos hr.1
    have h1 : 1 ≤ r / R := (one_le_div hR).2 hr.1
    have h2 : (r / R) ^ q ≤ (r / R) ^ p := Real.rpow_le_rpow_of_exponent_le h1 hqp
    have h3 : 0 < (r / R) ^ p := Real.rpow_pos_of_pos (one_pos.trans_le h1) p
    change r⁻¹ * d r < B * (r⁻¹ * (p * (r / R) ^ p))
    rw [mul_left_comm]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.2 hr0)
    have h4 := hle r hr.1
    rw [he] at h4
    have h5 := mul_le_mul_of_nonneg_left h2 hs0
    have h6 := mul_le_mul_of_nonneg_right hap (mul_pos hB h3).le
    have h7 := mul_lt_mul_of_pos_right hs h3
    linarith

/-- A derivative that decays (line 2712). -/
theorem sub_le_of_decay {f : ℝ → ℝ} {R s : ℝ} (hR : 0 < R) (h : ∀ r, R ≤ r → ∃ d, HasDerivAt f (r⁻¹ * d) r ∧ d ≤ s * (R / r)) {r r' : ℝ} (hr : R ≤ r) (hrr : r ≤ r') (hs : 0 ≤ s) :
    f r' - f r ≤ s * (R / r) := by
  have hanti : AntitoneOn (fun t => f t + s * (R / t)) (Ici R) := by
    have hd (t : ℝ) (ht : R ≤ t) : ∃ e ≤ 0, HasDerivAt (fun t => f t + s * (R / t)) e t := by
      obtain ⟨d, h1, h2⟩ := h t ht
      have ht0 : 0 < t := hR.trans_le ht
      have h3 : HasDerivAt (fun t => s * (R / t)) (t⁻¹ * -(s * (R / t))) t := by
        refine (((hasDerivAt_inv ht0.ne').const_mul R).const_mul s).congr_deriv ?_
        field_simp
      refine ⟨_, ?_, h1.add h3⟩
      rw [← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht0.le) (by linarith)
    refine antitoneOn_of_deriv_nonpos (convex_Ici R) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨e, -, h1⟩ := hd t ht
      exact h1.continuousAt.continuousWithinAt
    · obtain ⟨e, -, h1⟩ := hd t (interior_subset ht)
      exact h1.differentiableAt.differentiableWithinAt
    · obtain ⟨e, h0, h1⟩ := hd t (interior_subset ht)
      rwa [h1.deriv]
  have h1 := hanti hr (hr.trans hrr) hrr
  have h2 : 0 ≤ s * (R / r') := mul_nonneg hs (div_nonneg hR.le (hR.le.trans (hr.trans hrr)))
  change f r' + s * (R / r') ≤ f r + s * (R / r) at h1
  linarith

end Phi44Eps.Proofs.BlockSpin
