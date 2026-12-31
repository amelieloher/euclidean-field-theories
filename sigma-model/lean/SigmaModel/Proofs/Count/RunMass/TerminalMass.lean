module

public import SigmaModel.Defs.Step.Prefix

/-! Product measure transport and volume subtraction for CountRunMassIdentity (L7108). -/

public section

open MeasureTheory

namespace SigmaModel.CountRunMass

universe u

/-- Transport a product-uniform integral and its integrability along equality of carriers. -/
theorem reindex_mass {G G' : Type u} [Fintype G] [Fintype G'] (h : G = G') (n : ℕ)
    (f : Config G n → ℝ) :
    (Integrable (fun q : Config G' n => f (q ∘ cast h)) (productUnif G' n) ↔
      Integrable f (productUnif G n)) ∧
    (∫ q : Config G' n, f (q ∘ cast h) ∂productUnif G' n) =
      ∫ q, f q ∂productUnif G n := by
  subst G'
  rename_i inst inst'
  have he : inst' = inst := Subsingleton.elim _ _
  subst inst'
  exact ⟨Iff.rfl, rfl⟩

/-- Removing a positive exponential scalar preserves reality, positivity and integrability,
and subtracts its exponent from the logarithm of the mass. -/
theorem remove_volume {G : Type*} [Fintype G] {n : ℕ}
    (r : Config G n → ℝ) (f : Config G n → ℂ) (c Z : ℝ)
    (h : ∀ x, (r x : ℂ) = (Real.exp c : ℂ) * f x)
    (hi : Integrable r (productUnif G n)) (hp : ∀ x, 0 ≤ r x)
    (hm : (∫ x, r x ∂productUnif G n) = Z) (hZ : 0 < Z) :
    (∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧
      Integrable (fun x => (f x).re) (productUnif G n) ∧
      0 < (∫ x, (f x).re ∂productUnif G n) ∧
      Real.log Z = c + Real.log (∫ x, (f x).re ∂productUnif G n) := by
  have hc := Real.exp_pos c
  have hre (x : Config G n) : r x = Real.exp c * (f x).re := by
    simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re (h x)
  have him (x : Config G n) : (f x).im = 0 := by
    have hh : 0 = Real.exp c * (f x).im := by
      simpa only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero]
        using congrArg Complex.im (h x)
    exact (mul_eq_zero.mp hh.symm).resolve_left hc.ne'
  have hfun : (fun x => (f x).re) = fun x => r x / Real.exp c := by
    funext x
    rw [hre, mul_comm]
    exact (mul_div_cancel_right₀ _ hc.ne').symm
  have hf : Integrable (fun x => (f x).re) (productUnif G n) := by
    rw [hfun]
    exact hi.div_const _
  have hmass : Z = Real.exp c * (∫ x, (f x).re ∂productUnif G n) := by
    rw [← integral_const_mul, ← hm]
    exact integral_congr_ae (ae_of_all _ hre)
  have hpos : 0 < ∫ x, (f x).re ∂productUnif G n := by
    rw [hfun, integral_div, hm]
    exact div_pos hZ hc
  refine ⟨fun x => ⟨him x, ?_⟩, hf, hpos, ?_⟩
  · rw [congrFun hfun x]
    exact div_nonneg (hp x) hc.le
  · rw [hmass, Real.log_mul hc.ne' hpos.ne', Real.log_exp]

end SigmaModel.CountRunMass
