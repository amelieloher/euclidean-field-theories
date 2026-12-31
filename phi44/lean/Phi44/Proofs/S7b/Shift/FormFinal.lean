module

public import Phi44.Proofs.S7b.Shift.Form

/-! The final constant in Proposition 7.14, chosen before the torus, fields,
and admissible base error (paper lines 1558 and 1638–1642). -/

public section

open scoped Matrix

namespace Phi44.Proofs

/-- Step 5 with the Hessian shift and the prefactor chosen together. -/
theorem shift_final_form (hdeltaw : BoundsAtEveryField.deltaw.Stmt)
    {r ϱ γ δ Λ c C₀ B : ℝ} (hr : 0 < r) (hϱ : 0 < ϱ)
    (hγ : 0 < γ) (hδ : 0 ≤ δ) (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (w : TorusField N), IsWeight w →
      ∀ (a t : ℝ), 0 ≤ a → 0 ≤ t →
      ∀ A A₀ Q : Matrix (TorusSite N) (TorusSite N) ℝ,
      CurvatureBounds γ δ Λ ϱ (A - A₀) w →
      FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) -
        (C₀ * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) A →
      FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) -
        (C₀ * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) A₀ →
      (∀ x y, |Q x y| ≤ B * envGrowth r (fun u => √(w u)) ![x, y] 0) →
      FormLE 0 (A + (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) ∧
        ∀ f : TorusField N, f ⬝ᵥ (Q *ᵥ f) ≤ C * √(∑ x, f x ^ 2) *
          √(f ⬝ᵥ ((A + (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) *ᵥ f)) := by
  obtain ⟨K, hK, hform⟩ := shift_quadratic_of_envelope hdeltaw hr
  obtain ⟨L, hL, henergy⟩ := shift_energy_le (Λ := Λ) (C := 0) (a := 0) hdeltaw hϱ hγ hδ hc
    (t := 0) le_rfl
  let C := C₀ + K * B * √L + 1
  have hC : 0 < C := by unfold C; positivity
  have hC' : C₀ ≤ C := by unfold C; have := mul_nonneg (mul_nonneg hK.le hB) (Real.sqrt_nonneg L); linarith
  refine ⟨C, hC, ?_⟩
  intro N _ w hw a t ha ht A A₀ Q hcurv hA hA₀ hQ
  let I : Matrix (TorusSite N) (TorusSite N) ℝ := 1
  let Z := (C * a) • I
  have hshift (S : Matrix (TorusSite N) (TorusSite N) ℝ)
      (hS : FormLE (c • (-laplacian N + t • I) - (C₀ * a) • I) S) :
      FormLE (c • (-laplacian N)) (S + Z) := by
    intro f
    have hh := hS f
    have hdot : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun x _ => mul_self_nonneg (f x)
    simp only [Z, I, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hh ⊢
    have herr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' ha) hdot
    linarith only [hh, herr, mul_nonneg hc.le (mul_nonneg ht hdot)]
  have he := henergy N w hw (A + Z) (A₀ + Z)
    (by simpa only [add_sub_add_right_eq_sub] using hcurv)
    (by simpa only [zero_smul, add_zero, zero_mul, sub_zero] using hshift A hA)
    (by simpa only [zero_smul, add_zero, zero_mul, sub_zero] using hshift A₀ hA₀)
  simp only [zero_mul, zero_smul, add_zero] at he
  refine ⟨he.1, fun f => (hform N w hw B hB Q hQ f).trans ?_⟩
  have hcoef : K * B * √L ≤ C := by unfold C; linarith only [hC₀]
  calc
    _ ≤ K * B * √(∑ x, f x ^ 2) * √(L * (f ⬝ᵥ ((A + Z) *ᵥ f))) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (he.2 f)) (by positivity)
    _ = (K * B * √L) * √(∑ x, f x ^ 2) * √(f ⬝ᵥ ((A + Z) *ᵥ f)) := by
      rw [Real.sqrt_mul hL.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end Phi44.Proofs
