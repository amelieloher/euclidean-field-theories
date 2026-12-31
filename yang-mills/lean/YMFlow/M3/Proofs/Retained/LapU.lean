module

public import YMFlow.M3.Proofs.Retained.LapZ
public import YMFlow.Lib.Laplace.RQ15
public import YMFlow.Lib.Misc.RU1

/-!
# x.retained, stage D2: the coefficients of an expansion of `-log` of a Laplace integral

`coeffs_id`: if `-log I(B,s) = κ(s) + s⁻²F₀(B) + F₁(B) + O(s²)` at `B` and at `0`, then `F₀(B) - F₀(0)` and `F₁(B) - F₁(0)` are the
differences of `φ(c(B),B)` and of `-log M(B,0)`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology MeasureTheory Matrix
open YMFlow.Lib.Laplace YMFlow.Lib.Gaussian

namespace YMFlow.M3.Proofs.Retained

/-- An even smooth function is `g(0) + O(s²)`. -/
theorem even_sq {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (he : ∀ s, g (-s) = g s) : ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |g s - g 0| ≤ C * s ^ 2 := by
  have hd : deriv g 0 = 0 := by
    have h1 : deriv (fun s => g (-s)) 0 = -deriv g 0 := by rw [deriv_comp_neg]; simp
    rw [show (fun s => g (-s)) = g from funext he] at h1
    linarith
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 1) zero_le_one (hg.contDiffOn (s := Icc (0 : ℝ) 1))
  refine ⟨C, fun s hs => ?_⟩
  have h := hC s hs
  have hw : derivWithin g (Icc (0 : ℝ) 1) 0 = 0 := by
    rw [((hg.differentiable (by norm_num)) 0).derivWithin (uniqueDiffOn_Icc one_pos 0 (by norm_num)), hd]
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hw, smul_zero, add_zero, sub_zero, Real.norm_eq_abs] at h
  exact h

section Main

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {φ : EuclideanSpace ℝ ι × P → ℝ} {c : P → EuclideanSpace ℝ ι} {A : EuclideanSpace ℝ ι × P × ℝ → ℝ} {R Kc : Set (EuclideanSpace ℝ ι)}
  {r₀ r₁ ρ lam : ℝ}

/-- The expansion at one point with the error `O(s²)`. -/
theorem exp_pt (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B : P} (hB : B ∈ closedBall (0 : P) r₀) :
    ∃ s₀ C : ℝ, 0 < s₀ ∧ ∀ s ∈ Ioc 0 s₀, |-Real.log (lapI φ A R B s) - (-(Fintype.card ι * Real.log s) + φ (c B, B) / s ^ 2 +
      -Real.log (h.M (B, 0)))| ≤ C * s ^ 2 := by
  obtain ⟨G, hG, hGe, hG0, s₀, C, hs₀, hb⟩ := exp2 h
  obtain ⟨C', hC'⟩ := even_sq (g := fun s => G (B, s)) (by exact_mod_cast contDiff_infty.1 (hG.comp (contDiff_const.prodMk contDiff_id)) 2) (hGe B)
  refine ⟨min s₀ 1, |C| + C', lt_min hs₀ one_pos, fun s hs => ?_⟩
  have hs1 : s ≤ 1 := hs.2.trans (min_le_right _ _)
  have h1 := (hb B hB s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).2
  have h2 := hC' s ⟨hs.1.le, hs1⟩
  rw [← hG0 B hB]
  have h3 : C * s ^ 6 ≤ |C| * s ^ 2 := mul_le_mul (le_abs_self C) (pow_le_pow_of_le_one hs.1.le hs1 (by norm_num)) (by have := hs.1; positivity) (abs_nonneg C)
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  rw [abs_le]
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]

/-- **The first two coefficients.** -/
theorem coeffs_id (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B : P} (hB : B ∈ closedBall (0 : P) r₀) {F0 F1 : P → ℝ} {κ : ℝ → ℝ} {s₁ C₁ : ℝ}
    (hs₁ : 0 < s₁) (hF : ∀ B', B' = B ∨ B' = 0 → ∀ s ∈ Ioc 0 s₁,
      |-Real.log (lapI φ A R B' s) - κ s - ((s ^ 2)⁻¹ * F0 B' + F1 B')| ≤ C₁ * s ^ 2) :
    F0 B - F0 0 = φ (c B, B) - φ (c 0, 0) ∧ F1 B - F1 0 = -Real.log (h.M (B, 0)) - -Real.log (h.M (0, 0)) := by
  obtain ⟨s₂, C₂, hs₂, e2⟩ := exp_pt h hB
  obtain ⟨s₃, C₃, hs₃, e3⟩ := exp_pt h (B := 0) (mem_closedBall_self h.hr₀.le)
  set a : ℕ → ℝ := fun k => if k = 0 then (F0 B - F0 0) - (φ (c B, B) - φ (c 0, 0)) else
    (F1 B - F1 0) - (-Real.log (h.M (B, 0)) - -Real.log (h.M (0, 0))) with ha
  have hs : 0 < min s₁ (min s₂ s₃) := lt_min hs₁ (lt_min hs₂ hs₃)
  have key := _root_.YMFlow.Lib.Misc.coeffs_zero_of_bound 1 a (2 * C₁ + C₂ + C₃) (min s₁ (min s₂ s₃) ^ 2) (by positivity) fun u hu hu' => ?_
  · have k0 := key 0 (by norm_num)
    have k1 := key 1 le_rfl
    simp only [ha, if_true, one_ne_zero, if_false] at k0 k1
    exact ⟨by linarith, by linarith⟩
  · set s := Real.sqrt u
    have hs0 : 0 < s := Real.sqrt_pos.2 hu
    have hsu : s ^ 2 = u := Real.sq_sqrt hu.le
    have hle : s ≤ min s₁ (min s₂ s₃) := Real.sqrt_le_iff.2 ⟨hs.le, hu'⟩
    have b1 := abs_le.1 (hF B (.inl rfl) s ⟨hs0, hle.trans (min_le_left _ _)⟩)
    have b2 := abs_le.1 (hF 0 (.inr rfl) s ⟨hs0, hle.trans (min_le_left _ _)⟩)
    have b3 := abs_le.1 (e2 s ⟨hs0, hle.trans ((min_le_right _ _).trans (min_le_left _ _))⟩)
    have b4 := abs_le.1 (e3 s ⟨hs0, hle.trans ((min_le_right _ _).trans (min_le_right _ _))⟩)
    rw [hsu] at b1 b2 b3 b4
    have e : |u⁻¹ * (a 0 + a 1 * u)| ≤ (2 * C₁ + C₂ + C₃) * u := by
      have e1 : u⁻¹ * (a 0 + a 1 * u) = u⁻¹ * a 0 + a 1 := by field_simp
      rw [e1]
      simp only [ha, if_true, one_ne_zero, if_false, div_eq_mul_inv] at b3 b4 ⊢
      rw [abs_le]
      constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
    rw [abs_mul, abs_of_pos (inv_pos.2 hu), inv_mul_le_iff₀ hu] at e
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    refine e.trans (le_of_eq ?_)
    ring

end Main

end YMFlow.M3.Proofs.Retained
