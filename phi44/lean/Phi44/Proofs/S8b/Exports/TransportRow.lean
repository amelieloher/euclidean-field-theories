module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S7.Ref.ProfileDistance
import Phi44.Proofs.S7.Ref.WeightedForm

/-! Row estimates for the transported covariance and the transported wave,
as used at paper lines 2637 and 2642. -/

namespace Phi44.Proofs

open Matrix Complex
open scoped Matrix

/-- Summing the pointwise reference profile on the coarse grid gives the
reciprocal scale bound, uniformly in the torus size. -/
public theorem exports_condMean_row_bound (hRef : GaussianReference.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N →
      ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∀ x : TorusSite (b ^ (m - 0) * N),
        ∑ y, |condMean b 0 m N ν t x y| ≤ C * ((b : ℝ) ^ m)⁻¹ := by
  obtain ⟨r, hr, K, hK, hrK⟩ := hRef
  obtain ⟨L, hL, hsum⟩ := torusDist1_exp_row_le (half_pos hr)
  refine ⟨K * Real.exp (2 * r) * L, by positivity, ?_⟩
  intro b N _ _ hb ho hN m ν hν t ht x
  let s := b ^ (m - 0)
  obtain ⟨u, _, _, _, hdist⟩ := profileOffset_exists x
  have he (y : TorusSite N) :
      Real.exp (-r * torusDist x (scaleSite s y) / (s : ℝ)) ≤
        Real.exp (2 * r) * Real.exp (-(r / 2) * (torusDist1 u y : ℝ)) := by
    have hh := profileDistance_ge x u y hdist
    rw [← Real.exp_add, mul_div_assoc]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh (half_pos hr).le])
  have hj (y : TorusSite N) :
      |condMean b 0 m N ν t x y| ≤
        K * (s : ℝ)⁻¹ * Real.exp (-r * torusDist x (scaleSite s y) / (s : ℝ)) := by
    have h := ((hrK b hb ho).1 N hN m ν hν t ht).2.2.2.2.2.2.1 0 (Nat.zero_le m) x y
    have h₀ : 0 ≤ (b : ℝ) ^ (m - 0) *
        ∑ k, |condMean b 0 m N ν t (x + unitSite k) y - condMean b 0 m N ν t x y| := by positivity
    have h₁ := le_add_of_nonneg_right (a := |condMean b 0 m N ν t x y|)
      (abs_nonneg (deriv (fun ν' => condMean b 0 m N ν' t x y) ν))
    have hend := h₁.trans ((le_add_of_nonneg_right h₀).trans h)
    simpa only [s, Nat.cast_pow] using hend
  calc
    _ ≤ ∑ y, K * (s : ℝ)⁻¹ *
        (Real.exp (2 * r) * Real.exp (-(r / 2) * (torusDist1 u y : ℝ))) :=
      Finset.sum_le_sum fun y _ => (hj y).trans
        (mul_le_mul_of_nonneg_left (he y) (by positivity))
    _ = K * (s : ℝ)⁻¹ * Real.exp (2 * r) * ∑ y, Real.exp (-(r / 2) * (torusDist1 u y : ℝ)) := by
      simp only [mul_assoc, Finset.mul_sum]
    _ ≤ K * (s : ℝ)⁻¹ * Real.exp (2 * r) * L :=
      mul_le_mul_of_nonneg_left (hsum N u) (by positivity)
    _ = _ := by simp only [s, Nat.cast_pow, Nat.sub_zero]; ring

/-- The order of the transported squared wave norm in line 2637 also
follows directly from the absolute row sums. -/
public theorem exports_transported_wave_coeff_bound {s N : ℕ} [NeZero s] [NeZero N]
    (J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ) {C : ℝ}
    (hJ : ∀ x, ∑ y, |J x y| ≤ C * (s : ℝ)⁻¹)
    (j : TorusSite N) :
    ∑ x, ‖∑ y, (J x y : ℂ) * waveCoeff j y‖ ^ 2 ≤ C ^ 2 * (s : ℝ) ^ 2 := by
  have hc (y : TorusSite N) : ‖waveCoeff j y‖ = ((N : ℝ) ^ 2)⁻¹ := by
    simp only [waveCoeff, norm_mul, norm_inv, norm_pow, norm_natCast, norm_exp_ofReal_mul_I, mul_one]
  let M := C * (s : ℝ)⁻¹ * ((N : ℝ) ^ 2)⁻¹
  have h (x : TorusSite (s * N)) : ‖∑ y, (J x y : ℂ) * waveCoeff j y‖ ≤ M := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_real, Real.norm_eq_abs, hc, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hJ x) (by positivity)
  calc
    _ ≤ ∑ _ : TorusSite (s * N), M ^ 2 :=
      Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2
    _ = _ := by
      simp only [M, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, TorusSite, Fintype.card_fun,
        ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul]
      have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
      field_simp [hN, hs]

end Phi44.Proofs
