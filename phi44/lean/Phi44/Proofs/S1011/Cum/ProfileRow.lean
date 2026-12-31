module

public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S7.Ref.ProfileDistance
import Phi44.Proofs.S7.Ref.WeightedForm

/-!
# Absolute rows between arbitrary reference levels

Summing the profile over the coarse grid gives the bound on the rows
of the multilevel reference mean in Lemma 11.7, paper line 3742.
-/

open scoped Matrix

namespace Phi44.Proofs.Cum

public theorem reference_profile_row_bound (hRef : GaussianReference.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N →
      ∀ i m : ℕ, i ≤ m → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∀ x : TorusSite (b ^ (m - i) * N),
        ∑ y, |condMean b i m N ν t x y| ≤ C * ((b : ℝ) ^ (m - i))⁻¹ := by
  obtain ⟨r, hr, K, hK, hrK⟩ := hRef
  obtain ⟨L, hL, hsum⟩ := torusDist1_exp_row_le (half_pos hr)
  refine ⟨K * Real.exp (2 * r) * L, by positivity, ?_⟩
  intro b N _ _ hb ho hN i m hi ν hν t ht x
  let s := b ^ (m - i)
  obtain ⟨u, _, _, _, hdist⟩ := profileOffset_exists x
  have he (y : TorusSite N) :
      Real.exp (-r * torusDist x (scaleSite s y) / (s : ℝ)) ≤
        Real.exp (2 * r) * Real.exp (-(r / 2) * (torusDist1 u y : ℝ)) := by
    have hh := profileDistance_ge x u y hdist
    rw [← Real.exp_add, mul_div_assoc]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh (half_pos hr).le])
  have hj (y : TorusSite N) :
      |condMean b i m N ν t x y| ≤
        K * (s : ℝ)⁻¹ * Real.exp (-r * torusDist x (scaleSite s y) / (s : ℝ)) := by
    have h := ((hrK b hb ho).1 N hN m ν hν t ht).2.2.2.2.2.2.1 i hi x y
    have h₀ : 0 ≤ (b : ℝ) ^ (m - i) *
        ∑ k, |condMean b i m N ν t (x + unitSite k) y - condMean b i m N ν t x y| := by positivity
    have h₁ := le_add_of_nonneg_right (a := |condMean b i m N ν t x y|)
      (abs_nonneg (deriv (fun ν' => condMean b i m N ν' t x y) ν))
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
    _ = _ := by simp only [s, Nat.cast_pow]; ring

end Phi44.Proofs.Cum
