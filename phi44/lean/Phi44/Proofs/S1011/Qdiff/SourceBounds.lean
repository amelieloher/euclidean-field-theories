module

public import Phi44.Proofs.S1011.Qdiff.Algebra
public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds for the normalized quartic sources
(paper lines 3662 and 3666). -/

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {ρ : ℝ}

public theorem qdiff_profile_total {b m : ℕ} [NeZero b] (hb : 3 ≤ b) {ν t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (h : tensorTotal (quarticProfile b m N ν t) = ((1 + t * tau b m)⁻¹) ^ 4) :
    (1 / 81 : ℝ) ≤ tensorTotal (quarticProfile b m N ν t) := by
  have ha := tau_mem_Icc hb m
  have hL : 0 < 1 + t * tau b m := by linarith only [mul_nonneg ht.1.le ha.1]
  have hU : 1 + t * tau b m ≤ 3 := by
    have := mul_le_mul ht.2 ha.2 ha.1 (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  rw [h, show (1 / 81 : ℝ) = (1 / 3) ^ 4 by norm_num]
  apply pow_le_pow_left₀ (by norm_num)
  rw [← one_div]
  exact one_div_le_one_div_of_le hL hU

public theorem qdiff_normalize_norm (hρ : 0 ≤ ρ) {F P : (Fin 4 → TorusSite N) → ℝ}
    {U V : ℝ} (hF : norm4 ρ F ≤ U) (hV : 0 ≤ V) (hP : norm4 ρ P ≤ V)
    (ht : (1 / 81 : ℝ) ≤ tensorTotal P) :
    norm4 ρ (qdiffNormalize F P) ≤ U + 81 * U * V := by
  have hft := (qdiff_total_le_norm hρ).trans hF
  have hU := (abs_nonneg _).trans hft
  have ht₀ := (by norm_num : (0 : ℝ) < 1 / 81).trans_le ht
  have hi : (tensorTotal P)⁻¹ ≤ 81 := by
    rw [← one_div]
    exact (div_le_iff₀ ht₀).mpr (by linarith)
  have hc : |tensorTotal F / tensorTotal P| ≤ 81 * U := by
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr ht₀.le), mul_comm 81]
    exact mul_le_mul hft hi (inv_nonneg.mpr ht₀.le) hU
  exact qdiff_norm_sub_bound hF (qdiff_norm_mul_bound hc hV hP)

/-- Subtracting the squared-coupling prefactors retains a factor of the
coupling, using the comparability of the two running couplings. -/
public theorem qdiff_prefactor_difference {v v' x x' R D : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 2) (hv' : v' ∈ Set.Icc (0 : ℝ) 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx' : x' ∈ Set.Icc (0 : ℝ) 1)
    (hR : 1 ≤ R) (hR' : x' ≤ R * x) (hD : |v - v'| + |x - x'| ≤ D) :
    |v ^ 4 * x ^ 2 - v' ^ 4 * x' ^ 2| ≤ 32 * R * x * D := by
  have hv₄ : |v ^ 4 - v' ^ 4| ≤ 32 * |v - v'| := by
    have hp : 0 ≤ v ^ 3 + v ^ 2 * v' + v * v' ^ 2 + v' ^ 3 := by
      have := hv.1
      have := hv'.1
      positivity
    rw [show v ^ 4 - v' ^ 4 = (v - v') * (v ^ 3 + v ^ 2 * v' + v * v' ^ 2 + v' ^ 3) by ring,
      abs_mul, abs_of_nonneg hp, mul_comm 32]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      _ ≤ 2 ^ 3 + (2 : ℝ) ^ 2 * 2 + (2 : ℝ) * 2 ^ 2 + 2 ^ 3 := by
        obtain ⟨_, _⟩ := hv
        obtain ⟨_, _⟩ := hv'
        gcongr
      _ = _ := by norm_num
  have hx₂ : |x ^ 2 - x' ^ 2| ≤ (2 * R * x) * |x - x'| := by
    rw [show x ^ 2 - x' ^ 2 = (x + x') * (x - x') by ring,
      abs_mul, abs_of_nonneg (add_nonneg hx.1 hx'.1)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h := mul_le_mul_of_nonneg_right hR hx.1
    nlinarith only [h, hR']
  have hx'₂ : x' ^ 2 ≤ R * x :=
    (show x' ^ 2 ≤ x' by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hx'.2 hx'.1).trans hR'
  have hv'₄ : v ^ 4 ≤ 16 := (pow_le_pow_left₀ hv.1 hv.2 4).trans_eq (by norm_num)
  rw [show v ^ 4 * x ^ 2 - v' ^ 4 * x' ^ 2 =
    v ^ 4 * (x ^ 2 - x' ^ 2) + (v ^ 4 - v' ^ 4) * x' ^ 2 by ring]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul, abs_of_nonneg (pow_nonneg hv.1 4), abs_of_nonneg (sq_nonneg x')]
  calc
    _ ≤ 16 * (2 * R * x * |x - x'|) + (32 * |v - v'|) * (R * x) :=
      add_le_add (mul_le_mul hv'₄ hx₂ (abs_nonneg _) (by norm_num))
        (mul_le_mul hv₄ hx'₂ (sq_nonneg _) (by positivity))
    _ = 32 * R * x * (|v - v'| + |x - x'|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by have := hx.1; positivity)

/-- The order-four kernel bound uses twice the rate in the row norm. -/
public theorem qdiff_norm_double_rate {C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (F : (Fin 4 → TorusSite N) → ℝ) (hF : ∀ xs, |F xs| ≤ C * env (2 * ρ) 1 xs) :
    norm4 ρ F ≤ C * convexExpMass (ρ / 4) ^ 4 := by
  apply qdiff_norm_env hρ hC
  intro xs
  apply (hF xs).trans
  apply mul_le_mul_of_nonneg_left _ hC
  simp only [env, Pi.one_apply, one_mul]
  refine Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr ?_
  have h : 0 ≤ ∑ i, torusDist z (xs i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  nlinarith only [mul_nonneg hρ.le h]

end Phi44.Proofs
