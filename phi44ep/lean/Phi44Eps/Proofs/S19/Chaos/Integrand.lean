module

public import Phi44Eps.Proofs.S19.Chaos.Parts
import Phi44Eps.Proofs.S19.Kernels.Sigma
import Phi44Eps.Proofs.S19.Kernels.Symbol

/-!
# The integrand of (e.upper.region): large and small momenta

Paper `paper/phi44eps.tex`, lines 8488–8506. `starIntegrand` is the integrand of (e.upper.region) without the factor in front, with `σ_* = (1 - C₀ε/ρ) s`. With `P = max(|p|,|p'|)`:
* `starIntegrand_le_top`: the region `P ≥ κ/r`;
* `starIntegrand_le_low`: the bound `16 ρ⁻⁴`, which is used for `P ≤ 1/R`;
-/

public section

open Finset

namespace Phi44Eps.Proofs.Chaos

open BlockSymbol

variable {B : UpperBlock} {C₀ c₀ C : ℝ}

/-- `σ_*(p) = (1 - C₀ε/ρ) s(p)`. -/
@[expose] noncomputable def sigmaStar (B : UpperBlock) (C₀ : ℝ) (p : Space) : ℝ := (1 - C₀ * B.ε / B.ρ) * B.s p

/-- The integrand of (e.upper.region). -/
@[expose] noncomputable def starIntegrand (B : UpperBlock) (C₀ : ℝ) (p : Space × Space) : ℝ :=
  (1 - B.s p.1) * (1 - B.s p.2) * modeFactor (sigmaStar B C₀ p.1) (sigmaStar B C₀ p.2) (sigmaStar B C₀ (p.1 + p.2))

/-! ### The factor `𝓜` -/

/-- `𝓜` is nonincreasing (line 8488). -/
theorem modeFactor_mono {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (h1 : 0 < b₁) (h2 : 0 < b₂) (h3 : 0 ≤ b₃) (h1' : b₁ ≤ a₁) (h2' : b₂ ≤ a₂) (h3' : b₃ ≤ a₃) (hb : b₃ ≤ 1) :
    modeFactor a₁ a₂ a₃ ≤ modeFactor b₁ b₂ b₃ := by
  have ha1 := h1.trans_le h1'
  have ha2 := h2.trans_le h2'
  have ha3 := h3.trans h3'
  refine mul_le_mul (one_div_le_one_div_of_le (mul_pos h1 h2) (mul_le_mul h1' h2' h2.le ha1.le)) (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : 0 ≤ (a₁ + a₂ - (b₁ + b₂)) * (1 - b₃) := mul_nonneg (by linarith) (by linarith)
  have e2 : 0 ≤ (1 + b₁ + b₂) * (a₃ - b₃) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem modeFactor_nonneg {a₁ a₂ a₃ : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) : 0 ≤ modeFactor a₁ a₂ a₃ :=
  mul_nonneg (one_div_nonneg.2 (mul_nonneg h1 h2)) (sq_nonneg _)

private theorem modeFactor_comm (a₁ a₂ a₃ : ℝ) : modeFactor a₁ a₂ a₃ = modeFactor a₂ a₁ a₃ := by
  rw [modeFactor, modeFactor, mul_comm a₁, add_right_comm 1 a₁, add_comm a₁]

private theorem modeFactor_le {a₁ a₂ a₃ m : ℝ} (hm : 0 < m) (h1 : 0 < a₁) (h2 : m ≤ a₂) (h3 : 0 ≤ a₃) (h1' : a₁ ≤ 1) (h2' : a₂ ≤ 1) :
    modeFactor a₁ a₂ a₃ ≤ 9 / m ^ 3 * (1 / a₁) := by
  have ha2 := hm.trans_le h2
  have e1 : (1 + a₁ + a₂) / (a₁ + a₂ + a₃) ≤ 3 / m := div_le_div₀ (by norm_num) (by linarith) hm (by linarith)
  calc modeFactor a₁ a₂ a₃ ≤ 1 / (a₁ * m) * (3 / m) ^ 2 :=
        mul_le_mul (one_div_le_one_div_of_le (mul_pos h1 hm) (mul_le_mul_of_nonneg_left h2 h1.le)) (pow_le_pow_left₀ (by positivity) e1 2) (sq_nonneg _) (by positivity)
    _ = _ := by field_simp; norm_num

/-! ### Simple bounds -/

theorem theta_nonneg (hB : BlockFacts C₀ c₀ B) (hC₀ : 0 < C₀) : 0 ≤ C₀ * B.ε / B.ρ := div_nonneg (mul_nonneg hC₀.le hB.eps_pos.le) (rho_pos hB).le

theorem s_le_one (hB : BlockFacts C₀ c₀ B) (p : Space) : B.s p ≤ 1 := by linarith [(one_sub_bounds hB p).1]

theorem s_pos (hB : BlockFacts C₀ c₀ B) (p : Space) : 0 < B.s p := (rho_pos hB).trans_le (rho_le_s hB p)

theorem half_le_star (hB : BlockFacts C₀ c₀ B) (p : Space) : B.s p / 2 ≤ sigmaStar B C₀ p := by
  rw [sigmaStar]
  nlinarith [eps_div_rho_le hB, s_pos hB p]

theorem star_pos (hB : BlockFacts C₀ c₀ B) (p : Space) : 0 < sigmaStar B C₀ p := (half_pos (s_pos hB p)).trans_le (half_le_star hB p)

private theorem mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := (mul_le_of_le_one_left hb ha).trans hb1

theorem star_le_one (hB : BlockFacts C₀ c₀ B) (hC₀ : 0 < C₀) (p : Space) : sigmaStar B C₀ p ≤ 1 :=
  mul_le_one_aux (by linarith [theta_nonneg hB hC₀]) (s_pos hB p).le (s_le_one hB p)

theorem starIntegrand_nonneg (hB : BlockFacts C₀ c₀ B) (p : Space × Space) : 0 ≤ starIntegrand B C₀ p :=
  mul_nonneg (mul_nonneg (one_sub_bounds hB _).1 (one_sub_bounds hB _).1) (modeFactor_nonneg (star_pos hB _).le (star_pos hB _).le)

theorem starIntegrand_le_factor (hB : BlockFacts C₀ c₀ B) (p : Space × Space) :
    starIntegrand B C₀ p ≤ modeFactor (sigmaStar B C₀ p.1) (sigmaStar B C₀ p.2) (sigmaStar B C₀ (p.1 + p.2)) := by
  refine mul_le_of_le_one_left (modeFactor_nonneg (star_pos hB _).le (star_pos hB _).le) ?_
  exact mul_le_one_aux (by linarith [s_pos hB p.1]) (one_sub_bounds hB _).1 (by linarith [s_pos hB p.2])

/-- The region `P ≤ 1/R` (line 8504): all values of `σ_*` are at least `ρ/2`. -/
theorem starIntegrand_le_low (hB : BlockFacts C₀ c₀ B) (p : Space × Space) : starIntegrand B C₀ p ≤ 16 / B.ρ ^ 4 := by
  have hρ := rho_pos hB
  have hρ1 := rho_le_one hB
  have h (q : Space) : B.ρ / 2 ≤ sigmaStar B C₀ q := (div_le_div_of_nonneg_right (rho_le_s hB q) zero_le_two).trans (half_le_star hB q)
  refine (starIntegrand_le_factor hB p).trans ((modeFactor_mono (half_pos hρ) (half_pos hρ) (half_pos hρ).le (h _) (h _) (h _) (by linarith)).trans ?_)
  have e1 : (1 + B.ρ / 2 + B.ρ / 2) / (B.ρ / 2 + B.ρ / 2 + B.ρ / 2) ≤ 2 / B.ρ := by
    rw [div_le_div_iff₀ (by positivity) hρ]
    nlinarith
  calc modeFactor (B.ρ / 2) (B.ρ / 2) (B.ρ / 2) ≤ 1 / (B.ρ / 2 * (B.ρ / 2)) * (2 / B.ρ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e1 2) (by positivity)
    _ = _ := by field_simp; norm_num

/-! ### The region `P ≥ κ/r` -/

/-- The majorant of this region, a function of `r p`. -/
@[expose] noncomputable def topProfile (q : Space) : ℝ := (2 + ‖q‖ ^ (-(8 / 5) : ℝ)) * Real.exp (-(1 / 4 * ‖q‖ ^ 2))

private theorem one_div_star_le {c : ℝ} (hc : 0 < c) (hB : BlockFacts C₀ c₀ B) {p : Space} (hp : p ≠ 0) (h : c * (B.ρ + min 1 (B.r * ‖p‖) ^ B.α) ≤ B.s p) :
    1 / sigmaStar B C₀ p ≤ 2 / c * (2 + ‖B.r • p‖ ^ (-(8 / 5) : ℝ)) := by
  have hr := hB.contractive.pos
  obtain ⟨a1, a2⟩ := alpha_mem hB
  have hu : 0 < B.r * ‖p‖ := mul_pos hr (norm_pos_iff.2 hp)
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  set u := B.r * ‖p‖
  have hm : 0 < min 1 u := lt_min one_pos hu
  have h1 : c / 2 * min 1 u ^ B.α ≤ sigmaStar B C₀ p := by
    refine le_trans ?_ (half_le_star hB p)
    nlinarith [rho_pos hB]
  have h2 : 0 < c / 2 * min 1 u ^ B.α := mul_pos (half_pos hc) (Real.rpow_pos_of_pos hm _)
  refine (one_div_le_one_div_of_le h2 h1).trans ?_
  rw [show 1 / (c / 2 * min 1 u ^ B.α) = 2 / c * (min 1 u ^ B.α)⁻¹ by field_simp, ← Real.rpow_neg hm.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hu8 : 0 ≤ u ^ (-(8 / 5) : ℝ) := Real.rpow_nonneg hu.le _
  rcases le_total 1 u with h3 | h3
  · rw [min_eq_left h3, Real.one_rpow]
    linarith
  · rw [min_eq_right h3]
    have := Real.rpow_le_rpow_of_exponent_ge hu h3 (show -(8 / 5 : ℝ) ≤ -B.α by linarith)
    linarith

/-- The region `P ≥ κ/r` (line 8500). -/
theorem starIntegrand_le_top (hC₀ : 0 < C₀) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) : ∃ A > (0 : ℝ), ∀ {B : UpperBlock} {c₀ : ℝ}, BlockFacts C₀ c₀ B →
    ∀ p : Space × Space, p.1 ∈ brillouinZone → p.2 ∈ brillouinZone → p.1 ≠ 0 → p.2 ≠ 0 → κ ≤ B.r * max ‖p.1‖ ‖p.2‖ →
      starIntegrand B C₀ p ≤ A * (topProfile (B.r • p.1) * topProfile (B.r • p.2)) := by
  obtain ⟨c, hc, hmin⟩ := exists_lower_min hC₀
  set m := c / 2 * κ ^ 2 with hm
  have hm0 : 0 < m := by positivity
  refine ⟨9 / m ^ 3 * (2 / c), by positivity, fun {B c₀} hB p hz1 hz2 hp1 hp2 hP => ?_⟩
  have hr := hB.contractive.pos
  obtain ⟨a1, a2⟩ := alpha_mem hB
  -- `σ_* ≥ m` for a large momentum
  have hbig {q : Space} (hq : q ∈ brillouinZone) (h : κ ≤ B.r * ‖q‖) : m ≤ sigmaStar B C₀ q := by
    have h1 : κ ^ 2 ≤ min 1 (B.r * ‖q‖) ^ B.α := by
      calc κ ^ 2 = κ ^ (2 : ℝ) := (Real.rpow_two κ).symm
        _ ≤ κ ^ B.α := Real.rpow_le_rpow_of_exponent_ge hκ hκ1 (by linarith)
        _ ≤ _ := Real.rpow_le_rpow hκ.le (le_min hκ1 h) (by linarith)
    have h2 := (hmin hB q hq)
    have h3 := half_le_star hB q
    have h4 := mul_le_mul_of_nonneg_left h1 hc.le
    rw [hm]
    nlinarith [mul_pos hc (rho_pos hB)]
  have hexp {q : Space} (hq : q ∈ brillouinZone) : 1 - B.s q ≤ Real.exp (-(1 / 4 * ‖B.r • q‖ ^ 2)) := by
    refine (one_sub_le_exp hB hq).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_assoc]
  have hge (q : Space) : 1 ≤ 2 + ‖B.r • q‖ ^ (-(8 / 5) : ℝ) := by linarith [Real.rpow_nonneg (norm_nonneg (B.r • q)) (-(8 / 5) : ℝ)]
  have hfac : modeFactor (sigmaStar B C₀ p.1) (sigmaStar B C₀ p.2) (sigmaStar B C₀ (p.1 + p.2)) ≤
      9 / m ^ 3 * (2 / c) * ((2 + ‖B.r • p.1‖ ^ (-(8 / 5) : ℝ)) * (2 + ‖B.r • p.2‖ ^ (-(8 / 5) : ℝ))) := by
    have hk : 0 ≤ 9 / m ^ 3 := by positivity
    have key {x y z : ℝ} (hx : x ≤ 2 / c * y) (hy : 1 ≤ y) (hz : 1 ≤ z) : 9 / m ^ 3 * x ≤ 9 / m ^ 3 * (2 / c) * (y * z) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) hk
      exact le_mul_of_one_le_right (zero_le_one.trans hy) hz
    rcases le_total ‖p.1‖ ‖p.2‖ with h | h
    · rw [max_eq_right h] at hP
      exact (modeFactor_le hm0 (star_pos hB _) (hbig hz2 hP) (star_pos hB _).le (star_le_one hB hC₀ _) (star_le_one hB hC₀ _)).trans
        (key (one_div_star_le hc hB hp1 (hmin hB _ hz1)) (hge _) (hge _))
    · rw [max_eq_left h] at hP
      rw [modeFactor_comm, mul_comm (2 + ‖B.r • p.1‖ ^ (-(8 / 5) : ℝ))]
      exact (modeFactor_le hm0 (star_pos hB _) (hbig hz1 hP) (star_pos hB _).le (star_le_one hB hC₀ _) (star_le_one hB hC₀ _)).trans
        (key (one_div_star_le hc hB hp2 (hmin hB _ hz2)) (hge _) (hge _))
  calc starIntegrand B C₀ p ≤ Real.exp (-(1 / 4 * ‖B.r • p.1‖ ^ 2)) * Real.exp (-(1 / 4 * ‖B.r • p.2‖ ^ 2)) *
        (9 / m ^ 3 * (2 / c) * ((2 + ‖B.r • p.1‖ ^ (-(8 / 5) : ℝ)) * (2 + ‖B.r • p.2‖ ^ (-(8 / 5) : ℝ)))) :=
        mul_le_mul (mul_le_mul (hexp hz1) (hexp hz2) (one_sub_bounds hB _).1 (Real.exp_pos _).le) hfac (modeFactor_nonneg (star_pos hB _).le (star_pos hB _).le) (by positivity)
    _ = _ := by rw [topProfile, topProfile]; ring

end Phi44Eps.Proofs.Chaos
