module

public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Proofs.Exp.PolynomialTerms.Coefficients

/-! Strength prefactors and their differences for NominalTerms (L2089, L2130). -/

public section

namespace SigmaModel.Nominal

theorem strength_norm_bounds {𝕜 : Type} [RCLike 𝕜] {b : ℝ} (hb : 0 < b)
    {B : 𝕜} (hB : ‖B - (b : 𝕜)‖ ≤ b/4) :
    b/2 ≤ ‖B‖ ∧ ‖B‖ ≤ 2*b := by
  have h₁ := norm_sub_norm_le (b : 𝕜) B
  rw [norm_sub_rev, RCLike.norm_ofReal, abs_of_pos hb] at h₁
  have h₂ := norm_sub_norm_le B (b : 𝕜)
  rw [RCLike.norm_ofReal, abs_of_pos hb] at h₂
  constructor <;> linarith

theorem prefactor_norm {𝕜 : Type} [RCLike 𝕜] {b : ℝ} (hb : 0 < b)
    {B : 𝕜} (hB : ‖B - (b : 𝕜)‖ ≤ b/4) (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    ‖B ^ ((p.2 : ℤ) - p.1)‖ ≤ 2 * b ^ ((p.2 : ℤ) - p.1) := by
  obtain ⟨hl, hu⟩ := strength_norm_bounds hb hB
  have hpos : 0 < ‖B‖ := by linarith
  simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [norm_zpow] at *
  all_goals try linarith
  calc
    ‖B‖⁻¹ ≤ (b/2)⁻¹ := inv_anti₀ (by positivity) hl
    _ = 2*b⁻¹ := by ring

theorem inverse_difference {𝕜 : Type} [RCLike 𝕜] {b : ℝ} (hb : 0 < b)
    {B B' : 𝕜} (hB : ‖B - (b : 𝕜)‖ ≤ b/4) (hB' : ‖B' - (b : 𝕜)‖ ≤ b/4) :
    ‖B⁻¹ - B'⁻¹‖ ≤ 4 * b⁻¹^2 * ‖B-B'‖ := by
  have hl := (strength_norm_bounds hb hB).1
  have hl' := (strength_norm_bounds hb hB').1
  have hB0 : B ≠ 0 := by
    intro h
    rw [h, norm_zero] at hl
    linarith
  have hB0' : B' ≠ 0 := by
    intro h
    rw [h, norm_zero] at hl'
    linarith
  rw [show B⁻¹ - B'⁻¹ = (B' - B) * B⁻¹ * B'⁻¹ by field_simp]
  rw [norm_mul, norm_mul, norm_sub_rev B' B, norm_inv, norm_inv]
  have hi : ‖B‖⁻¹ ≤ 2*b⁻¹ := (inv_anti₀ (by positivity) hl).trans_eq (by ring)
  have hi' : ‖B'‖⁻¹ ≤ 2*b⁻¹ := (inv_anti₀ (by positivity) hl').trans_eq (by ring)
  calc
    _ ≤ ‖B-B'‖ * (2*b⁻¹) * (2*b⁻¹) := by gcongr
    _ = _ := by ring

theorem large_u_bound (X : StepData) {s : ℕ} {K : ℝ} (h : X.IsLarge s K) :
    X.u' ≤ 4 * X.eps * X.p := by
  nlinarith only [h.ratioU.2.2, h.window.2]

theorem eps_pos_of_large (X : StepData) {r : ℕ} {K : ℝ} (h : X.IsLarge r K) :
    0 < X.eps := by
  unfold StepData.eps
  exact inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le h.normal.strength))

theorem eps_le_one (X : StepData) {r : ℕ} {K : ℝ} (h : X.IsLarge r K) :
    X.eps ≤ 1 := by
  unfold StepData.eps
  exact inv_le_one_of_one_le₀ (by
    simpa using Real.sqrt_le_sqrt h.normal.strength)

theorem eps_sq_eq_inv (X : StepData) (hb : 0 < X.b) : X.eps^2 = X.b⁻¹ := by
  unfold StepData.eps
  rw [inv_pow, Real.sq_sqrt hb.le]

theorem polynomial_strength_budget (X : StepData) {r : ℕ} {K : ℝ}
    (h : X.IsLarge r K) {𝕜 : Type} [RCLike 𝕜] {B : 𝕜}
    (hB : ‖B - (X.b : 𝕜)‖ ≤ X.b / 4) (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    ‖B ^ ((p.2 : ℤ) - p.1)‖ * X.u'^(2*p.2) ≤ 12288*X.eps^2*X.big^6 := by
  have hb := zero_lt_one.trans_le h.normal.strength
  have hu := h.ratioU.1.le.trans h.ratioU.2.1
  have hU : X.u'^(2*p.2) ≤ (4*X.u^2)^p.2 := by
    rw [pow_mul]
    have hsq := pow_le_pow_left₀ hu h.ratioU.2.2 2
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have hpre := prefactor_norm hb hB p hp
  have hpos : 0 ≤ X.b ^ ((p.2 : ℤ) - p.1) := by positivity
  calc
    _ ≤ 2 * X.b ^ ((p.2 : ℤ) - p.1) * (4*X.u^2)^p.2 := by gcongr
    _ ≤ X.b ^ ((p.2 : ℤ) - p.1) * (3*(4*X.u^2)^p.2) := by
      nlinarith only [mul_nonneg hpos (show 0 ≤ (4*X.u^2)^p.2 by positivity)]
    _ ≤ 12288*X.big^6*X.eps^(2*p.1) := ExpPolynomialTerms.power_bound X h p hp
    _ ≤ _ := by
      have hp' : 1 ≤ p.1 := by
        simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
      have hpow : X.eps^(2*p.1) ≤ X.eps^2 :=
        pow_le_pow_of_le_one (eps_pos_of_large X h).le (eps_le_one X h) (by omega)
      exact (mul_le_mul_of_nonneg_left hpow (show 0 ≤ 12288*X.big^6 by positivity))
        |>.trans_eq (by ring)

theorem polynomial_lipschitz_budget {𝕜 : Type} [RCLike 𝕜] {b u : ℝ}
    (hb : 0 < b) (hu : 0 ≤ u) (hu₁ : u ≤ 1) (B B' : 𝕜)
    (hB : ‖B-(b:𝕜)‖ ≤ b/4) (hB' : ‖B'-(b:𝕜)‖ ≤ b/4)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    ‖B ^ ((p.2 : ℤ) - p.1) - B' ^ ((p.2 : ℤ) - p.1)‖*u^(2*p.2) ≤
      (u^2+4*b⁻¹^2)*u^2*‖B-B'‖ := by
  have hd := inverse_difference hb hB hB'
  have h4 : u^4 ≤ u^2 := pow_le_pow_of_le_one hu hu₁ (by decide)
  have h6 : u^6 ≤ u^4 := pow_le_pow_of_le_one hu hu₁ (by decide)
  have hδ : 0 ≤ ‖B-B'‖ := norm_nonneg _
  simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> try rw [← inv_pow]
  · nlinarith only [mul_nonneg (show 0 ≤ 4*b⁻¹^2*u^2 by positivity) hδ]
  · positivity
  · have h := mul_le_mul_of_nonneg_left h6 hδ
    nlinarith only [h, mul_nonneg (show 0 ≤ 4*b⁻¹^2*u^2 by positivity) hδ]
  · positivity
  · have h := mul_le_mul_of_nonneg_right hd (sq_nonneg u)
    nlinarith only [h, mul_nonneg (show 0 ≤ u^4 by positivity) hδ]

theorem large_tail {X : StepData} {K a : ℝ} (hK : 1 ≤ K)
    (h : X.IsLarge 4 K) (ha : 0 < a) (hKa : 2 / a ≤ K) :
    Real.exp (-a * X.M') ≤ X.b⁻¹^4 := by
  have hK0 := zero_lt_one.trans_le hK
  have hb := zero_lt_one.trans_le h.normal.strength
  have hKa' : 2 ≤ K*a := by
    have := (div_le_iff₀ ha).mp hKa
    linarith
  have hm : (X.M : ℝ) ≤ 2*X.M' := h.ratioM.2
  have harg : -a * X.M' ≤ -(X.M : ℝ)/K := by
    apply (le_div_iff₀ hK0).mpr
    nlinarith only [hm, mul_le_mul_of_nonneg_right hKa' (Nat.cast_nonneg (α := ℝ) X.M')]
  have hbig : 1 ≤ K*X.big^4 := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ h.normal.big)
  have hpos : 0 ≤ X.b^4 * Real.exp (-(X.M : ℝ)/K) := by positivity
  have htail : X.b^4 * Real.exp (-(X.M : ℝ)/K) ≤ 1 := by
    have h' := le_mul_of_one_le_left hpos hbig
    exact h'.trans (by convert h.tail using 1; ring)
  have hh : Real.exp (-(X.M : ℝ)/K) ≤ X.b⁻¹^4 := by
    rw [inv_pow, ← one_div]
    exact (le_div_iff₀ (pow_pos hb 4)).mpr (by rwa [mul_comm])
  exact (Real.exp_le_exp.mpr harg).trans hh

end SigmaModel.Nominal
