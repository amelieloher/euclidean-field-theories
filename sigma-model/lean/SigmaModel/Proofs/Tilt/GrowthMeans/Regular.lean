module

public import SigmaModel.Proofs.Tilt.GrowthMeans.Moments

/-!
# The pair moments of the regular law at the scale of TiltGrowthMeans, P2:L5480–5491

With `g = b^(-1/2) ≤ τ³` and local chart sizes `t ≤ Ct τ`, every error of the second and fourth
moments of a difference of two spins is at most `K (g³ + τ (t_a² + t_b²))`, with `K` independent of
`τ`.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open MeasureTheory Compact Stiff
open scoped RealInnerProductSpace ENNReal NNReal

/-- An exponentially small error is below `b^(-3/2)` for large `b`. -/
theorem mul_exp_neg_le_rpow {C c b : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hb : 1 ≤ b)
    (hbC : (2*C/c^2)^2 ≤ b) : C * Real.exp (-c*b) ≤ b^(-(3/2 : ℝ)) := by
  have hb0 : 0 < b := by linarith
  have h1 : (c*b)^2/2 ≤ Real.exp (c*b) := by
    have h0 : 0 ≤ c*b := mul_nonneg hc.le hb0.le
    have := Real.quadratic_le_exp_of_nonneg h0
    linarith
  have h2 : Real.exp (-c*b) ≤ 2/(c*b)^2 := by
    rw [neg_mul, Real.exp_neg, show 2/(c*b)^2 = ((c*b)^2/2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) h1
  have h3 : 2*C/c^2 ≤ Real.sqrt b :=
    (Real.le_sqrt (by positivity) hb0.le).mpr hbC
  have h4 : b^(-(3/2 : ℝ)) = Real.sqrt b / b^2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast b 2, ← Real.rpow_sub hb0]
    norm_num
  rw [h4]
  refine (mul_le_mul_of_nonneg_left h2 hC).trans ?_
  have h5 : C * (2/(c*b)^2) = (2*C/c^2) / b^2 := by
    field_simp
  rw [h5]
  exact div_le_div_of_nonneg_right h3 (sq_nonneg _)

/-- The sixth moment of a sum of two norms from the two `L⁶` norms. -/
theorem integral_add_norm_pow_six {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {Z Z' : Ω → E} (hZ : MemLp Z 6 μ) (hZ' : MemLp Z' 6 μ)
    {a a' : ℝ} (h : (eLpNorm Z 6 μ).toReal ≤ a)
    (h' : (eLpNorm Z' 6 μ).toReal ≤ a') :
    ∫ x, (‖Z x‖ + ‖Z' x‖)^6 ∂μ ≤ (a + a')^6 := by
  have hs : MemLp (fun x => ‖Z x‖ + ‖Z' x‖) 6 μ := hZ.norm.add hZ'.norm
  have h1 : (eLpNorm (fun x => ‖Z x‖ + ‖Z' x‖) 6 μ).toReal ≤ a + a' := by
    have ht : eLpNorm (fun x => ‖Z x‖ + ‖Z' x‖) 6 μ ≤ eLpNorm Z 6 μ + eLpNorm Z' 6 μ := by
      refine le_trans (eLpNorm_add_le (by norm_num)) (le_of_eq ?_)
      rw [eLpNorm_norm Z hZ.aestronglyMeasurable, eLpNorm_norm Z' hZ'.aestronglyMeasurable]
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hZ.eLpNorm_ne_top, hZ'.eLpNorm_ne_top⟩) ht
    rw [ENNReal.toReal_add hZ.eLpNorm_ne_top hZ'.eLpNorm_ne_top] at h2
    exact h2.trans (add_le_add h h')
  have h3 := hs.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have h4 : ∫ x, ‖‖Z x‖ + ‖Z' x‖‖ ^ (6 : ℝ≥0∞).toReal ∂μ = ∫ x, (‖Z x‖ + ‖Z' x‖)^6 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (by positivity), show (6 : ℝ≥0∞).toReal = ((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [h4, show (6 : ℝ≥0∞).toReal = ((6 : ℕ) : ℝ) by norm_num] at h3
  have h5 : 0 ≤ ∫ x, (‖Z x‖ + ‖Z' x‖)^6 ∂μ := integral_nonneg fun x => by positivity
  have h6 : (eLpNorm (fun x => ‖Z x‖ + ‖Z' x‖) 6 μ).toReal^6 =
      ∫ x, (‖Z x‖ + ‖Z' x‖)^6 ∂μ := by
    rw [h3, ENNReal.toReal_ofReal (Real.rpow_nonneg h5 _),
      Real.rpow_inv_natCast_pow h5 (by norm_num)]
  rw [← h6]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 6

/-- The scalar bounds of the errors in terms of `P = g + t_a + t_b`. -/
private theorem error_sum {g P m δ μ₁ H c12 E₁ E₂ E₁₂ M K2 Cm KC N Dn : ℝ}
    (hg : 0 ≤ g) (hgP : g ≤ P) (hP3 : P ≤ 3) (hm : 0 ≤ m) (hmP : m ≤ M*P) (hδ : 0 ≤ δ)
    (hδP : δ ≤ K2*P) (hμ0 : 0 ≤ μ₁) (hμ : μ₁ ≤ 2*Cm*P^3) (hH0 : 0 ≤ H) (hH : H ≤ N)
    (hc : |c12| ≤ KC) (hDn : 0 ≤ Dn) (hE₁ : E₁ ≤ Cm*P^4) (hE₂ : E₂ ≤ Cm*P^4)
    (hE₁₂ : E₁₂ ≤ Cm*P^4) (hK2 : 0 ≤ K2) (hCm : 0 ≤ Cm) (hKC : 0 ≤ KC) :
    2 * g^2 * |c12| * δ^2 + Dn * (E₁ + E₂ + 2*E₁₂) + 2 * δ * μ₁ + 6 * m^3 + 4 * δ * m^2 +
        4 * δ * H * m^2 + 4 * H * m^3 ≤
      (6*KC*K2^2 + 12*Dn*Cm + 12*K2*Cm + 6*M^3 + 4*K2*M^2 + 4*K2*N*M^2 + 4*N*M^3) * P^3 := by
  have hP : 0 ≤ P := hg.trans hgP
  have hN : 0 ≤ N := hH0.trans hH
  have h4 : P^4 ≤ 3 * P^3 := by
    have := mul_le_mul_of_nonneg_right hP3 (pow_nonneg hP 3)
    nlinarith
  have hδ2 : δ^2 ≤ (K2*P)^2 := pow_le_pow_left₀ hδ hδP 2
  have hm2 : m^2 ≤ (M*P)^2 := pow_le_pow_left₀ hm hmP 2
  have hm3 : m^3 ≤ (M*P)^3 := pow_le_pow_left₀ hm hmP 3
  have t1 : 2 * g^2 * |c12| * δ^2 ≤ 6*KC*K2^2 * P^3 := by
    have a : g^2 ≤ P^2 := pow_le_pow_left₀ hg hgP 2
    have b : 2 * g^2 * |c12| * δ^2 ≤ 2 * P^2 * KC * (K2*P)^2 := by gcongr
    refine b.trans ?_
    have := mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg zero_le_two hKC) (sq_nonneg K2))
    nlinarith
  have t2 : Dn * (E₁ + E₂ + 2*E₁₂) ≤ 12*Dn*Cm * P^3 := by
    have a : E₁ + E₂ + 2*E₁₂ ≤ 4 * (Cm*P^4) := by linarith
    refine (mul_le_mul_of_nonneg_left a hDn).trans ?_
    have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hDn hCm)
    nlinarith
  have t3 : 2 * δ * μ₁ ≤ 12*K2*Cm * P^3 := by
    have a : 2 * δ * μ₁ ≤ 2 * (K2*P) * (2*Cm*P^3) := by gcongr
    refine a.trans ?_
    have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hK2 hCm)
    nlinarith
  have t4 : 6 * m^3 ≤ 6*M^3 * P^3 := by
    rw [mul_pow] at hm3
    linarith
  have t5 : 4 * δ * m^2 ≤ 4*K2*M^2 * P^3 := by
    have a : 4 * δ * m^2 ≤ 4 * (K2*P) * (M*P)^2 := by gcongr
    refine a.trans_eq (by ring)
  have t6 : 4 * δ * H * m^2 ≤ 4*K2*N*M^2 * P^3 := by
    have a : 4 * δ * H * m^2 ≤ 4 * (K2*P) * N * (M*P)^2 := by gcongr
    refine a.trans_eq (by ring)
  have t7 : 4 * H * m^3 ≤ 4*N*M^3 * P^3 := by
    have a : 4 * H * m^3 ≤ 4 * N * (M*P)^3 := by gcongr
    refine a.trans_eq (by ring)
  linarith

/-- The sizes of the pair quantities in terms of `P = g + t_a + t_b`. -/
private theorem scale_facts {g τ ta tb Ct C1 C2 : ℝ} (hg : 0 ≤ g) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hgτ : g ≤ τ^3) (hta : 0 ≤ ta) (htb : 0 ≤ tb) (htaτ : ta ≤ Ct*τ) (htbτ : tb ≤ Ct*τ)
    (hCt : 0 < Ct) (hCtτ : Ct*τ ≤ 1) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) :
    g + (ta+tb) ≤ 3 ∧ (g + (ta+tb))^3 ≤ 4*(1+4*Ct) * (g^3 + τ*(ta^2+tb^2)) ∧
      C1*(ta^3+tb^3) + C2*g ≤ (4*C1+C2) * (g + (ta+tb)) ∧
      C1*(ta^3+tb^3) + C2*g ≤ (2*C1*Ct^3 + C2) * τ^3 := by
  set s := ta + tb with hs
  have hs0 : 0 ≤ s := add_nonneg hta htb
  have hs2 : s ≤ 2 := by
    rw [hs]
    linarith
  have hg1 : g ≤ 1 := hgτ.trans (pow_le_one₀ hτ.le hτ1)
  have hc : ta^3 + tb^3 ≤ s^3 := by
    have h1 : 0 ≤ ta*tb*(ta+tb) := mul_nonneg (mul_nonneg hta htb) hs0
    rw [hs]
    nlinarith
  have hsq : s^2 ≤ 2*(ta^2+tb^2) := by
    rw [hs]
    nlinarith [sq_nonneg (ta-tb)]
  have hsτ : s ≤ 2*(Ct*τ) := by
    rw [hs]
    linarith
  have hs3 : s^3 ≤ 4*Ct * (τ*(ta^2+tb^2)) := by
    have h := mul_le_mul hsτ hsq (sq_nonneg s) (by positivity)
    nlinarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have h1 : (g+s)^3 ≤ 4*(g^3+s^3) := by
      have h0 : 0 ≤ (g+s) * (g-s)^2 := mul_nonneg (add_nonneg hg hs0) (sq_nonneg _)
      nlinarith
    have h2 : 0 ≤ τ*(ta^2+tb^2) := by positivity
    have h3 : 0 ≤ Ct * g^3 := mul_nonneg hCt.le (pow_nonneg hg 3)
    nlinarith
  · have h1 : s^3 ≤ 4*s := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hs2 2) hs0
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left (hc.trans h1) hC1
    have h3 : 0 ≤ C2 * s := mul_nonneg hC2 hs0
    have h4 : 0 ≤ C1 * g := mul_nonneg hC1 hg
    nlinarith
  · have h1 : ta^3 ≤ (Ct*τ)^3 := pow_le_pow_left₀ hta htaτ 3
    have h2 : tb^3 ≤ (Ct*τ)^3 := pow_le_pow_left₀ htb htbτ 3
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC1
    have h4 := mul_le_mul_of_nonneg_left hgτ hC2
    nlinarith

private theorem fourth_error {P δ m K2 M : ℝ} (hP : 0 ≤ P) (hP3 : P ≤ 3) (hδ : 0 ≤ δ)
    (hδP : δ ≤ K2*P) (hm : 0 ≤ m) (hmP : m ≤ M*P) :
    8 * δ^4 + 256 * m^4 ≤ (24*K2^4 + 768*M^4) * P^3 := by
  have a4 : δ^4 ≤ (K2*P)^4 := pow_le_pow_left₀ hδ hδP 4
  have b4 : m^4 ≤ (M*P)^4 := pow_le_pow_left₀ hm hmP 4
  have p4 : P^4 ≤ 3 * P^3 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hP3 (pow_nonneg hP 3)
  calc 8 * δ^4 + 256 * m^4 ≤ 8 * (K2*P)^4 + 256 * (M*P)^4 :=
        add_le_add (mul_le_mul_of_nonneg_left a4 (by norm_num))
          (mul_le_mul_of_nonneg_left b4 (by norm_num))
    _ = (8*K2^4 + 256*M^4) * P^4 := by ring
    _ ≤ (8*K2^4 + 256*M^4) * (3*P^3) := mul_le_mul_of_nonneg_left p4 (by positivity)
    _ = (24*K2^4 + 768*M^4) * P^3 := by ring

/-- The second and fourth moments of the difference of two spins of the regular law at the scales
of the estimate. The constant does not depend on `τ`. -/
theorem exists_pair_regular (d : ℕ) {Ct K2 C1 C2 Cm KC : ℝ} (hCt : 0 < Ct) (hK2 : 0 ≤ K2)
    (hC1 : 0 ≤ C1) (hC2 : 0 < C2) (hCm : 0 ≤ Cm) (hKC : 0 ≤ KC) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (χ : PassProfile (1/32) (1/16)) (τ g ta tb : ℝ), 0 < τ → τ ≤ 1 → 0 < g → g ≤ τ^3 →
      0 ≤ ta → 0 ≤ tb → ta ≤ Ct*τ → tb ≤ Ct*τ → Ct*τ ≤ 1 →
      ∀ (T T' : Amb (d+1)), ‖T‖ = 1 → ‖T'‖ = 1 → ‖T - T'‖ ≤ K2*(ta+tb) →
      ∀ (e e' : Amb d →ₗᵢ[ℝ] Amb (d+1)) (Z Z' : Ω → Amb d), MemLp Z 6 μ → MemLp Z' 6 μ →
      (eLpNorm Z 6 μ).toReal ≤ C1*ta^3 + C2/2*g →
      (eLpNorm Z' 6 μ).toReal ≤ C1*tb^3 + C2/2*g →
      ‖∫ a, Z a ∂μ‖ ≤ Cm*(g+ta)^3 → ‖∫ a, Z' a ∂μ‖ ≤ Cm*(g+tb)^3 →
      ∀ c₁ c₂ c₁₂ : ℝ, |c₁₂| ≤ KC →
      (∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        |(∫ a, ⟪u, e (Z a)⟫ * ⟪v, e (Z a)⟫ ∂μ) -
          g^2 * c₁ * ⟪u, Bg.spinProj T (Bg.spinProj T v)⟫| ≤ Cm*(g+ta)^4) →
      (∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        |(∫ a, ⟪u, e' (Z' a)⟫ * ⟪v, e' (Z' a)⟫ ∂μ) -
          g^2 * c₂ * ⟪u, Bg.spinProj T' (Bg.spinProj T' v)⟫| ≤ Cm*(g+tb)^4) →
      (∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        |(∫ a, ⟪u, e (Z a)⟫ * ⟪v, e' (Z' a)⟫ ∂μ) -
          g^2 * c₁₂ * ⟪u, Bg.spinProj T (Bg.spinProj T' v)⟫| ≤ Cm*(g+ta)^4) →
      (∫ a, ‖spinAt T e (cutCoord χ τ (Z a)) - spinAt T' e' (cutCoord χ τ (Z' a))‖^2 ∂μ ≤
          ‖T-T'‖^2 + g^2 * d * (c₁ + c₂ - 2*c₁₂) + K * (g^3 + τ*(ta^2+tb^2))) ∧
        ∫ a, (‖spinAt T e (cutCoord χ τ (Z a)) -
            spinAt T' e' (cutCoord χ τ (Z' a))‖^2)^2 ∂μ ≤ K * (g^3 + τ*(ta^2+tb^2)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4*C1 + C2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2*C1*Ct^3 + C2 + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 32^4 * A^4 := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 6*KC*K2^2 + 12*((d : ℝ)+1)*Cm + 12*K2*Cm + 6*M^3 +
    4*K2*M^2 + 4*K2*N*M^2 + 4*N*M^3 := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 24*K2^4 + 768*M^4 := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 2*C1*Ct^3 := by positivity
    linarith
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hN0 : 0 ≤ N := by
    rw [hN]
    positivity
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    positivity
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    positivity
  refine ⟨(K₁ + K₂ + 1) * (4*(1+4*Ct)), by positivity, ?_⟩
  intro Ω _ μ _ χ τ g ta tb hτ hτ1 hg hgτ hta htb htaτ htbτ hCtτ T T' hT hT' hδ e e' Z Z'
    hZ hZ' h6 h6' hmean hmean' c₁ c₂ c₁₂ hc h1 h2 h12
  obtain ⟨hP3, hPG, hmP, hmτ⟩ :=
    scale_facts hg.le hτ hτ1 hgτ hta htb htaτ htbτ hCt hCtτ hC1 hC2.le
  rw [← hM] at hmP
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = g + (ta+tb) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = g^3 + τ*(ta^2+tb^2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = C1*(ta^3+tb^3) + C2*g := ⟨_, rfl⟩
  rw [← hP] at hP3
  rw [← hP, ← hG] at hPG
  rw [← hm, ← hP] at hmP
  rw [← hm] at hmτ
  rw [← hG]
  have hm0 : 0 < m := by
    have : 0 ≤ C1*(ta^3+tb^3) := by positivity
    have : 0 < C2*g := mul_pos hC2 hg
    linarith
  have hmA : m ≤ A * τ^3 :=
    hmτ.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hτ.le 3))
  have hgP : g ≤ P := by
    rw [hP]
    exact le_add_of_nonneg_right (add_nonneg hta htb)
  have hP0 : 0 ≤ P := hg.le.trans hgP
  have htaP : g + ta ≤ P := by
    rw [hP]
    linarith
  have htbP : g + tb ≤ P := by
    rw [hP]
    linarith
  have h6m : ∫ a, (‖Z a‖ + ‖Z' a‖)^6 ∂μ ≤ m^6 := by
    refine (integral_add_norm_pow_six hZ hZ' h6 h6').trans_eq ?_
    rw [hm]
    ring
  have hsP : ta + tb ≤ P := by
    rw [hP]
    exact le_add_of_nonneg_left hg.le
  have hδP : ‖T-T'‖ ≤ K2*P := hδ.trans (mul_le_mul_of_nonneg_left hsP hK2)
  obtain ⟨μ₁, hμ₁⟩ : ∃ μ₁ : ℝ, μ₁ = ‖∫ a, Z a ∂μ‖ + ‖∫ a, Z' a ∂μ‖ := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ₁ := by
    rw [hμ₁]
    positivity
  have hμ : μ₁ ≤ 2*Cm*P^3 := by
    have a : Cm*(g+ta)^3 ≤ Cm*P^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htaP 3) hCm
    have b : Cm*(g+tb)^3 ≤ Cm*P^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htbP 3) hCm
    rw [hμ₁]
    linarith
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (32/τ)^4 * m^3 := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by
    rw [hH]
    positivity
  have hH' : H ≤ N := by
    have m3 : m^3 ≤ (A * τ^3)^3 := pow_le_pow_left₀ hm0.le hmA 3
    have e1 : (32/τ)^4 * (A * τ^3)^3 = 32^4 * (A^3 * τ^5) := by
      field_simp
    have t5 : A^3 * τ^5 ≤ A^4 :=
      (mul_le_of_le_one_right (pow_nonneg hA0 3) (pow_le_one₀ hτ.le hτ1)).trans
        (pow_le_pow_right₀ hA1 (by norm_num))
    rw [hH, hN]
    refine (mul_le_mul_of_nonneg_left m3 (by positivity)).trans ?_
    rw [e1]
    exact mul_le_mul_of_nonneg_left t5 (by positivity)
  have hE (t : ℝ) (ht : 0 ≤ t) (htP : g + t ≤ P) : Cm*(g+t)^4 ≤ Cm*P^4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hg.le ht) htP 4) hCm
  have hV := integral_frame_diff_le hT hT' e e' (hZ.mono_exponent (by norm_num))
    (hZ'.mono_exponent (by norm_num)) (sq_nonneg g) h1 h2 h12
  have hsp := integral_spin_diff_le χ hτ hτ1 hT hT' e e' hZ hZ' hm0 h6m hV le_rfl
  rw [← hμ₁] at hsp
  have hsum := error_sum (Dn := (d : ℝ)+1) (H := H) (c12 := c₁₂) hg.le hgP hP3 hm0.le hmP
    (norm_nonneg (T-T')) hδP (by positivity) hμ (by positivity) hH' hc (by positivity)
    (hE ta hta htaP) (hE tb htb htbP) (hE ta hta htaP) hK2 hCm hKC
  rw [← hK₁] at hsum
  have hfin (k : ℝ) (hk0 : 0 ≤ k) (hk : k ≤ K₁ + K₂ + 1) :
      k * P^3 ≤ (K₁ + K₂ + 1) * (4*(1+4*Ct)) * G := by
    rw [mul_assoc]
    exact mul_le_mul hk hPG (pow_nonneg hP0 3) (by positivity)
  constructor
  · refine hsp.1.trans ?_
    have h := hfin K₁ hK₁0 (by linarith)
    have e5 : (32/τ)^4 * m^5 = H * m^2 := by
      rw [hH]
      ring
    have e6 : (32/τ)^4 * m^6 = H * m^3 := by
      rw [hH]
      ring
    have e5' : 4 * ‖T-T'‖ * (32/τ)^4 * m^5 = 4 * ‖T-T'‖ * H * m^2 := by
      linear_combination (4 * ‖T-T'‖) * e5
    have e6' : 4 * (32/τ)^4 * m^6 = 4 * H * m^3 := by
      linear_combination 4 * e6
    rw [e5', e6']
    linarith only [hsum, h]
  · have e4 : (fun a => (‖spinAt T e (cutCoord χ τ (Z a)) -
          spinAt T' e' (cutCoord χ τ (Z' a))‖^2)^2) =
        fun a => ‖spinAt T e (cutCoord χ τ (Z a)) - spinAt T' e' (cutCoord χ τ (Z' a))‖^4 := by
      funext a
      rw [← pow_mul]
    rw [e4]
    refine hsp.2.trans ?_
    have h := hfin K₂ hK₂0 (by linarith)
    refine le_trans ?_ h
    rw [hK₂]
    exact fourth_error hP0 hP3 (norm_nonneg _) hδP hm0.le hmP

end SigmaModel.TiltGrowthMeans
