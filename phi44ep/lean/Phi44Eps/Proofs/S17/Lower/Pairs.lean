module

public import Phi44Eps.Proofs.S17.Lower.Noise
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Identity.Main
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S17.Lower.Envelope
import Phi44Eps.Proofs.S17.Lower.Far
import Phi44Eps.Proofs.S17.Lower.Pairing
import Phi44Eps.Proofs.S17.Lower.Scalars

/-!
# The pairing with the function of a regular pair

Paper `paper/phi44eps.tex`, Steps 3 and 4, lines 7012–7073. For the pair `(m,j)` let `x = 2^j` and `y = 2^m`. The two-scale identity writes the pairing as a sum of four terms. They are estimated for `y ≤ H x Λ_s` by the
inequality of Cauchy and Schwarz, and for `y > H x Λ_s` by the interpolation far from `x₀`. The result is `E[⟨u, 𝒢_s⟩] ≤ C Λ_s^{1/2} x^{1/4} (xy)^{-1/20} E[|u|²]^{1/2} ℬ` (`pair_le`), which is summable over the pairs.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower

variable {c₁ C₀ A Rmax T R κ κ' s D ℓ' ρ U : ℝ} {C : Consts} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N} {u : M.Fld → M.Fld} {N₁ N₂ N₃ m j : ℕ}

/-- The near pairs `y ≤ H x L` (line 7027). -/
private theorem near_scalar {x y L H : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hL : 1 ≤ L) (hH : 1 ≤ H) (h : y ≤ H * x * L) : (x * y * L) ^ (1 / 100 : ℝ) ≤ H * (√L * (x ^ (1 / 4 : ℝ) * (x * y) ^ (-(1 / 20) : ℝ))) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hL0 : 0 < L := by linarith
  have hH0 : 0 < H := by linarith
  have hxy : 0 < x * y := mul_pos hx0 hy0
  have h1 : (x * y) ^ (3 / 50 : ℝ) ≤ H * x ^ (3 / 25 : ℝ) * L ^ (3 / 50 : ℝ) := by
    calc (x * y) ^ (3 / 50 : ℝ) ≤ (H * (x ^ 2 * L)) ^ (3 / 50 : ℝ) := Real.rpow_le_rpow hxy.le (by nlinarith) (by norm_num)
      _ = H ^ (3 / 50 : ℝ) * (x ^ (3 / 25 : ℝ) * L ^ (3 / 50 : ℝ)) := by
        rw [Real.mul_rpow hH0.le (by positivity), Real.mul_rpow (by positivity) hL0.le, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
        norm_num
      _ ≤ H * (x ^ (3 / 25 : ℝ) * L ^ (3 / 50 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le hH (by norm_num)).trans_eq (Real.rpow_one H)
      _ = _ := by ring
  calc (x * y * L) ^ (1 / 100 : ℝ) = (x * y) ^ (3 / 50 : ℝ) * L ^ (1 / 100 : ℝ) * (x * y) ^ (-(1 / 20) : ℝ) := by
        rw [Real.mul_rpow hxy.le hL0.le, mul_right_comm, ← Real.rpow_add hxy]
        norm_num
    _ ≤ H * x ^ (3 / 25 : ℝ) * L ^ (3 / 50 : ℝ) * L ^ (1 / 100 : ℝ) * (x * y) ^ (-(1 / 20) : ℝ) := by gcongr
    _ = H * (L ^ (7 / 100 : ℝ) * (x ^ (3 / 25 : ℝ) * (x * y) ^ (-(1 / 20) : ℝ))) := by
        rw [show (7 / 100 : ℝ) = 3 / 50 + 1 / 100 by norm_num, Real.rpow_add hL0]
        ring
    _ ≤ _ := by
        rw [Real.sqrt_eq_rpow]
        have e1 : L ^ (7 / 100 : ℝ) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
        have e2 : x ^ (3 / 25 : ℝ) ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
        gcongr

private theorem inv_scalar {x y L : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hL : 1 ≤ L) : (x * y * L)⁻¹ ≤ √L * (x ^ (1 / 4 : ℝ) * (x * y) ^ (-(1 / 20) : ℝ)) := by
  have hxy : 1 ≤ x * y := one_le_mul_of_one_le_of_one_le hx hy
  have h1 : (x * y * L)⁻¹ ≤ (x * y) ^ (-(1 / 20) : ℝ) := by
    calc (x * y * L)⁻¹ ≤ (x * y)⁻¹ := inv_anti₀ (by linarith) (le_mul_of_one_le_right (by linarith) hL)
      _ = (x * y) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hxy (by norm_num)
  have h2 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have h3 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have h4 : 0 ≤ (x * y) ^ (-(1 / 20) : ℝ) := by positivity
  exact h1.trans ((le_mul_of_one_le_left h4 h3).trans (le_mul_of_one_le_left (by positivity) h2))

namespace PairCtx

variable (pc : PairCtx c₁ C₀ A C J M Rmax T R κ h b x₀ N₁ N₂ N₃ κ' s D ℓ' ρ U m j u)

include pc

theorem env_len_le : envAt J M T κ s ≤ (D ^ N₂) ^ J.slope * M.slopeEnv J.slope T ℓ' := by
  have cx := pc.cx
  have h1 := one_le_env cx.adm cx.le_T cx.κ_pos cx.slope_pos.le pc.sc.le_len pc.sc.len_le
  have hb0 := cx.sbar_pos pc.hs
  have hℓ0 := pc.len_pos
  refine (env_step cx.adm cx.le_T cx.κ_pos pc.sc.le_len pc.sc.len_le_sbar (min_le_right _ _)).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hℓ0).2 pc.sc.ratio) cx.slope_pos.le) (by linarith)

/-- `(D^{N₂})^δ ≤ D^{1/50}`. -/
theorem pow_slope_le (hA : 50 * N₂ ≤ A) : (D ^ N₂) ^ J.slope ≤ D ^ (1 / 50 : ℝ) := by
  have h1 := pc.cx.mul_slope_le hA
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [pc.hD])]
  exact Real.rpow_le_rpow_of_exponent_le pc.one_le_D (by linarith)

/-- `R/ℓ' ≤ e^{Λ_s} D^{N₂}`. -/
theorem R_div_le : R / ℓ' ≤ Real.exp (logScale J M T R κ s) * D ^ N₂ := by
  have hb0 := pc.cx.sbar_pos pc.hs
  have hℓ0 := pc.len_pos
  have hR0 := pc.cx.R_pos
  calc R / ℓ' = R / sbar M T κ s * (sbar M T κ s / ℓ') := by field_simp
    _ ≤ _ := mul_le_mul (pc.cx.ratio_le_exp pc.hs) ((div_le_iff₀ hℓ0).2 pc.sc.ratio) (by positivity) (Real.exp_pos _).le

/-- The scalar factors in the far pairs (lines 7043–7049). -/
private theorem far_const (hB : Big C A N₁ N₂ N₃) (hA : 50 * N₂ ≤ A) {D₀ y : ℝ} (hD₀ : 0 < D₀) (hy1 : 1 ≤ y) (hyD : y ≤ D)
    (hfar : Real.exp (8 * logScale J M T R κ s) * D ^ (7 * N₂ + 6) * Real.exp (-(c₁ / 48 * y)) ≤ 1) :
    κ' ^ 2 * (D₀ * y ^ 3 * Real.exp (-(c₁ / 8 * y / 6)) * (R / ρ) ^ 2 * R ^ (2 * M.α) * starNormSq (c₁ / 8) R x₀ b) ≤ D₀ * (C₀ * C.growth) * (D⁻¹) ^ 2 * bSq c₁ J M T R h κ x₀ b s := by
  have cx := pc.cx
  have hM := cx.adm
  have h0 := cx.s₀_pos
  have hα := alpha_mem hM
  have hD1 := pc.one_le_D
  have hD0 : 0 < D := by linarith
  have hR0 := cx.R_pos
  have hℓ0 := pc.len_pos
  have hρ0 := pc.ρ_pos
  have hκ' := pc.rate_pos
  have hBn := cx.bSq_nonneg (h := h) (x₀ := x₀) pc.hs
  have hg := cx.cpos.growth
  have hC0 : 0 < C₀ := by linarith [cx.one_le_C₀]
  set L := logScale J M T R κ s with hL
  set a' := M.invMob (.ofReal T) κ' with ha'
  set E' := M.slopeEnv J.slope T ℓ' with hE'
  set B := bSq c₁ J M T R h κ x₀ b s with hBd
  obtain ⟨a1, a2, -⟩ := rate_facts hM cx.le_T hκ' (by rw [pc.hlen]; exact pc.sc.le_len)
  rw [pc.hlen] at a2
  have hE1 : 1 ≤ E' := one_le_env hM cx.le_T cx.κ_pos cx.slope_pos.le pc.sc.le_len pc.sc.len_le
  have hEa : E' ≤ a' := by
    rw [ha', pc.hinv]
    exact env_le_invMobAt hM cx.le_T cx.κ_pos pc.sc.le_len pc.sc.len_le
  have ha0 : 0 < a' := by linarith
  have hlR : ℓ' ≤ R := pc.len_le.trans pc.ρ_lt.le
  have hq1 : 1 ≤ R / ℓ' := (one_le_div hℓ0).2 hlR
  -- the inverse mobilities
  have h1 : M.invMob (.ofReal T) κ ≤ C₀ * C.growth * Real.exp L * (R / ℓ') * a' := by
    have h2 := invMob_le_env cx.cpos cx.inputs hC0.le cx.gbar_pos.le cx.le_R cx.R_le cx.T_le cx.hyp (δ := J.slope) (by linarith [cx.growth_mul_le hB.growth, cx.slope_pos]) (cx.slope_le_one (by linarith [hB.A_ge])) pc.sc.le_len pc.sc.len_le hlR
    refine h2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (cx.Λ_le (by linarith [hB.A_ge]) pc.hs pc.hsR)) (by positivity)) (by positivity)) hEa (by linarith) (by positivity))
  have h2 : envAt J M T κ s ≤ D * a' := by
    refine pc.env_len_le.trans (mul_le_mul ?_ hEa (by linarith) hD0.le)
    exact (pc.pow_slope_le hA).trans ((Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)).trans_eq (Real.rpow_one D))
  have h3 : starNormSq (c₁ / 8) R x₀ b ≤ C₀ * C.growth * Real.exp L * (R / ℓ') * a' * (D * a') * B :=
    (cx.starNormSq_le pc.hs).trans (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (zero_le_one.trans (cx.one_le_env pc.hs)) (by positivity)) hBn)
  -- the powers of `R/ℓ'`
  have h4 : κ' ^ 2 * R ^ (2 * M.α) * (a' * a') ≤ (R / ℓ') ^ 4 := by
    have e1 : R ^ (2 * M.α) = (R / ℓ') ^ (2 * M.α) * (ℓ' ^ M.α * ℓ' ^ M.α) := by
      rw [← Real.rpow_add hℓ0, ← two_mul, ← Real.mul_rpow (by positivity) hℓ0.le, div_mul_cancel₀ _ hℓ0.ne']
    calc _ = (a' * κ' * ℓ' ^ M.α) ^ 2 * (R / ℓ') ^ (2 * M.α) := by rw [e1]; ring
      _ = (R / ℓ') ^ (2 * M.α) := by rw [a2]; ring
      _ ≤ (R / ℓ') ^ ((4 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by push_cast; linarith [hα.2])
      _ = _ := Real.rpow_natCast _ _
  have h5 : (R / ρ) ^ 2 ≤ (R / ℓ') ^ 2 := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hR0.le hℓ0 pc.len_le) 2
  have hq := pc.R_div_le
  rw [← hL] at hq
  have h6 : (R / ℓ') ^ 7 ≤ (Real.exp L * D ^ N₂) ^ 7 := pow_le_pow_left₀ (by positivity) hq 7
  have e8 : Real.exp (8 * L) = Real.exp L ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  have ec : Real.exp (-(c₁ / 8 * y / 6)) = Real.exp (-(c₁ / 48 * y)) := by ring_nf
  rw [ec]
  set X := Real.exp (-(c₁ / 48 * y)) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hst : 0 ≤ starNormSq (c₁ / 8) R x₀ b := Ctx.starNormSq_nonneg
  calc _ ≤ κ' ^ 2 * (D₀ * y ^ 3 * X * (R / ℓ') ^ 2 * R ^ (2 * M.α) * (C₀ * C.growth * Real.exp L * (R / ℓ') * a' * (D * a') * B)) := by gcongr
    _ = D₀ * (C₀ * C.growth) * (y ^ 3 * D * Real.exp L * X) * (R / ℓ') ^ 3 * (κ' ^ 2 * R ^ (2 * M.α) * (a' * a')) * B := by ring
    _ ≤ D₀ * (C₀ * C.growth) * (D ^ 3 * D * Real.exp L * X) * (R / ℓ') ^ 3 * (R / ℓ') ^ 4 * B := by gcongr
    _ = D₀ * (C₀ * C.growth) * (D ^ 3 * D * Real.exp L * X) * (R / ℓ') ^ 7 * B := by ring
    _ ≤ D₀ * (C₀ * C.growth) * (D ^ 3 * D * Real.exp L * X) * (Real.exp L * D ^ N₂) ^ 7 * B := by gcongr
    _ = D₀ * (C₀ * C.growth) * (D⁻¹) ^ 2 * (Real.exp (8 * L) * D ^ (7 * N₂ + 6) * X) * B := by
        rw [e8]
        field_simp
        ring
    _ ≤ D₀ * (C₀ * C.growth) * (D⁻¹) ^ 2 * 1 * B := by gcongr
    _ = _ := by ring

/-- The number `X` in `near_le`. -/
private theorem near_const (hA : 50 * N₂ ≤ A) : √(2 * C.test * U * ((D ^ N₂) ^ J.slope * bSq c₁ J M T R h κ x₀ b s)) ≤ √(2 * C.test) * D ^ (1 / 100 : ℝ) * (√U * √(bSq c₁ J M T R h κ x₀ b s)) := by
  have hD0 : 0 < D := by linarith [pc.hD]
  have hct := pc.cx.cpos.test
  have hU := pc.hu.U_nonneg
  have hBn := pc.cx.bSq_nonneg (h := h) (x₀ := x₀) pc.hs
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * C.test * U), Real.sqrt_mul (by positivity : 0 ≤ 2 * C.test) U, Real.sqrt_mul (by positivity : 0 ≤ (D ^ N₂) ^ J.slope)]
  have h1 : √((D ^ N₂) ^ J.slope) ≤ D ^ (1 / 100 : ℝ) := by
    refine (Real.sqrt_le_sqrt (pc.pow_slope_le hA)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD0.le]
    norm_num
  calc _ = √(2 * C.test) * √((D ^ N₂) ^ J.slope) * (√U * √(bSq c₁ J M T R h κ x₀ b s)) := by ring
    _ ≤ _ := by gcongr

/-- `(s₀/ρ)^α D^{1/100} ≤ D⁻¹` (line 7029). -/
private theorem mob_const (hB : Big C A N₁ N₂ N₃) : (M.s₀ / ρ) ^ M.α * D ^ (1 / 100 : ℝ) ≤ D⁻¹ := by
  have h0 := pc.cx.s₀_pos
  have hD1 := pc.one_le_D
  have hD0 : 0 < D := by linarith
  have hℓ0 := pc.len_pos
  have hρ0 := pc.ρ_pos
  have h1 : D ^ 2 ≤ √(sbar M T κ s / (4 * M.s₀)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hD1 (by linarith [hB.N₃_ge])).trans pc.hDP
  have h2 : M.s₀ / ρ ≤ (D ^ 2)⁻¹ := by
    calc M.s₀ / ρ ≤ (4 * M.s₀) / ℓ' := div_le_div₀ (by linarith) (by linarith) hℓ0 pc.len_le
      _ = (ℓ' / (4 * M.s₀))⁻¹ := (inv_div _ _).symm
      _ ≤ _ := inv_anti₀ (by positivity) (h1.trans pc.sc.sqrt_le)
  have h3 : (M.s₀ / ρ) ^ M.α ≤ M.s₀ / ρ := by
    refine (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hρ0).2 (by linarith [pc.le_ρ])) (by linarith [(alpha_mem pc.cx.adm).1] : 1 ≤ M.α)).trans_eq (Real.rpow_one _)
  have h4 : D ^ (1 / 100 : ℝ) ≤ D := (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)).trans_eq (Real.rpow_one D)
  calc _ ≤ (D ^ 2)⁻¹ * D := mul_le_mul (h3.trans h2) h4 (by positivity) (by positivity)
    _ = _ := by field_simp

end PairCtx

/-- **The pairing with the function of a regular pair.** -/
theorem pair_le (C : Consts) (hC : C.Pos) (c₁ : ℝ) (hc : 0 < c₁) (hc1 : c₁ ≤ 1 / 8) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (N₁ N₂ N₃ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A Rmax T R κ κ' s D ℓ' ρ U : ℝ) (J : JunctionConstants) (M : ObsModel) (h b : M.Fld) (x₀ : TorusSite M.N) (u : M.Fld → M.Fld) (m j : ℕ),
      Big C A N₁ N₂ N₃ → 50 * N₂ ≤ A → PairCtx c₁ C₀ A C J M Rmax T R κ h b x₀ N₁ N₂ N₃ κ' s D ℓ' ρ U m j u → 1 ≤ logScale J M T R κ s → D = 2 ^ j * 2 ^ m * logScale J M T R κ s →
      (∀ s', 4 * M.s₀ ≤ s' → s' ≤ s / Real.exp 1 → Claim c₁ J M T R h κ x₀ b s') →
      ∫⁻ k, .ofReal (u k ⬝ᵥ visGrad M s R h κ b k) ∂M.obsLaw s (.ofReal R) h ≤
        ENNReal.ofReal (K * (√(logScale J M T R κ s) * ((2 ^ j) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ j * 2 ^ m) ^ (-(1 / 20) : ℝ))) * (√U * √(bSq c₁ J M T R h κ x₀ b s))) := by
  obtain ⟨Kn, hKn, Hn⟩ := noise_le C hC C₀ N₁ N₂ N₃
  obtain ⟨D₀, hD₀, Hf⟩ := far_le (C := C) hC.linear hc hc1
  obtain ⟨H, hH, Hs⟩ := far_scalar (7 * N₂ + 6) 8 (show 0 < c₁ / 48 by positivity)
  set Kx := √(2 * C.test) with hKx
  set Kf := √(D₀ * (C₀ * C.growth)) with hKf
  have hKx0 : 0 ≤ Kx := Real.sqrt_nonneg _
  have hKf0 : 0 ≤ Kf := Real.sqrt_nonneg _
  have hp := hC.pos
  have hH0 : 0 < H := by linarith
  refine ⟨C.pos * (4 * Kx * H + 2 * Kx + Kf + Kn), by positivity, fun A Rmax T R κ κ' s D ℓ' ρ U J M h b x₀ u m j hB hA pc hL1 hDe hcl => ?_⟩
  have cx := pc.cx
  have hM := cx.adm
  have hD1 := pc.one_le_D
  have hD0 : 0 < D := by linarith
  have hU := pc.hu.U_nonneg
  have hn := Hn c₁ A Rmax T R κ κ' s D ℓ' ρ U J M h b x₀ u m j hB pc hcl
  obtain ⟨-, n1, n2, n3⟩ := near_le cx pc.hs pc.hsR hD1 pc.hu pc.sc pc.hκκ pc.hlen pc.hinv pc.hT
  have nX := pc.near_const hA
  have hmob := pc.mob_const hB
  obtain ⟨-, -, -, -, -, -, id1, -⟩ := twoScaleIdentity M hM (.ofReal R) h (FastPart.isLongBase hM cx.le_R h) ρ pc.le_ρ ((ENNReal.ofReal_lt_ofReal_iff cx.R_pos).2 pc.ρ_lt) κ κ' cx.κ_pos pc.rate_pos b _ pc.hv
  have hpair := pairing_le cx.inputs hp.le pc.le_ρ pc.sc.ρ_lt.le pc.hsR pc.ρ_lt cx.κ_pos cx.b_nonneg pc.hu.measurable pc.hu.nonneg (by rw [pc.hu.mean]; exact ENNReal.ofReal_ne_top) pc.hv
  refine hpair.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  rw [id1]
  set r := ∫ k, M.response (.ofReal ρ) k κ' (M.testVector s s ρ R h u k) b ∂M.obsLaw ρ (.ofReal R) h
  set e := ∫ k, M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' (M.testVector s s ρ R h u k)) (M.slowGrad (.ofReal R) h κ b) ∂M.obsLaw ρ (.ofReal R) h with he
  set mo := M.mobTerm ρ (.ofReal R) h κ κ' (M.testVector s s ρ R h u) b
  set no := M.noiseTerm ρ (.ofReal R) h κ' (M.testVector s s ρ R h u) (M.slowGrad (.ofReal R) h κ b)
  set B := bSq c₁ J M T R h κ x₀ b s with hBd
  have hBn : 0 ≤ B := cx.bSq_nonneg pc.hs
  set W := √U * √B with hW
  have hW0 : 0 ≤ W := by positivity
  have hx : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have hy : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  set L := logScale J M T R κ s with hLd
  set F := √L * ((2 ^ j) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ j * 2 ^ m) ^ (-(1 / 20) : ℝ)) with hF
  have hF0 : 0 ≤ F := by positivity
  have hDF : D⁻¹ ≤ F := by rw [hDe]; exact inv_scalar hx hy hL1
  have hno : |no| ≤ Kn * D⁻¹ * W := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hn
  have hno' : -no ≤ Kn * F * W := (neg_le_abs no).trans (hno.trans (by gcongr))
  have hs1 : (M.s₀ / ρ) ^ M.α ≤ 1 := Real.rpow_le_one (div_nonneg cx.s₀_pos.le pc.ρ_pos.le) ((div_le_one pc.ρ_pos).2 (by linarith [pc.le_ρ, cx.s₀_pos])) (by linarith [(alpha_mem hM).1])
  have hs0 : 0 ≤ (M.s₀ / ρ) ^ M.α := Real.rpow_nonneg (div_nonneg cx.s₀_pos.le pc.ρ_pos.le) _
  have hmo : mo ≤ 2 * (M.s₀ / ρ) ^ M.α * (Kx * D ^ (1 / 100 : ℝ) * W) := (le_abs_self _).trans (n3.trans (mul_le_mul_of_nonneg_left nX (by positivity)))
  have hKF : 0 ≤ Kx * F * W := by positivity
  rcases le_or_gt ((2 : ℝ) ^ m) (H * 2 ^ j * L) with hnear | hfar
  · have hDn : D ^ (1 / 100 : ℝ) ≤ H * F := by rw [hDe]; exact near_scalar hx hy hL1 hH hnear
    have hX : Kx * D ^ (1 / 100 : ℝ) * W ≤ Kx * (H * F) * W := by gcongr
    have hX0 : 0 ≤ Kx * D ^ (1 / 100 : ℝ) * W := by positivity
    have hmo' : mo ≤ 2 * (Kx * D ^ (1 / 100 : ℝ) * W) := hmo.trans (by nlinarith)
    have hKf' : 0 ≤ Kf * F * W := by positivity
    calc κ * r + (1 - κ / κ') * e + mo - no ≤ 4 * (Kx * (H * F) * W) + Kn * F * W := by linarith [n1.trans nX, n2.trans nX]
      _ ≤ _ := by linarith [(by ring : (4 * Kx * H + 2 * Kx + Kf + Kn) * (F * W) = 4 * (Kx * (H * F) * W) + 2 * (Kx * F * W) + Kf * F * W + Kn * F * W)]
  · have hsc := Hs (2 ^ j) (2 ^ m) L hx hL1 hfar.le
    rw [← hDe] at hsc
    have hyD : (2 : ℝ) ^ m ≤ D := by
      rw [hDe]
      exact (le_mul_of_one_le_left (by positivity) hx).trans (le_mul_of_one_le_right (by positivity) hL1)
    have hZ := pc.far_const hB hA hD₀ hy hyD hsc
    have hf := Hf J M Rmax cx.inputs R s ρ κ κ' h b u x₀ m pc.le_ρ pc.sc.ρ_lt.le pc.hsR pc.ρ_lt (cx.R_le.trans cx.T_le) cx.κ_pos pc.hκκ cx.b_nonneg pc.hu.measurable pc.hu.nonneg (by rw [pc.hu.mean]; exact ENNReal.ofReal_ne_top) pc.hu.shell pc.hv
    rw [pc.hu.mean, ← NoiseLayer.ofReal_sqrt, ← NoiseLayer.ofReal_sqrt, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul pc.rate_pos.le] at hf
    have hf1 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg pc.rate_pos.le (by positivity))).1 hf
    rw [show (2 : ℝ) ^ (3 * m) = (2 ^ m) ^ 3 by rw [mul_comm, pow_mul]] at hf1
    set Z := D₀ * (2 ^ m) ^ 3 * Real.exp (-(c₁ / 8 * 2 ^ m / 6)) * (R / ρ) ^ 2 * R ^ (2 * M.α) * starNormSq (c₁ / 8) R x₀ b with hZd
    have hZ1 : κ' * √Z ≤ Kf * D⁻¹ * √B := by
      have h1 := Real.sqrt_le_sqrt hZ
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pc.rate_pos.le] at h1
      refine h1.trans_eq ?_
      have hg := cx.cpos.growth
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hfirst : κ * r + (1 - κ / κ') * e ≤ Kf * F * W := by
      calc _ ≤ κ' * (√U * √Z) := hf1
        _ = √U * (κ' * √Z) := by ring
        _ ≤ √U * (Kf * D⁻¹ * √B) := mul_le_mul_of_nonneg_left hZ1 (Real.sqrt_nonneg _)
        _ = Kf * D⁻¹ * W := by rw [hW]; ring
        _ ≤ _ := by gcongr
    have hmo' : mo ≤ 2 * (Kx * F * W) := by
      calc mo ≤ 2 * (Kx * ((M.s₀ / ρ) ^ M.α * D ^ (1 / 100 : ℝ)) * W) := hmo.trans_eq (by ring)
        _ ≤ 2 * (Kx * F * W) := by
          have := hmob.trans hDF
          gcongr
    have h7 : 0 ≤ 4 * Kx * H * (F * W) := by positivity
    calc κ * r + (1 - κ / κ') * e + mo - no ≤ Kf * F * W + 2 * (Kx * F * W) + Kn * F * W := by linarith
      _ ≤ _ := by linarith [(by ring : (4 * Kx * H + 2 * Kx + Kf + Kn) * (F * W) = 4 * Kx * H * (F * W) + 2 * (Kx * F * W) + Kf * F * W + Kn * F * W)]

end Phi44Eps.Proofs.Lower
