module

public import Phi44Eps.Proofs.S17.Lower.Near
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Noise.Bounds
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S17.Lower.Envelope
import Phi44Eps.Proofs.S17.Lower.Scalars
import Phi44Eps.Proofs.S17.Sites.Near
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The noise term for one pair

Paper `paper/phi44eps.tex`, Step 4, lines 7049–7073. If the claim (e.junc.lower) holds at all lengths in `[4s₀, s/e]`, then for a regular pair the noise term of the two-scale identity is at most `C D⁻¹ E[|u|²]^{1/2} ℬ`
(`noise_le`), where `D = 2^j 2^m Λ_s`. The sum over the layers uses `d_ρ^{1/2}σ_i ≤ C ℳ(u) t^{-α/8} e^{-α(i-i₁)₊/16}`, and the last layer uses that `s₀/ℓ'` is small.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower

variable {c₁ C₀ A Rmax T R κ κ' s D ℓ' ρ U : ℝ} {C : Consts} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N} {u : M.Fld → M.Fld} {N₁ N₂ N₃ m j : ℕ}

/-- The last layer. -/
private theorem exists_layer {s₀ ρ : ℝ} (h0 : 0 < s₀) (hρ : 4 * s₀ ≤ ρ) : ∃ i₀ : ℕ, (∀ i ≤ i₀, 4 * s₀ ≤ layerLength ρ i) ∧ layerLength ρ i₀ ≤ Real.exp 1 * (4 * s₀) := by
  have hρ0 : 0 < ρ := by linarith
  have hq : 1 ≤ ρ / (4 * s₀) := (one_le_div (by linarith)).2 hρ
  have hl := Real.log_nonneg hq
  have e (i : ℝ) : ρ * Real.exp (-i) = 4 * s₀ * Real.exp (Real.log (ρ / (4 * s₀)) - i) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith)]
    field_simp
  refine ⟨⌊Real.log (ρ / (4 * s₀))⌋₊, fun i hi => ?_, ?_⟩
  · rw [layerLength, e]
    have h1 : (i : ℝ) ≤ Real.log (ρ / (4 * s₀)) := (Nat.cast_le.2 hi).trans (Nat.floor_le hl)
    exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith))
  · rw [layerLength, e, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by linarith)
    linarith [Nat.lt_floor_add_one (Real.log (ρ / (4 * s₀)))]

/-- The factors of the last layer (lines 7066–7071), with `p = 𝒫^{1/32}`. -/
private theorem last_scalar {P Λ α Ct E KE r : ℝ} (hD : 2 ≤ D) (hP : D ^ N₃ ≤ P) (hN₃ : 64 ≤ N₃) (hN : 32 * (N₁ * Ct) ≤ N₃) (hΛ : 4 ≤ Λ) (hPΛ : 4 * Λ ^ 2 ≤ Real.log P)
    (hα : 3 / 2 ≤ α) (hKE : 0 ≤ KE) (hE0 : 0 ≤ E) (hE : E ≤ KE * P ^ (1 / 32 : ℝ)) (hr0 : 0 ≤ r) (hr : r ≤ Real.exp 1 / √P) :
    Real.exp (Λ / 2) * (D ^ N₁) ^ Ct * r ^ (α / 4) * E ≤ Real.exp 1 * KE * (D⁻¹) ^ 2 := by
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hP1 : 1 ≤ P := (one_le_pow₀ hD1).trans hP
  have hP0 : 0 < P := by linarith
  set p := P ^ (1 / 32 : ℝ) with hp
  have hDp (y : ℝ) (hy : 32 * y ≤ N₃) : D ^ y ≤ p := by
    calc D ^ y ≤ D ^ ((N₃ : ℝ) * (1 / 32)) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
      _ = (D ^ N₃) ^ (1 / 32 : ℝ) := by rw [Real.rpow_mul hD0.le, Real.rpow_natCast]
      _ ≤ p := Real.rpow_le_rpow (by positivity) hP (by norm_num)
  have hp0 : 0 < p := Real.rpow_pos_of_pos hP0 _
  have hp1 : 1 ≤ p := Real.one_le_rpow hP1 (by norm_num)
  have h1 : Real.exp (Λ / 2) ≤ p := by
    rw [hp, Real.rpow_def_of_pos hP0, Real.exp_le_exp]
    nlinarith
  have h2 : (D ^ N₁) ^ Ct ≤ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
    exact hDp _ hN
  have h3 : D ^ 2 ≤ p := by
    rw [← Real.rpow_natCast]
    refine hDp _ ?_
    have : (64 : ℝ) ≤ N₃ := by exact_mod_cast hN₃
    push_cast
    linarith
  have hsq : √P = p ^ 16 := by rw [Real.sqrt_eq_rpow, hp, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; norm_num
  have hexp : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have h4p : 4 ≤ p := by nlinarith
  have hb1 : Real.exp 1 / √P ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 hP0), hsq]
    exact hexp.trans (h4p.trans (le_self_pow₀ hp1 (by norm_num)))
  have hb0 : 0 < Real.exp 1 / √P := div_pos (Real.exp_pos _) (Real.sqrt_pos.2 hP0)
  have h4 : r ^ (α / 4) ≤ Real.exp 1 / p ^ 6 := by
    calc r ^ (α / 4) ≤ (Real.exp 1 / √P) ^ (α / 4) := Real.rpow_le_rpow hr0 hr (by linarith)
      _ ≤ (Real.exp 1 / √P) ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hb0 hb1 (by linarith)
      _ = Real.exp 1 ^ (3 / 8 : ℝ) / p ^ 6 := by
        rw [Real.div_rpow (Real.exp_pos _).le (Real.sqrt_nonneg _), hsq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
        norm_num
      _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc Real.exp 1 ^ (3 / 8 : ℝ) ≤ Real.exp 1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp zero_le_one) (by norm_num)
          _ = _ := Real.rpow_one _
  calc _ ≤ p * p * (Real.exp 1 / p ^ 6) * (KE * p) := by gcongr
    _ = Real.exp 1 * KE * (1 / p ^ 3) := by field_simp
    _ ≤ Real.exp 1 * KE * (D⁻¹) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_pow, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (h3.trans (le_self_pow₀ hp1 (by norm_num)))

/-- The factors of the sum over the layers (lines 7056–7063). -/
private theorem sum_scalar {S : ℝ} (hS : 0 < S) (HS : ∀ (α δ : ℝ) (i₀ i₁ : ℕ), 3 / 2 ≤ α → 0 ≤ δ → δ ≤ 1 / 32 →
      ∑ i ∈ Finset.Icc 1 i₀, Real.exp (-(α * max ((i : ℝ) - i₁) 0 / 16)) * (Real.exp (i * δ) * (1 + i) ^ 6) ≤ S * (1 + i₁) ^ 7 * Real.exp (i₁ * δ))
    {α δ Λ Ct : ℝ} (i₀ i₁ : ℕ) (hD : 2 ≤ D) (hN₁ : 96 ≤ N₁) (hα : 3 / 2 ≤ α) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 32) (hCt : 0 < Ct) (hδN : N₁ * Ct * δ ≤ 1) (hδΛ : δ * Λ ≤ 1) (hΛ : Λ ≤ D)
    (hi : (i₁ : ℝ) ≤ Ct * (Λ + Real.log (D ^ N₁))) :
    ∑ i ∈ Finset.Icc 1 i₀, (D ^ N₁) ^ (-(α / 8)) * Real.exp (-(α * max ((i : ℝ) - i₁) 0 / 16)) * ((D * (1 + i)) ^ 6 * (Real.exp (i * δ) * D)) ≤
      S * (1 + Ct * (1 + N₁)) ^ 7 * Real.exp Ct * D⁻¹ := by
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hlog : Real.log D ≤ D := (Real.log_le_sub_one_of_pos hD0).trans (by linarith)
  have hlog0 : 0 ≤ Real.log D := Real.log_nonneg hD1
  rw [Real.log_pow] at hi
  have hn0 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  have h1 : (D ^ N₁) ^ (-(α / 8)) ≤ (D ^ 18)⁻¹ := by
    calc (D ^ N₁) ^ (-(α / 8)) ≤ (D ^ N₁) ^ (-(3 / 16) : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hD1) (by linarith)
      _ ≤ (D ^ 96) ^ (-(3 / 16) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ hD1 hN₁) (by norm_num)
      _ = (D ^ 18)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le, ← Real.rpow_natCast, ← Real.rpow_neg hD0.le]
        norm_num
  have h2 : (1 + (i₁ : ℝ)) ≤ (1 + Ct * (1 + N₁)) * D := by
    calc (1 + (i₁ : ℝ)) ≤ 1 + Ct * (Λ + N₁ * Real.log D) := by linarith
      _ ≤ D + Ct * (D + N₁ * D) := by gcongr
      _ = _ := by ring
  have h3 : Real.exp (i₁ * δ) ≤ Real.exp Ct * D := by
    calc Real.exp (i₁ * δ) ≤ Real.exp (Ct + Real.log D) := by
          refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hi hδ).trans ?_)
          nlinarith [mul_le_mul_of_nonneg_left hδΛ hCt.le, mul_le_mul_of_nonneg_right hδN hlog0]
      _ = _ := by rw [Real.exp_add, Real.exp_log hD0]
  calc _ = (D ^ N₁) ^ (-(α / 8)) * D ^ 7 * ∑ i ∈ Finset.Icc 1 i₀, Real.exp (-(α * max ((i : ℝ) - i₁) 0 / 16)) * (Real.exp (i * δ) * (1 + i) ^ 6) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (D ^ 18)⁻¹ * D ^ 7 * (S * (1 + i₁) ^ 7 * Real.exp (i₁ * δ)) := by
        gcongr
        exact HS α δ i₀ i₁ hα hδ hδ1
    _ ≤ (D ^ 18)⁻¹ * D ^ 7 * (S * ((1 + Ct * (1 + N₁)) * D) ^ 7 * (Real.exp Ct * D)) := by gcongr
    _ = S * (1 + Ct * (1 + N₁)) ^ 7 * Real.exp Ct * (D ^ 3)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ hD0 (le_self_pow₀ hD1 (by norm_num))) (by positivity)

/-- The numbers `N₁`, `N₂`, `N₃` and `A` are large. -/
structure Big (C : Consts) (A : ℝ) (N₁ N₂ N₃ : ℕ) : Prop where
  A_ge : 32 ≤ A
  growth : 32 * C.growth ≤ A
  N₂_le : N₂ ≤ A
  test_le : N₁ * C.test ≤ A
  N₁_ge : 96 ≤ N₁
  N₃_ge : 64 ≤ N₃
  N₃_test : 32 * (N₁ * C.test) ≤ N₃

/-- A regular pair with its function `u`, its lengths and its rate `κ'`. -/
structure PairCtx (c₁ C₀ A : ℝ) (C : Consts) (J : JunctionConstants) (M : ObsModel) (Rmax T R κ : ℝ) (h b : M.Fld) (x₀ : TorusSite M.N) (N₁ N₂ N₃ : ℕ) (κ' s D ℓ' ρ U : ℝ) (m j : ℕ) (u : M.Fld → M.Fld) : Prop where
  cx : Ctx c₁ C₀ A C J M Rmax T R κ b
  hs : 4 * M.s₀ ≤ s
  hsR : s ≤ R
  hD : 2 ≤ D
  hDL : logScale J M T R κ s ≤ D
  hDP : D ^ N₃ ≤ sbar M T κ s / (4 * M.s₀)
  hPΛ : 4 * J.Λ ^ 2 ≤ Real.log (sbar M T κ s / (4 * M.s₀))
  hu : PairFn M R h x₀ s m j U u
  sc : Scale N₁ N₂ M T κ s D ℓ' ρ
  hκκ : κ ≤ κ'
  hlen : M.length (.ofReal T) κ' = ℓ'
  hinv : M.invMob (.ofReal T) κ' = M.invMobAt (.ofReal T) ℓ'
  hT : M.testSq R h x₀ ℓ' ρ s u ≤ .ofReal (2 * U)
  hv : M.IsTestVector ρ (.ofReal R) h (M.testVector s s ρ R h u)

theorem Ctx.mul_slope_le (cx : Ctx c₁ C₀ A C J M Rmax T R κ b) {a : ℝ} (ha : a ≤ A) : a * J.slope ≤ 1 := (mul_le_mul_of_nonneg_right ha cx.slope_pos.le).trans cx.slope_le

namespace PairCtx

variable (pc : PairCtx c₁ C₀ A C J M Rmax T R κ h b x₀ N₁ N₂ N₃ κ' s D ℓ' ρ U m j u)

include pc

theorem one_le_D : 1 ≤ D := one_le_two.trans pc.hD

theorem len_pos : 0 < ℓ' := by linarith [pc.sc.le_len, pc.cx.s₀_pos]

theorem len_le : ℓ' ≤ ρ := by
  rw [pc.sc.ρ_eq]
  exact le_mul_of_one_le_left pc.len_pos.le (one_le_pow₀ pc.one_le_D)

theorem le_ρ : 4 * M.s₀ ≤ ρ := pc.sc.le_len.trans pc.len_le

theorem ρ_pos : 0 < ρ := pc.len_pos.trans_le pc.len_le

theorem ρ_lt : ρ < R := pc.sc.ρ_lt.trans_le pc.hsR

theorem ratio_eq : ρ / ℓ' = D ^ N₁ := by rw [pc.sc.ρ_eq, mul_div_cancel_right₀ _ pc.len_pos.ne']

theorem rate_pos : 0 < κ' := pc.cx.κ_pos.trans_le pc.hκκ

/-- (e.junc.sigma) and (e.junc.theta) for the pair. -/
theorem test : ∃ i₁ : ℕ, i₁ ≤ C.test * (J.Λ + Real.log (D ^ N₁)) ∧ ∀ i : ℕ, 4 * M.s₀ ≤ layerLength ρ i →
    (1 ≤ i → (.ofReal (M.d ρ) * M.layerSigmaSq ρ (.ofReal R) h κ' (M.testVector s s ρ R h u) (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) i) ^ (1 / 2 : ℝ) ≤
      .ofReal (C.test * (D ^ N₁) ^ (-(M.α / 8)) * Real.exp (-(M.α * max ((i : ℝ) - i₁) 0 / 16))) * .ofReal (√2 * √U)) ∧
    .ofReal (M.d ρ) * M.layerVarMean ρ (.ofReal R) h κ' (M.testVector s s ρ R h u) (fun _ => 1) i ≤
      .ofReal (C.test * (Real.exp (J.Λ / 2) * (D ^ N₁) ^ C.test * (layerLength ρ i / ℓ') ^ (M.α / 4))) * .ofReal (2 * U) := by
  have cx := pc.cx
  have p2 := cx.cpos.test
  obtain ⟨-, T2⟩ := cx.inputs.test ρ s s R T κ' h x₀ pc.le_ρ pc.sc.ρ_lt.le le_rfl pc.hsR cx.R_le cx.T_le pc.ρ_lt pc.rate_pos (by rw [pc.hlen]; exact pc.sc.le_len) (by rw [pc.hlen]; exact pc.len_le)
  rw [pc.hlen] at T2
  obtain ⟨i₁, hi₁, T3⟩ := T2 fun s' hs' => by
    refine (cx.hyp.cost_le s' ⟨hs'.1, hs'.2.trans (le_min pc.sc.len_le (pc.sc.len_le_sbar.trans (Ctx.sbar_le pc.hsR)))⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pc.hinv]
    exact mul_le_mul_of_nonneg_left (invMobAt_mono cx.adm cx.le_T cx.κ_pos (by linarith [hs'.1, cx.s₀_pos]) hs'.2 pc.sc.len_le) (Real.exp_pos _).le
  rw [pc.ratio_eq] at hi₁ T3
  have hmsq : M.testSq R h x₀ ℓ' ρ s u ^ (1 / 2 : ℝ) ≤ .ofReal (√2 * √U) := by
    rw [← Real.sqrt_mul zero_le_two, NoiseLayer.ofReal_sqrt]
    exact ENNReal.rpow_le_rpow pc.hT (by norm_num)
  refine ⟨i₁, hi₁, fun i hi => ⟨fun i1 => ((T3 u pc.hu.measurable i hi).1 i1).trans (mul_le_mul_right hmsq _), (T3 u pc.hu.measurable i hi).2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) pc.hT)⟩⟩
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) p2.le

/-- The claim at a shorter length `r = e^{-i}ρ`, in terms of the length `s` (line 7056). -/
theorem gradSq_le (hN₂ : N₂ * J.slope ≤ 1) (i : ℕ) (hi : 4 * M.s₀ ≤ layerLength ρ i) (hcl : Claim c₁ J M T R h κ x₀ b (layerLength ρ i)) :
    gradSq M R h κ x₀ b (layerLength ρ i) ^ (1 / 2 : ℝ) ≤ .ofReal ((N₂ + 2) ^ 6 * ((D * (1 + i)) ^ 6 * (Real.exp (i * J.slope) * D)) * √(bSq c₁ J M T R h κ x₀ b s)) := by
  obtain ⟨cx, hs, hsR, hD, hDL, -, -, -, sc, -⟩ := id pc
  have hℓρ := pc.len_le
  have hD0 : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have h0 := cx.s₀_pos
  have hℓ0 : 0 < ℓ' := by linarith [sc.le_len]
  have hρ0 : 0 < ρ := by linarith
  have hr : layerLength ρ i ≤ s := by
    refine le_trans ?_ sc.ρ_lt.le
    rw [layerLength]
    exact mul_le_of_le_one_right hρ0.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg _)))
  have hB := cx.bSq_nonneg (h := h) (x₀ := x₀) hs
  have p1 := cx.sbar_pos hs
  have p2 := cx.sbar_pos hi
  have hlog : Real.log D ≤ D := (Real.log_le_sub_one_of_pos hD0).trans (by linarith)
  have hlog0 : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ N₂ := Nat.cast_nonneg _
  -- the ratio of the lengths
  have hq : sbar M T κ s / sbar M T κ (layerLength ρ i) ≤ Real.exp i * D ^ N₂ := by
    rw [div_le_iff₀ p2]
    have h1 : ℓ' ≤ Real.exp i * sbar M T κ (layerLength ρ i) := by
      rw [sbar, mul_min_of_nonneg _ _ (Real.exp_pos _).le]
      refine le_min ?_ (sc.len_le.trans (le_mul_of_one_le_left cx.len_pos.le (Real.one_le_exp hi0)))
      rw [layerLength, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      exact hℓρ
    calc _ ≤ D ^ N₂ * ℓ' := sc.ratio
      _ ≤ D ^ N₂ * (Real.exp i * sbar M T κ (layerLength ρ i)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hq0 : 0 < sbar M T κ s / sbar M T κ (layerLength ρ i) := div_pos p1 p2
  -- the logarithm
  have hL : logScale J M T R κ (layerLength ρ i) ≤ (N₂ + 2) * (D * (1 + i)) := by
    have e : R / sbar M T κ (layerLength ρ i) = R / sbar M T κ s * (sbar M T κ s / sbar M T κ (layerLength ρ i)) := by field_simp
    have h2 : Real.log (sbar M T κ s / sbar M T κ (layerLength ρ i)) ≤ i + N₂ * Real.log D := by
      refine (Real.log_le_log hq0 hq).trans_eq ?_
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
    rw [logScale, e, Real.log_mul (div_pos cx.R_pos p1).ne' hq0.ne', ← add_assoc]
    calc _ ≤ D + (i + N₂ * Real.log D) := add_le_add hDL h2
      _ ≤ D + (i * D + N₂ * D) := by
        have := le_mul_of_one_le_right hi0 hD1
        gcongr
      _ ≤ _ := by
        have h3 : 0 ≤ i * D := by positivity
        have h4 : 0 ≤ N₂ * (i * D) := by positivity
        linarith [h3, h4, (by ring : (N₂ + 2 : ℝ) * (D * (1 + i)) = N₂ * D + N₂ * (i * D) + 2 * D + 2 * (i * D))]
  have hL0 : 0 ≤ logScale J M T R κ (layerLength ρ i) := (sq_nonneg _).trans (cx.Λ_sq_le hi (hr.trans hsR))
  -- the size of `ℬ`
  have hb : √(bSq c₁ J M T R h κ x₀ b (layerLength ρ i)) ≤ Real.exp (i * J.slope) * D * √(bSq c₁ J M T R h κ x₀ b s) := by
    set q := (Real.exp i * D ^ N₂) ^ J.slope with hqd
    have hbase : 1 ≤ Real.exp i * D ^ N₂ := one_le_mul_of_one_le_of_one_le (Real.one_le_exp hi0) (one_le_pow₀ hD1)
    have hq1 : 1 ≤ q := Real.one_le_rpow hbase cx.slope_pos.le
    have h5 : bSq c₁ J M T R h κ x₀ b (layerLength ρ i) ≤ q ^ 2 * bSq c₁ J M T R h κ x₀ b s := by
      refine (cx.bSq_le hi hr).trans (mul_le_mul_of_nonneg_right ?_ hB)
      exact (Real.rpow_le_rpow hq0.le hq cx.slope_pos.le).trans (le_self_pow₀ hq1 two_ne_zero)
    have h6 : q ≤ Real.exp (i * J.slope) * D := by
      rw [hqd, Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
      exact (Real.rpow_le_rpow_of_exponent_le hD1 hN₂).trans_eq (Real.rpow_one _)
    calc _ ≤ √(q ^ 2 * bSq c₁ J M T R h κ x₀ b s) := Real.sqrt_le_sqrt h5
      _ = q * √(bSq c₁ J M T R h κ x₀ b s) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)
  refine (ENNReal.rpow_le_rpow hcl (by norm_num)).trans ?_
  rw [← NoiseLayer.ofReal_sqrt]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : √(logScale J M T R κ (layerLength ρ i) ^ 12 * bSq c₁ J M T R h κ x₀ b (layerLength ρ i)) = logScale J M T R κ (layerLength ρ i) ^ 6 * √(bSq c₁ J M T R h κ x₀ b (layerLength ρ i)) := by
    rw [Real.sqrt_mul (by positivity), show logScale J M T R κ (layerLength ρ i) ^ 12 = (logScale J M T R κ (layerLength ρ i) ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [e2]
  calc _ ≤ ((N₂ + 2) * (D * (1 + i))) ^ 6 * (Real.exp (i * J.slope) * D * √(bSq c₁ J M T R h κ x₀ b s)) := mul_le_mul (pow_le_pow_left₀ hL0 hL 6) hb (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

/-- The layer `i` of the sum in (e.junc.noise). -/
private theorem layer_le (hN₂ : N₂ * J.slope ≤ 1) (hcl : ∀ s', 4 * M.s₀ ≤ s' → s' ≤ s / Real.exp 1 → Claim c₁ J M T R h κ x₀ b s') {G : ℝ} (hG : 0 ≤ G) {i : ℕ} (i1 : 1 ≤ i) (hr4 : 4 * M.s₀ ≤ layerLength ρ i)
    (hσ : (.ofReal (M.d ρ) * M.layerSigmaSq ρ (.ofReal R) h κ' (M.testVector s s ρ R h u) (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) i) ^ (1 / 2 : ℝ) ≤ .ofReal G * .ofReal (√2 * √U)) :
    ENNReal.ofReal √(M.d ρ) * (M.layerSigmaSq ρ (.ofReal R) h κ' (M.testVector s s ρ R h u) (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) i ^ (1 / 2 : ℝ) *
        M.weightedGradSq (layerLength ρ i) (.ofReal R) h (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) (M.slowGrad (.ofReal R) h κ b) ^ (1 / 2 : ℝ)) ≤
      .ofReal (G * (√2 * √U) * ((N₂ + 2) ^ 6 * ((D * (1 + i)) ^ 6 * (Real.exp (i * J.slope) * D)) * √(bSq c₁ J M T R h κ x₀ b s))) := by
  have hle : layerLength ρ i ≤ s / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1), layerLength, mul_assoc, ← Real.exp_add]
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast i1
    exact (mul_le_of_le_one_right pc.ρ_pos.le (Real.exp_le_one_iff.2 (by linarith))).trans pc.sc.ρ_lt.le
  have h2 := pc.gradSq_le hN₂ i hr4 (hcl _ hr4 hle)
  rw [← mul_assoc, NoiseLayer.ofReal_sqrt, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hG]
  exact mul_le_mul' hσ h2

/-- The last layer in (e.junc.noise). -/
private theorem lastLayer_le (hB : Big C A N₁ N₂ N₃) {i₀ : ℕ} (hr4 : 4 * M.s₀ ≤ layerLength ρ i₀) (hi₀ : layerLength ρ i₀ ≤ Real.exp 1 * (4 * M.s₀))
    (h1 : .ofReal (M.d ρ) * M.layerVarMean ρ (.ofReal R) h κ' (M.testVector s s ρ R h u) (fun _ => 1) i₀ ≤
      .ofReal (C.test * (Real.exp (J.Λ / 2) * (D ^ N₁) ^ C.test * (layerLength ρ i₀ / ℓ') ^ (M.α / 4))) * .ofReal (2 * U)) :
    (ENNReal.ofReal (2 * M.d ρ) * M.layerVarMean ρ (.ofReal R) h κ' (M.testVector s s ρ R h u) (fun _ => 1) i₀ * .ofReal (slowEnergy M R h κ b)) ^ (1 / 2 : ℝ) ≤
      .ofReal (√(4 * C.test * (Real.exp 1 * (C₀ * C.growth * C.start))) * D⁻¹ * (√U * √(bSq c₁ J M T R h κ x₀ b s))) := by
  have cx := pc.cx
  have h0 := cx.s₀_pos
  have p2 := cx.cpos.test
  have p3 := cx.cpos.growth
  have p4 := cx.cpos.start
  have p5 : 0 < C₀ := by linarith [cx.one_le_C₀]
  have hD1 := pc.one_le_D
  have hℓ0 := pc.len_pos
  have hU := pc.hu.U_nonneg
  have hBn := cx.bSq_nonneg (h := h) (x₀ := x₀) pc.hs
  have hE0 : 0 ≤ envAt J M T κ s := zero_le_one.trans (cx.one_le_env pc.hs)
  have hr0 : 0 ≤ layerLength ρ i₀ := by linarith
  set θ := Real.exp (J.Λ / 2) * (D ^ N₁) ^ C.test * (layerLength ρ i₀ / ℓ') ^ (M.α / 4) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have h2 : θ * envAt J M T κ s ≤ Real.exp 1 * (C₀ * C.growth * C.start) * (D⁻¹) ^ 2 := by
    refine last_scalar pc.hD pc.hDP hB.N₃_ge hB.N₃_test (by linarith [cx.Λ_ge, hB.A_ge]) pc.hPΛ (alpha_mem cx.adm).1 (by positivity) hE0 (cx.env_le_rpow hB.growth (by linarith [hB.A_ge]) pc.hs pc.hsR) (div_nonneg hr0 hℓ0.le) ?_
    have hsq0 : 0 < √(sbar M T κ s / (4 * M.s₀)) := Real.sqrt_pos.2 (div_pos (cx.sbar_pos pc.hs) (by linarith))
    rw [div_le_div_iff₀ hℓ0 hsq0]
    have h3 := (le_div_iff₀ (by linarith : 0 < 4 * M.s₀)).1 pc.sc.sqrt_le
    calc _ ≤ Real.exp 1 * (4 * M.s₀) * √(sbar M T κ s / (4 * M.s₀)) := mul_le_mul_of_nonneg_right hi₀ hsq0.le
      _ = Real.exp 1 * (√(sbar M T κ s / (4 * M.s₀)) * (4 * M.s₀)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  clear_value θ
  have h4 : ENNReal.ofReal (2 * M.d ρ) * M.layerVarMean ρ (.ofReal R) h κ' (M.testVector s s ρ R h u) (fun _ => 1) i₀ * .ofReal (slowEnergy M R h κ b) ≤
      .ofReal ((√(4 * C.test * (Real.exp 1 * (C₀ * C.growth * C.start))) * D⁻¹ * (√U * √(bSq c₁ J M T R h κ x₀ b s))) ^ 2) := by
    rw [ENNReal.ofReal_mul zero_le_two, mul_assoc (ENNReal.ofReal 2)]
    calc _ ≤ ENNReal.ofReal 2 * (.ofReal (C.test * θ) * .ofReal (2 * U)) * .ofReal (envAt J M T κ s * bSq c₁ J M T R h κ x₀ b s) :=
          mul_le_mul' (mul_le_mul_right h1 _) (ENNReal.ofReal_le_ofReal (cx.slowEnergy_le pc.hs))
      _ = .ofReal (4 * C.test * (θ * envAt J M T κ s) * (U * bSq c₁ J M T R h κ x₀ b s)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hBn, Real.sq_sqrt (by positivity)]
          calc _ ≤ 4 * C.test * (Real.exp 1 * (C₀ * C.growth * C.start) * (D⁻¹) ^ 2) * (U * bSq c₁ J M T R h κ x₀ b s) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
            _ = _ := by ring
  refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans_eq ?_
  rw [← NoiseLayer.ofReal_sqrt, Real.sqrt_sq (by positivity)]

end PairCtx

/-- **The noise term for one pair** (lines 7049–7073). -/
theorem noise_le (C : Consts) (hC : C.Pos) (C₀ : ℝ) (N₁ N₂ N₃ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c₁ A Rmax T R κ κ' s D ℓ' ρ U : ℝ) (J : JunctionConstants) (M : ObsModel) (h b : M.Fld) (x₀ : TorusSite M.N) (u : M.Fld → M.Fld) (m j : ℕ),
      Big C A N₁ N₂ N₃ → PairCtx c₁ C₀ A C J M Rmax T R κ h b x₀ N₁ N₂ N₃ κ' s D ℓ' ρ U m j u → (∀ s', 4 * M.s₀ ≤ s' → s' ≤ s / Real.exp 1 → Claim c₁ J M T R h κ x₀ b s') →
      ENNReal.ofReal |M.noiseTerm ρ (.ofReal R) h κ' (M.testVector s s ρ R h u) (M.slowGrad (.ofReal R) h κ b)| ≤ ENNReal.ofReal (K * D⁻¹ * (√U * √(bSq c₁ J M T R h κ x₀ b s))) := by
  obtain ⟨S, hS, HS⟩ := layer_sum_le
  have p1 := hC.noise
  have p2 := hC.test
  set K₁ := C.noise * (C.test * √2 * (N₂ + 2) ^ 6 * (S * (1 + C.test * (1 + N₁)) ^ 7 * Real.exp C.test)) with hK₁
  set K₂ := √(4 * C.test * (Real.exp 1 * (C₀ * C.growth * C.start)))
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := Real.sqrt_nonneg _
  refine ⟨K₁ + K₂, by linarith, fun c₁ A Rmax T R κ κ' s D ℓ' ρ U J M h b x₀ u m j hB pc hcl => ?_⟩
  have cx := pc.cx
  have hM := cx.adm
  have hD0 : 0 < D := by linarith [pc.hD]
  have hR0 := cx.R_pos
  have hδ := cx.slope_pos
  have hδ1 : J.slope ≤ 1 / 32 := by linarith [cx.mul_slope_le hB.A_ge]
  have hL := FastPart.isLongBase hM cx.le_R h
  set B := √(bSq c₁ J M T R h κ x₀ b s)
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  obtain ⟨i₀, hi₀, hi₀'⟩ := exists_layer cx.s₀_pos pc.le_ρ
  obtain ⟨-, H⟩ := cx.inputs.noise (.ofReal R) h hL ρ pc.le_ρ ((ENNReal.ofReal_lt_ofReal_iff hR0).2 pc.ρ_lt) (by linarith [cx.R_le, cx.T_le, pc.ρ_lt]) κ' pc.rate_pos _ pc.hv (M.slow (.ofReal R) h κ b) (M.slowGrad (.ofReal R) h κ b)
    (slowPartForm M hM _ h hL.base κ cx.κ_pos b).1 i₀ (hi₀ i₀ le_rfl) (fun i k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) fun i hi => by
      have hr : 0 < layerLength ρ i := by linarith [hi₀ i (Finset.mem_Icc.1 hi).2, cx.s₀_pos]
      exact ⟨(sizeMeasurableSites M _ x₀).pow_const _, fun k => Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_obsSize hr.le _ _)) _⟩
  obtain ⟨i₁, hi₁, T3⟩ := pc.test
  have hΛD : J.Λ ≤ D := (cx.Λ_le (by linarith [hB.A_ge]) pc.hs pc.hsR).trans pc.hDL
  -- the sum over the layers
  have step1 : ENNReal.ofReal (C.noise * √(M.d ρ)) * ∑ i ∈ Finset.Icc 1 i₀, M.layerSigmaSq ρ (.ofReal R) h κ' (M.testVector s s ρ R h u) (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) i ^ (1 / 2 : ℝ) *
      M.weightedGradSq (layerLength ρ i) (.ofReal R) h (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) (M.slowGrad (.ofReal R) h κ b) ^ (1 / 2 : ℝ) ≤ .ofReal (K₁ * D⁻¹ * (√U * B)) := by
    have hterm (i : ℕ) (hi : i ∈ Finset.Icc 1 i₀) := pc.layer_le (cx.mul_slope_le hB.N₂_le) hcl (G := C.test * (D ^ N₁) ^ (-(M.α / 8)) * Real.exp (-(M.α * max ((i : ℝ) - i₁) 0 / 16))) (by positivity) (Finset.mem_Icc.1 hi).1
      (hi₀ i (Finset.mem_Icc.1 hi).2) ((T3 i (hi₀ i (Finset.mem_Icc.1 hi).2)).1 (Finset.mem_Icc.1 hi).1)
    rw [ENNReal.ofReal_mul p1.le, mul_assoc, Finset.mul_sum]
    refine (mul_le_mul_right (Finset.sum_le_sum hterm) _).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← ENNReal.ofReal_mul p1.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := sum_scalar hS HS i₀ i₁ pc.hD hB.N₁_ge (alpha_mem hM).1 hδ.le hδ1 p2 (cx.mul_slope_le hB.test_le) cx.slope_mul_le hΛD hi₁
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C.noise * (C.test * √2 * (N₂ + 2) ^ 6 * (√U * B)))
    refine le_trans (le_of_eq ?_) (h5.trans_eq ?_)
    · rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [hK₁]
      ring
  have step2 := pc.lastLayer_le hB (hi₀ i₀ le_rfl) hi₀' (T3 i₀ (hi₀ i₀ le_rfl)).2
  refine H.trans ((add_le_add step1 step2).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Phi44Eps.Proofs.Lower
