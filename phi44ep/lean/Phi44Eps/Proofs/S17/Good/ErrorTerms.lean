module

public import Phi44Eps.Proofs.S17.Good.Inputs
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S17.Good.Errors
import Phi44Eps.Proofs.S17.Good.Scalars
import Phi44Eps.Proofs.S17.Sites.Near

/-!
# Lemma 17.4, Error terms at the length of the rate

Paper `paper/phi44eps.tex`, `l.junc.terms`, lines 7099–7131. The target is `errorTerms_of`. The noise term is the sum over the layers of Lemma 16.6, with (e.junc.sigma) and `layerGrad_le`, and the last layer (`noiseTerm_le`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace GoodRate

/-- **The noise term**, lines 7116–7131. -/
private theorem noiseTerm_le (C : ErrConsts) (hC : C.Pos) : ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (c₁ A Rmax T κ ρ r s R : ℝ) (J : JunctionConstants) (M : ObsModel) (h b : M.Fld) (x₀ : TorusSite M.N) (u : M.Fld → M.Fld),
    ErrCtx c₁ A C J M Rmax T κ ρ r s R b → 32 ≤ A → 32 * C.test ≤ A → 8 * (C.test + 2) * C.growth ≤ A → Measurable u → M.IsTestVector ρ (.ofReal R) h (M.testVector r s ρ R h u) →
      ENNReal.ofReal |M.noiseTerm ρ (.ofReal R) h κ (M.testVector r s ρ R h u) (M.slowGrad (.ofReal R) h κ b)| ≤
        .ofReal (K₁ * (errLog J M T κ R ^ 7 * (ρ / M.length (.ofReal T) κ) ^ (-(M.α / 10))) * (√(M.rateNormSq c₁ T R h κ x₀ b) / M.invMob (.ofReal T) κ)) *
          M.testSq R h x₀ (M.length (.ofReal T) κ) ρ s u ^ (1 / 2 : ℝ) := by
  obtain ⟨S, hS, HS⟩ := layer_sum_le
  have p1 := hC.noise
  have p2 := hC.test
  have p3 := hC.growth
  have p4 := hC.start
  have p5 := hC.hyp
  set K₁ := C.noise * (C.test * 3 * (S * ((1 + 2 * C.test) ^ 7 * Real.exp 1))) with hK₁
  set K₂ := √(2 * C.test * (Real.exp 1 * (C.hyp * C.growth * C.start))) with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨K₁ + K₂, by linarith, fun c₁ A Rmax T κ ρ r s R J M h b x₀ u cx hA1 hA2 hA3 hu hv => ?_⟩
  have hM := cx.adm
  have B := cx.basics
  have hδ := B.slope_pos
  have hmul {a x : ℝ} (ha : a ≤ A) (hx : 0 ≤ x) (hAx : A * x ≤ 1) : a * x ≤ 1 := (mul_le_mul_of_nonneg_right ha hx).trans hAx
  have hδ1 : J.slope ≤ 1 / 32 := by linarith [hmul hA1 hδ.le B.slope_le]
  obtain ⟨-, l2, l3, l4⟩ := cx.log_facts
  have ht1 := cx.one_le_t
  obtain ⟨i₀, hi₀, hi₀'⟩ := exists_layer cx.s₀_pos cx.le_ρ
  obtain ⟨-, H⟩ := cx.inputs.noise (.ofReal R) h (cx.base h) ρ cx.le_ρ ((ENNReal.ofReal_lt_ofReal_iff cx.R_pos).2 cx.ρ_lt) (by linarith [cx.R_le, cx.T_le, cx.ρ_lt]) κ cx.κ_pos _ hv
    (M.slow (.ofReal R) h κ b) (M.slowGrad (.ofReal R) h κ b) (slowPartForm M hM _ h (cx.base h).base κ cx.κ_pos b).1 i₀ (hi₀ i₀ le_rfl) (fun i k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) fun i hi => by
      have hr : 0 < layerLength ρ i := by linarith [hi₀ i (Finset.mem_Icc.1 hi).2, cx.s₀_pos]
      exact ⟨(sizeMeasurableSites M _ x₀).pow_const _, fun k => Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_obsSize hr.le _ _)) _⟩
  obtain ⟨i₁, hi₁, T3⟩ := (cx.inputs.test ρ r s R T κ h x₀ cx.le_ρ cx.ρ_le cx.r_le cx.s_le cx.R_le cx.T_le cx.ρ_lt cx.κ_pos cx.facts.le_length cx.len_le).2 fun s' hs' => by
    refine (cx.facts.cost_le s' hs').trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
    rw [← invMobAt_length hM cx.facts.le_T cx.κ_pos]
    exact invMobAt_mono hM cx.facts.le_T cx.κ_pos (by linarith [hs'.1, cx.s₀_pos]) hs'.2 le_rfl
  replace T3 := T3 u hu
  set P := M.testSq R h x₀ (M.length (.ofReal T) κ) ρ s u
  have grad (i : ℕ) (hi : i ≤ i₀) := cx.layerGrad_le (h := h) (x₀ := x₀) i (hi₀ i hi)
  have step2 := cx.lastLayer_le (h := h) (x₀ := x₀) hA3 (hi₀ i₀ le_rfl) hi₀' (T3 i₀ (hi₀ i₀ le_rfl)).2
  have hX0 : 0 ≤ √(M.rateNormSq c₁ T R h κ x₀ b) / M.invMob (.ofReal T) κ := div_nonneg (Real.sqrt_nonneg _) cx.a_pos.le
  set X := √(M.rateNormSq c₁ T R h κ x₀ b) / M.invMob (.ofReal T) κ
  set L := errLog J M T κ R
  set t := ρ / M.length (.ofReal T) κ
  have ht0 : 0 < t := by linarith
  have q0 : 0 ≤ t ^ (-(M.α / 8)) := Real.rpow_nonneg ht0.le _
  have q1 : 0 ≤ t ^ (-(M.α / 10)) := Real.rpow_nonneg ht0.le _
  -- the sum over the layers
  let g (i : ℕ) : ℝ := Real.exp (-(M.α * max ((i : ℝ) - i₁) 0 / 16)) * (Real.exp (i * J.slope) * (L + i) ^ 6)
  have hg (i : ℕ) : 0 ≤ g i := by positivity
  have hterm (i : ℕ) (hi : i ∈ Finset.Icc 1 i₀) : ENNReal.ofReal √(M.d ρ) *
      (M.layerSigmaSq ρ (.ofReal R) h κ (M.testVector r s ρ R h u) (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) i ^ (1 / 2 : ℝ) *
        M.weightedGradSq (layerLength ρ i) (.ofReal R) h (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) (M.slowGrad (.ofReal R) h κ b) ^ (1 / 2 : ℝ)) ≤
      .ofReal (C.test * 3 * t ^ (-(M.α / 8)) * X * g i) * P ^ (1 / 2 : ℝ) := by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    rw [← mul_assoc, NoiseLayer.ofReal_sqrt, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine (mul_le_mul' ((T3 i (hi₀ i h2)).1 h1) (grad i h2)).trans_eq ?_
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    simp only [g]
    ring
  have step1 : ENNReal.ofReal (C.noise * √(M.d ρ)) * ∑ i ∈ Finset.Icc 1 i₀, M.layerSigmaSq ρ (.ofReal R) h κ (M.testVector r s ρ R h u) (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) i ^ (1 / 2 : ℝ) *
      M.weightedGradSq (layerLength ρ i) (.ofReal R) h (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) (M.slowGrad (.ofReal R) h κ b) ^ (1 / 2 : ℝ) ≤
      .ofReal (K₁ * (L ^ 7 * t ^ (-(M.α / 10))) * X) * P ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_mul p1.le, mul_assoc, Finset.mul_sum]
    refine (mul_le_mul_right (Finset.sum_le_sum hterm) _).trans ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hg i; positivity, ← mul_assoc, ← ENNReal.ofReal_mul p1.le, ← Finset.mul_sum]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h4 := HS M.α J.slope L i₀ i₁ (alpha_mem hM).1 hδ.le hδ1 l4
    have h5 := sum_factor_le p2 (alpha_mem hM).1 hδ.le (hmul hA2 hδ.le B.slope_le) (hmul (by linarith) (mul_pos hδ (by linarith [B.one_le])).le B.slope_mul_le) l4 l3 ht1 l2 (Nat.cast_nonneg i₁) hi₁
    calc _ = C.noise * (C.test * 3) * X * (t ^ (-(M.α / 8)) * ∑ i ∈ Finset.Icc 1 i₀, g i) := by ring
      _ ≤ C.noise * (C.test * 3) * X * (t ^ (-(M.α / 8)) * (S * ((L + i₁) ^ 7 * Real.exp (i₁ * J.slope)))) := by gcongr
      _ = C.noise * (C.test * 3) * X * S * (t ^ (-(M.α / 8)) * ((L + i₁) ^ 7 * Real.exp (i₁ * J.slope))) := by ring
      _ ≤ C.noise * (C.test * 3) * X * S * ((1 + 2 * C.test) ^ 7 * Real.exp 1 * (L ^ 7 * t ^ (-(M.α / 10)))) := by gcongr
      _ = _ := by rw [hK₁]; ring
  refine H.trans ((add_le_add step1 step2).trans ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hL7 : 1 ≤ L ^ 7 := one_le_pow₀ l4
  calc _ = K₁ * (L ^ 7 * t ^ (-(M.α / 10))) * X + K₂ * (1 * t ^ (-(M.α / 10))) * X := by ring
    _ ≤ K₁ * (L ^ 7 * t ^ (-(M.α / 10))) * X + K₂ * (L ^ 7 * t ^ (-(M.α / 10))) * X := by gcongr
    _ = _ := by ring

/-- `|b|_κ = 0` only for `b = 0`. -/
private theorem eq_zero_of_rateNormSq {M : ObsModel} {c₁ T R κ : ℝ} {h b : M.Fld} {x₀ : TorusSite M.N} (h0 : M.rateNormSq c₁ T R h κ x₀ b ≤ 0) : b = 0 := by
  have h1 : starNormSq (c₁ / 8) R x₀ b ≤ 0 := (le_max_left _ _).trans h0
  funext x
  have h2 := (Finset.single_le_sum (f := fun x => Real.exp (2 * (c₁ / 8) * torusNorm (x - x₀) / R) * b x ^ 2) (fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Finset.mem_univ x)).trans h1
  have h3 : b x ^ 2 ≤ 0 := by
    by_contra h4
    exact absurd h2 (not_le.2 (mul_pos (Real.exp_pos _) (not_le.1 h4)))
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))

end GoodRate

open GoodRate

/-- **Lemma 17.4, Error terms at the length of the rate** (`Phi44Eps.ErrorTerms.Stmt`, `l.junc.terms`, line 7099). -/
theorem errorTerms_of (h : Phi44Eps.LowerJunction.Stmt) : Phi44Eps.ErrorTerms.Stmt := by
  intro K
  filter_upwards [exists_errInputs h K] with c₁ ⟨_, C, hC, HI⟩
  obtain ⟨K₁, hK₁, hnoise⟩ := noiseTerm_le C hC
  have hCt := hC.test
  have hCg := hC.growth
  set A := max 32 (max (32 * C.test) (8 * (C.test + 2) * C.growth)) with hA
  refine ⟨K₁ + 2 * √C.test, by positivity, ((basics K A).and HI).mono ?_⟩
  rintro J M Rmax ⟨B, I⟩ T κ hT hg ℓ ρ r s R hℓρ hρr hrs hsR hRT hρR h b x₀ hb u hu v
  have cx : ErrCtx c₁ A C J M Rmax T κ ρ r s R b := ⟨B, hC, I, hT, hg, good_facts B hg, hℓρ, hρr, hrs, hsR, hRT, hρR, hb⟩
  have hM := cx.adm
  obtain ⟨-, -, -, l4⟩ := cx.log_facts
  have ha := cx.a_pos
  have ht1 := cx.one_le_t
  have ht0 : 0 < ρ / ℓ := by linarith
  have e1 : (ℓ / ρ) ^ (M.α / 10) = (ρ / ℓ) ^ (-(M.α / 10)) := by rw [← inv_div, Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
  have q1 : 0 < (ρ / ℓ) ^ (-(M.α / 10)) := Real.rpow_pos_of_pos ht0 _
  change _ ≤ ENNReal.ofReal (_ * errLog J M T κ R ^ 7 * _ * _ / _) * _
  rw [e1]
  have hr : 0 ≤ M.rateNormSq c₁ T R h κ x₀ b := rateNormSq_nonneg
  rcases hr.eq_or_lt with hr0 | hr0
  · -- `b = 0`
    obtain rfl := eq_zero_of_rateNormSq hr0.symm.le
    obtain ⟨z1, z2⟩ := terms_zero (v := v) hM (show M.s₀ < ρ by linarith [cx.le_ρ, cx.s₀_pos]) (cx.base h).base cx.κ_pos
    rw [z1, z2]
    simp
  have hL7 : 1 ≤ errLog J M T κ R ^ 7 := one_le_pow₀ l4
  by_cases hfin : M.testSq R h x₀ ℓ ρ s u = ⊤
  · rw [hfin, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  obtain ⟨t1, t2⟩ := (I.test ρ r s R T κ h x₀ cx.le_ρ hρr hrs hsR hRT hT hρR cx.κ_pos cx.facts.le_length hℓρ).1 u hu
  have hv := t1 (lt_top_iff_ne_top.2 hfin)
  have h1 := hnoise c₁ A Rmax T κ ρ r s R J M h b x₀ u cx (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) hu hv
  have em : M.testSq R h x₀ ℓ ρ s u = .ofReal (M.testSq R h x₀ ℓ ρ s u).toReal := (ENNReal.ofReal_toReal hfin).symm
  have hm : 0 ≤ (M.testSq R h x₀ ℓ ρ s u).toReal := ENNReal.toReal_nonneg
  have h2 := cx.mobTerm_le (h := h) (x₀ := x₀) hm hv (by
    refine t2.trans_eq ?_
    rw [ENNReal.ofReal_mul (p := C.test * M.length (.ofReal T) κ ^ M.α) (by have := cx.len_pos; positivity)]
    exact congrArg _ em)
  set m := (M.testSq R h x₀ ℓ ρ s u).toReal
  have e2 : M.testSq R h x₀ ℓ ρ s u ^ (1 / 2 : ℝ) = .ofReal √m := by rw [em, ← NoiseLayer.ofReal_sqrt]
  rw [e2] at h1 ⊢
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine (add_le_add (ENNReal.ofReal_le_ofReal h2) h1).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set X := √(M.rateNormSq c₁ T R h κ x₀ b)
  calc _ = 2 * √C.test * (1 * (ρ / ℓ) ^ (-(M.α / 10)) * (√m * (X / M.invMob (.ofReal T) κ))) + K₁ * (errLog J M T κ R ^ 7 * (ρ / ℓ) ^ (-(M.α / 10))) * (X / M.invMob (.ofReal T) κ) * √m := by ring
    _ ≤ 2 * √C.test * (errLog J M T κ R ^ 7 * (ρ / ℓ) ^ (-(M.α / 10)) * (√m * (X / M.invMob (.ofReal T) κ))) +
        K₁ * (errLog J M T κ R ^ 7 * (ρ / ℓ) ^ (-(M.α / 10))) * (X / M.invMob (.ofReal T) κ) * √m := by gcongr
    _ = _ := by ring

end Phi44Eps.Proofs
