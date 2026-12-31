module

public import Phi44Eps.Proofs.S17.Sharp.Crude
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Sharp.Identity
import Phi44Eps.Proofs.S17.Sharp.MainTerm
import Phi44Eps.Proofs.S17.Sharp.Response
import Phi44Eps.Proofs.S17.Sharp.Schur
import Phi44Eps.Proofs.S17.Sharp.Weights
import Phi44Eps.Proofs.S17.Sites.Near

/-!
# The visible flux at long lengths

Paper `paper/phi44eps.tex`, Step 3 of the proof of Proposition 17.6, lines 7234–7262. For `s ≥ Λ³⁰ ℓ`, `t = (s/ℓ)^{1/30}` and `𝒲_s[u] < ∞` the pairing of `u(h_s)` with
`K_s^{1/2}(E[J_b | h_s] - b/a)` is at most `Λ^C t^{-α/20} (|b̂|_*/a) 𝒲_s[u]^{1/2}` (`exists_flux_le`).
-/

public section

open MeasureTheory Real
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Sharp

/-- The powers of `t` in the main term, for `ρ = tℓ`, `s = t³⁰ℓ`, `r² ≥ t³⁰ℓ²/2`. -/
private theorem scalar_main {α ℓ s t ρ r a κ D Λ E m : ℝ} (hα : α ∈ Set.Icc (3 / 2 : ℝ) (8 / 5)) (hℓ : 0 < ℓ) (hS : Short α ℓ s t ρ) (hκ : 0 < κ) (ha : 0 < a) (hinv : a⁻¹ = κ * ℓ ^ α) (hD : 1 ≤ D) (hDΛ : D ≤ Λ) (hΛ : 100 ≤ Λ) (hΛt : Λ ≤ t)
    (hr : t ^ 30 * ℓ ^ 2 / 2 ≤ r ^ 2) (hm : |m - ℓ ^ α| ≤ Λ ^ E * t ^ (-(α / 20)) * ℓ ^ α) :
    κ * (3 * D ^ 3 * ρ ^ α * (((ρ / s) ^ ((3 - α) / 2)) ^ (1 / 6 : ℝ) + ρ ^ 2 / (r ^ 2 - ρ ^ 2)) + |m - ℓ ^ α| + D * ℓ ^ α * (ρ ^ 2 / (r ^ 2 - ρ ^ 2))) ≤ (Λ ^ 4 + Λ ^ E) * (t ^ (-(α / 20)) / a) := by
  obtain ⟨hα1, hα2⟩ := hα
  have ht : 100 ≤ t := hΛ.trans hΛt
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hρ : ρ = t * ℓ := hS.ρ_eq
  have hℓα : 0 < ℓ ^ α := rpow_pos_of_pos hℓ α
  have hκℓ : κ * ℓ ^ α = 1 / a := by rw [← hinv, one_div]
  have hΛ0 : 0 < Λ := by linarith
  -- the ratio of the lengths
  have h28 : (4 : ℝ) ≤ t ^ 28 := (by norm_num : (4 : ℝ) ≤ 100).trans (ht.trans (le_self_pow₀ ht1 (by norm_num)))
  have hgap : t ^ 30 * ℓ ^ 2 / 4 ≤ r ^ 2 - ρ ^ 2 := by
    have : ρ ^ 2 ≤ t ^ 30 * ℓ ^ 2 / 4 := by
      calc ρ ^ 2 = t ^ 2 * ℓ ^ 2 := by rw [hρ, mul_pow]
        _ ≤ t ^ 2 * ℓ ^ 2 * (t ^ 28 / 4) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ = _ := by ring
    linarith
  have hq : ρ ^ 2 / (r ^ 2 - ρ ^ 2) ≤ 4 * t ^ (-28 : ℝ) := by
    have h1 : 0 < t ^ 30 * ℓ ^ 2 / 4 := by positivity
    calc _ ≤ ρ ^ 2 / (t ^ 30 * ℓ ^ 2 / 4) := div_le_div_of_nonneg_left (sq_nonneg _) h1 hgap
      _ = 4 * (t ^ 28)⁻¹ := by rw [hρ]; field_simp
      _ = _ := by
          rw [rpow_neg ht0.le, show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hq0 : 0 ≤ ρ ^ 2 / (r ^ 2 - ρ ^ 2) := div_nonneg (sq_nonneg _) ((by positivity : 0 ≤ t ^ 30 * ℓ ^ 2 / 4).trans hgap)
  have hp : ((ρ / s) ^ ((3 - α) / 2)) ^ (1 / 6 : ℝ) = t ^ (-(29 * (3 - α) / 12)) := by
    rw [hS.ratio', ← rpow_mul ht0.le, ← rpow_mul ht0.le]
    congr 1
    ring
  have hρα : κ * ρ ^ α = t ^ α * (1 / a) := by
    rw [hρ, mul_rpow ht0.le hℓ.le, ← hκℓ]
    ring
  set P := t ^ (-(α / 20)) with hP
  have hP0 : 0 < P := rpow_pos_of_pos ht0 _
  have b1 : t ^ α * t ^ (-(29 * (3 - α) / 12)) ≤ P := by
    rw [← rpow_add ht0]
    exact rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have b2 : t ^ α * t ^ (-28 : ℝ) ≤ P := by
    rw [← rpow_add ht0]
    exact rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have b3 : t ^ (-28 : ℝ) ≤ P := rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hta : 0 < t ^ α := rpow_pos_of_pos ht0 _
  have hΛE : 0 < Λ ^ E := rpow_pos_of_pos hΛ0 _
  have ha' : 0 < 1 / a := by positivity
  have c1 : κ * (3 * D ^ 3 * ρ ^ α * (((ρ / s) ^ ((3 - α) / 2)) ^ (1 / 6 : ℝ) + ρ ^ 2 / (r ^ 2 - ρ ^ 2))) ≤ 15 * Λ ^ 3 * (P * (1 / a)) := by
    rw [hp]
    calc _ = 3 * D ^ 3 * (κ * ρ ^ α) * (t ^ (-(29 * (3 - α) / 12)) + ρ ^ 2 / (r ^ 2 - ρ ^ 2)) := by ring
      _ = 3 * D ^ 3 * (1 / a) * (t ^ α * t ^ (-(29 * (3 - α) / 12)) + t ^ α * (ρ ^ 2 / (r ^ 2 - ρ ^ 2))) := by rw [hρα]; ring
      _ ≤ 3 * D ^ 3 * (1 / a) * (P + 4 * P) := by
          have : t ^ α * (ρ ^ 2 / (r ^ 2 - ρ ^ 2)) ≤ 4 * P := (mul_le_mul_of_nonneg_left hq hta.le).trans (by linarith)
          gcongr
      _ = 15 * D ^ 3 * (P * (1 / a)) := by ring
      _ ≤ _ := by gcongr
  have c2 : κ * |m - ℓ ^ α| ≤ Λ ^ E * (P * (1 / a)) := by
    calc _ ≤ κ * (Λ ^ E * P * ℓ ^ α) := mul_le_mul_of_nonneg_left hm hκ.le
      _ = Λ ^ E * (P * (κ * ℓ ^ α)) := by ring
      _ = _ := by rw [hκℓ]
  have c3 : κ * (D * ℓ ^ α * (ρ ^ 2 / (r ^ 2 - ρ ^ 2))) ≤ 4 * Λ * (P * (1 / a)) := by
    calc _ = D * (κ * ℓ ^ α) * (ρ ^ 2 / (r ^ 2 - ρ ^ 2)) := by ring
      _ ≤ Λ * (1 / a) * (4 * P) := by
          rw [hκℓ]
          have : ρ ^ 2 / (r ^ 2 - ρ ^ 2) ≤ 4 * P := hq.trans (by linarith)
          gcongr
      _ = _ := by ring
  have c4 : 15 * Λ ^ 3 + 4 * Λ ≤ Λ ^ 4 := by
    have h1 : Λ ≤ Λ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : 100 * Λ ^ 3 ≤ Λ ^ 4 := by
      calc _ ≤ Λ * Λ ^ 3 := by gcongr
        _ = _ := by ring
    linarith [pow_pos hΛ0 3]
  have hPa : 0 < P * (1 / a) := by positivity
  calc _ = κ * (3 * D ^ 3 * ρ ^ α * (((ρ / s) ^ ((3 - α) / 2)) ^ (1 / 6 : ℝ) + ρ ^ 2 / (r ^ 2 - ρ ^ 2))) + κ * |m - ℓ ^ α| + κ * (D * ℓ ^ α * (ρ ^ 2 / (r ^ 2 - ρ ^ 2))) := by ring
    _ ≤ 15 * Λ ^ 3 * (P * (1 / a)) + Λ ^ E * (P * (1 / a)) + 4 * Λ * (P * (1 / a)) := add_le_add (add_le_add c1 c2) c3
    _ = (15 * Λ ^ 3 + 4 * Λ + Λ ^ E) * (P * (1 / a)) := by ring
    _ ≤ (Λ ^ 4 + Λ ^ E) * (P * (1 / a)) := mul_le_mul_of_nonneg_right (by linarith) hPa.le
    _ = _ := by rw [mul_one_div]

/-- The lengths of line 7234, for `t ≥ 100`. -/
private theorem scalar_lengths {α ℓ s t ρ r R : ℝ} (hℓ : 0 < ℓ) (hS : Short α ℓ s t ρ) (ht : 100 ≤ t) (hsR : s ≤ R) (hr : ℓ * R / 2 ≤ r ^ 2) : t ^ 30 * ℓ ^ 2 / 2 ≤ r ^ 2 ∧ 2 * ρ ^ 2 ≤ r ^ 2 ∧ ρ < R := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have h28 : (4 : ℝ) ≤ t ^ 28 := (by linarith : (4 : ℝ) ≤ t).trans (le_self_pow₀ ht1 (by norm_num))
  have hr2 : t ^ 30 * ℓ ^ 2 / 2 ≤ r ^ 2 := by
    refine le_trans ?_ hr
    have h1 : t ^ 30 * ℓ ≤ R := hS.pow_eq.trans_le hsR
    have h2 := mul_le_mul_of_nonneg_left h1 hℓ.le
    linarith
  refine ⟨hr2, le_trans ?_ hr2, ?_⟩
  · calc 2 * ρ ^ 2 = 4 * (t ^ 2 * ℓ ^ 2) / 2 := by rw [hS.ρ_eq]; ring
      _ ≤ t ^ 28 * (t ^ 2 * ℓ ^ 2) / 2 := by gcongr
      _ = _ := by ring
  · refine lt_of_lt_of_le ?_ hsR
    rw [hS.ρ_eq, ← hS.pow_eq]
    refine mul_lt_mul_of_pos_right ?_ hℓ
    calc t < t * t ^ 28 := lt_mul_of_one_lt_right ht0 (by linarith)
      _ = t ^ 29 := by ring
      _ ≤ t ^ 30 := pow_le_pow_right₀ ht1 (by norm_num)

/-- The powers of `Λ`. -/
private theorem scalar_sum {Λ : ℝ} (E : ℝ) (hΛ : 100 ≤ Λ) : (Λ ^ 4 + Λ ^ E) * Λ + Λ ^ 19 ≤ Λ ^ (|E| + 20) := by
  have h0 : 0 < Λ := by linarith
  have h1 : 1 ≤ Λ := by linarith
  have h2 (n : ℕ) (hn : n ≤ 19) : Λ ^ n ≤ Λ ^ (|E| + 19) := by
    rw [← rpow_natCast]
    refine rpow_le_rpow_of_exponent_le h1 ?_
    have : (n : ℝ) ≤ 19 := by exact_mod_cast hn
    linarith [abs_nonneg E]
  have h3 : Λ ^ E * Λ ≤ Λ ^ (|E| + 19) := by
    rw [← rpow_add_one h0.ne']
    exact rpow_le_rpow_of_exponent_le h1 (by linarith [le_abs_self E])
  calc _ = Λ ^ 5 + Λ ^ E * Λ + Λ ^ 19 := by ring
    _ ≤ Λ ^ (|E| + 19) + Λ ^ (|E| + 19) + Λ ^ (|E| + 19) := add_le_add (add_le_add (h2 5 (by norm_num)) h3) (h2 19 le_rfl)
    _ = Λ ^ (|E| + 19) * 3 := by ring
    _ ≤ Λ ^ (|E| + 19) * Λ := mul_le_mul_of_nonneg_left (by linarith) (rpow_pos_of_pos h0 _).le
    _ = _ := by
        rw [← rpow_add_one h0.ne']
        congr 1
        ring

/-- The constant of the two error terms. -/
private theorem scalar_err {D Λ l S G a P Q : ℝ} (hD : 1 ≤ D) (hDΛ : D ≤ Λ) (hΛ : 100 ≤ Λ) (hl0 : 0 ≤ l) (hl : l ≤ Λ) (hq0 : 0 ≤ Q) (hq : Q ≤ P) (hS : 0 ≤ S) (hG : G ≤ 7 * D * S) (ha : 0 < a) :
    D * (Λ ^ 2 + l) ^ 7 * Q * √G / a * √2 ≤ Λ ^ 19 * P * (√S / a) := by
  have h0 : 0 < Λ := by linarith
  have h1 : √G ≤ Λ * √S := by
    have h5 : 7 * D * S ≤ Λ ^ 2 * S := mul_le_mul_of_nonneg_right (by nlinarith) hS
    refine (Real.sqrt_le_sqrt (hG.trans h5)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg Λ), Real.sqrt_sq h0.le]
  have h2 : Λ ^ 2 + l ≤ 2 * Λ ^ 2 := by nlinarith
  have h3 : √2 ≤ Λ := Real.sqrt_le_iff.2 ⟨h0.le, by nlinarith⟩
  have h4 : 0 ≤ P := hq0.trans hq
  calc _ ≤ Λ * (2 * Λ ^ 2) ^ 7 * P * (Λ * √S) / a * Λ := by gcongr
    _ = 128 * (Λ ^ 17 * P * (√S / a)) := by ring
    _ ≤ Λ ^ 2 * (Λ ^ 17 * P * (√S / a)) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

variable {c₁ D E Rmax T κ R r s t ρ : ℝ} {J : JunctionConstants} {M : ObsModel} {h b' : M.Fld} {x₀ : TorusSite M.N} {u : M.Fld → M.Fld}

/-- `E[(∑ₓ ς (𝒦u)²)^{1/2}] ≤ (C 𝒲_s[u])^{1/2}`. -/
private theorem lintegral_gap_le (hM : M.IsAdmissible) (hρ : 0 ≤ ρ) (hρs : ρ ≤ s) (hs : 1 ≤ s) (hR : 0 < R) (hu : Measurable u) :
    ∫⁻ k, .ofReal √(∑ x, M.size s x k * (TestVector.gapKernel M ρ s *ᵥ u k) x ^ 2) ∂M.obsLaw s (.ofReal R) h ≤ .ofReal √TestVector.heatConst * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
  have hP := NoiseLayer.isProbabilityMeasure_obsLaw hM s (.ofReal R) h
  have hs0 : 0 < s := by linarith
  have hsz (x : TorusSite M.N) (k : M.Fld) : 0 ≤ M.size s x k := zero_le_one.trans (one_le_size hs0.le x k)
  have hh := TestVector.heatConst_pos
  have m0 (x : TorusSite M.N) : Measurable (M.size s x) := sizeMeasurableSites M s x
  have m1 (x : TorusSite M.N) : Measurable fun k => (TestVector.gapKernel M ρ s *ᵥ u k) x := Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp hu).const_mul _
  have m2 : Measurable fun k => √(∑ x, M.size s x k * (TestVector.gapKernel M ρ s *ᵥ u k) x ^ 2) := by fun_prop
  have h1 := lintegral_dot_le (X := Unit) (μ := M.obsLaw s (.ofReal R) h) (a := fun k _ => √(∑ x, M.size s x k * (TestVector.gapKernel M ρ s *ᵥ u k) x ^ 2)) (b := fun _ _ => 1) (w := fun _ => 1)
    (Measurable.of_eval fun _ => m2) measurable_const measurable_const fun _ => one_pos
  simp only [Finset.univ_unique, Finset.sum_singleton, abs_one, mul_one, one_mul, inv_one, one_pow, ENNReal.ofReal_one, lintegral_const, measure_univ, ENNReal.one_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
  refine h1.trans ?_
  rw [NoiseLayer.ofReal_sqrt, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  refine le_trans ?_ (mul_le_mul' le_rfl (lintegral_size_le (x₀ := x₀) hs0 hR u))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun k => ?_
  rw [← ENNReal.ofReal_mul hh.le, Real.sq_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (hsz x k) (sq_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ((schur_le (A := TestVector.gapKernel M ρ s) (W := fun x => M.size s x k) (V := fun x => M.size s x k) (r := 1) (c := TestVector.heatConst) zero_le_one (fun x => hsz x k) (fun x => ?_) (fun y => ?_) (u k)).trans_eq (by rw [one_mul]))
  · simp only [abs_of_nonneg (TestVector.gapKernel_nonneg hρ hρs _ _)]
    exact (TestVector.sum_gapKernel M ρ s x).le
  · simp only [abs_of_nonneg (TestVector.gapKernel_nonneg hρ hρs _ _)]
    exact TestVector.sum_gapKernel_mul_size_le hρ hρs le_rfl hs k y

namespace Data

variable (X : Data c₁ D E J M Rmax T κ R r h b' x₀)

include X

/-- `ℳ(u)² ≤ 2 𝒲_s[u]` (line 7234). -/
private theorem testSq_two (hS : Short M.α (M.length (.ofReal T) κ) s t ρ) (ht : J.Λ ≤ t) (hsR : s ≤ R) (hu : Measurable u) :
    M.testSq R h x₀ (M.length (.ofReal T) κ) ρ s u ≤ 2 * M.weightedSq R h x₀ s u := by
  have hΛ := X.inputs.Λ_ge'
  have hℓ : 0 < M.length (.ofReal T) κ := by linarith [X.rate.len_ge, X.inputs.adm.s₀_pos]
  have hρ : 0 < ρ := hℓ.trans_le hS.len_le
  have hs : 0 < s := hρ.trans_le hS.ρ_le
  have ht0 : 0 < t := by linarith
  refine (testSq_le hs hsR (by linarith) (X.log_le (hS.len_le.trans hS.ρ_le) hsR) hℓ hρ hu).trans ?_
  rw [two_mul]
  refine add_le_add (lintegral_sqNorm_le hs (hs.trans_le hsR) u) (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_))
  have h1 : t ^ (-10 : ℝ) ≤ (t ^ 2)⁻¹ := by
    rw [← rpow_natCast, ← rpow_neg ht0.le]
    exact rpow_le_rpow_of_exponent_le hS.one_le (by norm_num)
  calc _ ≤ 5 * J.Λ * (t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (hS.small.trans h1) (by linarith)
    _ ≤ 5 * t * (t ^ 2)⁻¹ := by gcongr
    _ = 5 / t := by field_simp
    _ ≤ 1 := (div_le_one ht0).2 (by linarith)

/-- The error terms (line 7243). -/
private theorem err_le (hS : Short M.α (M.length (.ofReal T) κ) s t ρ) (ht : J.Λ ≤ t) (hsR : s ≤ R) (hρR : ρ < R) (hu : Measurable u) :
    let v := M.testVector s s ρ R h u
    .ofReal |M.mobTerm ρ (.ofReal R) h κ κ v (M.smooth r *ᵥ b') - M.noiseTerm ρ (.ofReal R) h κ v (M.slowGrad (.ofReal R) h κ (M.smooth r *ᵥ b'))| ≤
      .ofReal (J.Λ ^ 19 * t ^ (-(M.α / 20)) * (√(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ)) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
  intro v
  have I := X.inputs
  have P := X.rate
  have hΛ := I.Λ_ge'
  have hℓ0 : 0 < M.length (.ofReal T) κ := by linarith [P.len_ge, I.adm.s₀_pos]
  have ha0 : 0 < M.invMob (.ofReal T) κ := by linarith [P.one_le_invMob]
  have ht0 : 0 < t := by linarith
  have hSn : 0 ≤ starNormSq (c₁ / 8) R x₀ b' := starNormSq_nonneg _ _ _ _
  have hb0 : 0 ≤ M.smooth r *ᵥ b' := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M r x y) (X.nonneg y)
  have hℓρ : M.length (.ofReal T) κ / ρ = t⁻¹ := by rw [← hS.ratio, inv_div]
  have h1 := I.err T κ P.T_le P.good ρ s s R hS.len_le hS.ρ_le le_rfl hsR P.R_le hρR h (M.smooth r *ᵥ b') x₀ hb0 u hu
  refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans (h1.trans ((mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (X.testSq_two hS ht hsR hu) (by norm_num))).trans ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← mul_assoc, show (2 : ℝ≥0∞) = .ofReal 2 by simp, ← NoiseLayer.ofReal_sqrt, ← ENNReal.ofReal_mul' (Real.sqrt_nonneg _)]
  have h2 : (M.length (.ofReal T) κ / ρ) ^ (M.α / 10) ≤ t ^ (-(M.α / 20)) := by
    rw [hℓρ, inv_rpow ht0.le, ← rpow_neg ht0.le]
    exact rpow_le_rpow_of_exponent_le hS.one_le (by linarith [(alpha_mem I.adm).1])
  have h3 : M.rateNormSq c₁ T R h κ x₀ (M.smooth r *ᵥ b') ≤ 7 * D * starNormSq (c₁ / 8) R x₀ b' := by
    refine (rateNormSq_le I X.c₁_pos X.c₁_le X.one_le P X.size_le X.nonneg).trans (mul_le_mul_of_nonneg_right ?_ hSn)
    linarith [X.heat_le, X.one_le]
  have h4 : 0 ≤ (M.length (.ofReal T) κ / ρ) ^ (M.α / 10) := rpow_nonneg (by rw [hℓρ]; positivity) _
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (scalar_err X.one_le I.Λ_ge hΛ (Real.log_nonneg ((one_le_div hℓ0).2 P.len_le_R)) P.log_le h4 h2 hSn h3 ha0)) le_rfl

/-- The defect of the saturation at the length `ρ` (line 7258). -/
private theorem mass_le (hS : Short M.α (M.length (.ofReal T) κ) s t ρ) (ht0 : 0 < t) (hsR : s ≤ R) :
    |∫ q, M.response (.ofReal ρ) q κ (zeroWave M.N) (zeroWave M.N) ∂M.obsLaw ρ (.ofReal T) 0 - M.length (.ofReal T) κ ^ M.α| ≤ J.Λ ^ E * t ^ (-(M.α / 20)) * M.length (.ofReal T) κ ^ M.α := by
  have I := X.inputs
  have P := X.rate
  have hℓ0 : 0 < M.length (.ofReal T) κ := by linarith [P.len_ge, I.adm.s₀_pos]
  have hℓρ : M.length (.ofReal T) κ / ρ = t⁻¹ := by rw [← hS.ratio, inv_div]
  have hTℓ : ρ ≤ M.length (.ofReal T) κ * (T / M.length (.ofReal T) κ) ^ (1 / 14 : ℝ) := by
    rw [hS.ρ_eq, mul_comm, hS.t_eq]
    have h1 : 1 ≤ s / M.length (.ofReal T) κ := (one_le_div hℓ0).2 (hS.len_le.trans hS.ρ_le)
    refine mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 30 : ℝ) ≤ 1 / 14)).trans (rpow_le_rpow (by linarith) (div_le_div_of_nonneg_right (hsR.trans P.R_le) hℓ0.le) (by norm_num))) hℓ0.le
  obtain ⟨-, s1, s2⟩ := I.sat T κ P.T_le P.good ρ ⟨hS.len_le, hTℓ⟩
  rw [abs_sub_comm, abs_of_nonneg s1, rpow_neg ht0.le, ← inv_rpow ht0.le, ← hℓρ]
  exact s2

end Data

/-- The main term (lines 7245–7260). -/
private theorem exists_main_flux_le : ∃ A : ℝ → ℝ, ∀ {c₁ D E Rmax T κ R r s t ρ : ℝ} {J : JunctionConstants} {M : ObsModel} {h b' : M.Fld} {x₀ : TorusSite M.N} {u : M.Fld → M.Fld},
    Data c₁ D E J M Rmax T κ R r h b' x₀ → A c₁ ≤ D → Short M.α (M.length (.ofReal T) κ) s t ρ → J.Λ ≤ t → s ≤ R → Measurable u → t ^ 30 * M.length (.ofReal T) κ ^ 2 / 2 ≤ r ^ 2 → 2 * ρ ^ 2 ≤ r ^ 2 →
      .ofReal |κ * ∫ k, (TestVector.gapKernel M ρ s *ᵥ u k) ⬝ᵥ ((meanResponse M ρ s κ k - M.length (.ofReal T) κ ^ M.α • (M.smooth ρ * M.smooth ρ)) *ᵥ (M.smooth √(r ^ 2 - ρ ^ 2) *ᵥ b')) ∂M.obsLaw s (.ofReal R) h| ≤
        .ofReal ((J.Λ ^ 4 + J.Λ ^ E) * J.Λ * t ^ (-(M.α / 20)) * (√(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ)) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA⟩ := exists_main_le
  refine ⟨A, ?_⟩
  intro c₁ D E Rmax T κ R r s t ρ J M h b' x₀ u X hAD hS ht hsR hu hr2 hρr
  have I := X.inputs
  have P := X.rate
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have hs2 := I.two_le
  have hΛ := I.Λ_ge'
  have hκ := P.rate_pos
  have ht0 : 0 < t := by linarith
  have s3 := X.mass_le hS ht0 hsR
  set ℓ := M.length (.ofReal T) κ with hℓ
  set a := M.invMob (.ofReal T) κ with ha
  set S := starNormSq (c₁ / 8) R x₀ b' with hSd
  set m := ∫ q, M.response (.ofReal ρ) q κ (zeroWave M.N) (zeroWave M.N) ∂M.obsLaw ρ (.ofReal T) 0 with hm
  have hΛ0 : 0 < J.Λ := by linarith
  have hℓ0 : 0 < ℓ := by linarith [P.len_ge]
  have ha0 : 0 < a := by linarith [P.one_le_invMob]
  have hρ4 : 4 * M.s₀ ≤ ρ := P.len_ge.trans hS.len_le
  have hρ0 : 0 < ρ := by linarith
  have hs' : 0 < s := hρ0.trans_le hS.ρ_le
  have hR0 : 0 < R := hs'.trans_le hsR
  have hr0 : 0 < r := hℓ0.trans_le P.len_le_r
  have hσ2 : √(r ^ 2 - ρ ^ 2) ^ 2 = r ^ 2 - ρ ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg ρ])
  have hρσ : ρ ≤ √(r ^ 2 - ρ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hσT : √(r ^ 2 - ρ ^ 2) ≤ T := (Real.sqrt_le_iff.2 ⟨hr0.le, by linarith [sq_nonneg ρ]⟩).trans (P.r_le_R.trans P.R_le)
  have hsc := scalar_main (κ := κ) (alpha_mem hM) hℓ0 hS hκ ha0 P.invMob_eq X.one_le I.Λ_ge hΛ ht hr2 s3
  have hz1 (k w : M.Fld) := hA I X.c₁_pos X.c₁_le X.one_le hAD hρ4 hκ hS.ρ_le (hsR.trans P.R_le) P.T_le hρσ hσT (L := ℓ ^ M.α) (rpow_pos_of_pos hℓ0 _).le b' X.nonneg k w
  simp only [hσ2, ← hm] at hz1
  set Θ := 3 * D ^ 3 * ρ ^ M.α * (((ρ / s) ^ ((3 - M.α) / 2)) ^ (1 / 6 : ℝ) + ρ ^ 2 / (r ^ 2 - ρ ^ 2)) + |m - ℓ ^ M.α| + D * ℓ ^ M.α * (ρ ^ 2 / (r ^ 2 - ρ ^ 2)) with hΘ
  set P₀ := t ^ (-(M.α / 20)) with hP₀
  have hP0 : 0 < P₀ := rpow_pos_of_pos ht0 _
  have hF : 0 < J.Λ ^ 4 + J.Λ ^ E := add_pos (pow_pos hΛ0 4) (rpow_pos_of_pos hΛ0 _)
  have hS1 : √(sqNorm b') ≤ √S := Real.sqrt_le_sqrt (sqNorm_le_star (by linarith [X.c₁_pos]) hR0.le x₀ b')
  have hheat : √TestVector.heatConst ≤ J.Λ := Real.sqrt_le_iff.2 ⟨hΛ0.le, by nlinarith [X.heat_le, I.Λ_ge]⟩
  have hc : 0 ≤ (J.Λ ^ 4 + J.Λ ^ E) * (P₀ / a) := by positivity
  rw [← integral_const_mul]
  calc _ ≤ ∫⁻ k, .ofReal ((J.Λ ^ 4 + J.Λ ^ E) * (P₀ / a) * √S) * .ofReal √(∑ x, M.size s x k * (TestVector.gapKernel M ρ s *ᵥ u k) x ^ 2) ∂M.obsLaw s (.ofReal R) h := by
        rw [← Real.enorm_eq_ofReal_abs]
        refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun k => ?_)
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (mul_nonneg hc (Real.sqrt_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul, abs_of_pos hκ]
        generalize hw : √(∑ x, M.size s x k * (TestVector.gapKernel M ρ s *ᵥ u k) x ^ 2) = Y
        have hY : 0 ≤ Y := hw ▸ Real.sqrt_nonneg _
        have h1 := hz1 k (TestVector.gapKernel M ρ s *ᵥ u k)
        rw [hw] at h1
        calc _ ≤ κ * (Θ * Y * √(sqNorm b')) := mul_le_mul_of_nonneg_left h1 hκ.le
          _ = κ * Θ * (Y * √(sqNorm b')) := by ring
          _ ≤ (J.Λ ^ 4 + J.Λ ^ E) * (P₀ / a) * (Y * √S) := mul_le_mul hsc (mul_le_mul_of_nonneg_left hS1 hY) (mul_nonneg hY (Real.sqrt_nonneg _)) hc
          _ = _ := by ring
    _ ≤ .ofReal ((J.Λ ^ 4 + J.Λ ^ E) * (P₀ / a) * √S) * (.ofReal √TestVector.heatConst * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (lintegral_gap_le hM hρ0.le hS.ρ_le (by linarith [hS.ρ_le]) hR0 hu)
    _ ≤ _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hc (Real.sqrt_nonneg _))]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        calc _ ≤ (J.Λ ^ 4 + J.Λ ^ E) * (P₀ / a) * √S * J.Λ := mul_le_mul_of_nonneg_left hheat (mul_nonneg hc (Real.sqrt_nonneg _))
          _ = _ := by ring

/-- **The visible flux at long lengths** (lines 7234–7262). -/
theorem exists_flux_le : ∃ A : ℝ → ℝ, ∀ {c₁ D E Rmax T κ R r s t ρ : ℝ} {J : JunctionConstants} {M : ObsModel} {h b' : M.Fld} {x₀ : TorusSite M.N} {u : M.Fld → M.Fld},
    Data c₁ D E J M Rmax T κ R r h b' x₀ → A c₁ ≤ D → Short M.α (M.length (.ofReal T) κ) s t ρ → J.Λ ≤ t → s ≤ R → Measurable u → M.weightedSq R h x₀ s u < ⊤ →
      .ofReal |∫ k, u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s (M.flux (.ofReal R) h κ (M.smooth r *ᵥ b')) k - (M.invMob (.ofReal T) κ)⁻¹ • (M.smooth r *ᵥ b'))) ∂M.obsLaw s (.ofReal R) h| ≤
        .ofReal (J.Λ ^ (|E| + 20) * t ^ (-(M.α / 20)) * (√(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ)) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA⟩ := exists_main_flux_le
  refine ⟨A, ?_⟩
  intro c₁ D E Rmax T κ R r s t ρ J M h b' x₀ u X hAD hS ht hsR hu hfin
  have I := X.inputs
  have P := X.rate
  have hs0 := I.adm.s₀_pos
  have hΛ := I.Λ_ge'
  have hΛ0 : 0 < J.Λ := by linarith
  have ht0 : 0 < t := by linarith
  have hℓ0 : 0 < M.length (.ofReal T) κ := by linarith [P.len_ge]
  have ha0 : 0 < M.invMob (.ofReal T) κ := by linarith [P.one_le_invMob]
  have hρ4 : 4 * M.s₀ ≤ ρ := P.len_ge.trans hS.len_le
  have hs' : 0 < s := by linarith [hS.ρ_le]
  obtain ⟨hr2, hρr, hρR⟩ := scalar_lengths hℓ0 hS (hΛ.trans ht) hsR P.r_sq_ge
  have hTfin : M.testSq R h x₀ (M.length (.ofReal T) κ) ρ s u < ⊤ := (X.testSq_two hS ht hsR hu).trans_lt (ENNReal.mul_lt_top (by simp) hfin)
  have hfin2 : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≠ ⊤ := ((lintegral_sqNorm_le hs' (hs'.trans_le hsR) u).trans_lt hfin).ne
  have hv := (I.test ρ s s R T κ h x₀ hρ4 hS.ρ_le le_rfl hsR P.R_le P.T_le hρR P.rate_pos P.len_ge hS.len_le u hu).1 hTfin
  rw [P.invMob_eq, flux_split I hρ4 P.rate_pos hS.ρ_le hsR hρR (P.R_le.trans P.T_le) hu hfin2 hv (by linarith [sq_nonneg ρ]) b' _]
  have m1 := hA X hAD hS ht hsR hu hr2 hρr
  have m2 := X.err_le hS ht hsR hρR hu
  have hP0 : 0 < t ^ (-(M.α / 20)) := rpow_pos_of_pos ht0 _
  have hΛE : 0 < J.Λ ^ E := rpow_pos_of_pos hΛ0 _
  have hQ : 0 ≤ t ^ (-(M.α / 20)) * (√(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ) := by positivity
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine (add_le_add m1 m2).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  calc _ = ((J.Λ ^ 4 + J.Λ ^ E) * J.Λ + J.Λ ^ 19) * (t ^ (-(M.α / 20)) * (√(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ)) := by ring
    _ ≤ J.Λ ^ (|E| + 20) * (t ^ (-(M.α / 20)) * (√(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ)) := mul_le_mul_of_nonneg_right (scalar_sum E hΛ) hQ
    _ = _ := by ring

end Phi44Eps.Proofs.Sharp
