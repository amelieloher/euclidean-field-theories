module

public import YMFlow.M2.Proofs.ScalingAll.One.Bloch3
public import YMFlow.M2.Proofs.ScalingAll.Part2
public import YMFlow.M2.Proofs.ScalingAll.Part4
import YMFlow.Lib.Misc.Misc04

/-!
# Part (i) of l.scaling: numerical and growth lemmas
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

/-- The fibres of a plaquette form are bounded by its norm. -/
theorem pfiber_le_wnorm {l : ℕ} (𝓕 : PForm N l) {ν : ℝ} (hν : 0 ≤ ν) (i : Fin l) (p : Plaq ℤ) :
    ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤ 𝓕.wnorm ν := by
  refine le_trans ?_ (le_trans (le_iSup (fun i => ∑' ps : {ps : Fin l → Plaq ℤ // ps i = p},
      ENNReal.ofReal (Real.exp (ν * tupleDiam (fun s => (ps.1 s).cornerLink))) *
        (‖𝓕 ps.1‖₊ : ℝ≥0∞)) i)
      (le_iSup (fun p => ⨆ i : Fin l, ∑' ps : {ps : Fin l → Plaq ℤ // ps i = p},
      ENNReal.ofReal (Real.exp (ν * tupleDiam (fun s => (ps.1 s).cornerLink))) *
        (‖𝓕 ps.1‖₊ : ℝ≥0∞)) p))
  refine ENNReal.tsum_le_tsum fun x => ?_
  calc (‖𝓕 x.1‖₊ : ℝ≥0∞) = 1 * ‖𝓕 x.1‖₊ := (one_mul _).symm
    _ ≤ _ := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))

/-- The decay step with the rate `e^{-λj}` and the growth `e^{Lj}`. -/
theorem decay_final1 {A1 A2 lam L θ W : ℝ} {T : ℝ≥0∞} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hW : 0 ≤ W)
    (hlam : 0 < lam) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) (hθL : θ * L ≤ lam / 4) (hT : T ≠ ⊤) (j : ℕ) :
    ENNReal.ofReal ((A1 * (Real.exp lam)⁻¹ ^ j * W) ^ (1 - θ) * (A2 * Real.exp L ^ j * W) ^ θ) * T ≤
      ENNReal.ofReal ((A1 ^ (1 - θ) * A2 ^ θ * T.toReal + 1) * Real.exp (-(lam / 2 * j))) *
        ENNReal.ofReal W := by
  rw [split3 hA1 hA2 (by positivity) (by positivity) hW]
  have hn := Lib.Misc.numeric_bound (l := 1) (a := 0) le_rfl hlam hθ0 hθ hθL j
  simp only [max_self, mul_zero, Real.exp_zero, one_mul, pow_one, mul_one] at hn
  have hT0 := ENNReal.toReal_nonneg (a := T)
  conv_lhs => rw [← ENNReal.ofReal_toReal hT]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : 0 ≤ A1 ^ (1 - θ) * A2 ^ θ := by positivity
  have he := Real.exp_pos (-(lam / 2 * j))
  calc A1 ^ (1 - θ) * A2 ^ θ * (((Real.exp lam)⁻¹ ^ j) ^ (1 - θ) * (Real.exp L ^ j) ^ θ) * W *
        T.toReal
      ≤ A1 ^ (1 - θ) * A2 ^ θ * Real.exp (-(lam / 2 * j)) * W * T.toReal := by gcongr
    _ ≤ (A1 ^ (1 - θ) * A2 ^ θ * T.toReal + 1) * Real.exp (-(lam / 2 * j)) * W := by
      nlinarith [mul_nonneg (mul_nonneg hc he.le) (mul_nonneg hW hT0), mul_nonneg he.le hW]

/-- **Growth** in degree `n`: `‖J_{m,j}^*F‖_{ν''} ≤ A₂ (e^{nL'})^j ‖F‖_ν`. -/
theorem jm_growth_n {ε : ℝ} {K : Construction N ε} {cL CL : ℝ} (hcL : 0 < cL) (hCL : 0 < CL)
    (hlift : ∀ (i : Idx K.params) (j : ℕ), M2.LiftAll.BodyOf K.params cL CL (Kc K.params i 0)
      (Kc K.params i j) (jm K.params i j) j)
    {ν ν'' : ℝ} (h0 : 0 ≤ ν'') (h1 : ν'' ≤ ν) (h2 : ν'' ≤ cL / 2) (i : Idx K.params) (j n : ℕ)
    (F : Form N n) (hF : F.wnorm ν ≠ ⊤) :
    (formPullK (jm K.params i j) F).wnorm ν'' ≤ ENNReal.ofReal
      ((Real.exp (cL / 2) * (4 * (Texp (cL / 2)).toReal)) ^ n *
        Real.exp (n * Real.log (max 1 (CL * (K.params.b : ℝ) ^ 4))) ^ j * (F.wnorm ν).toReal) := by
  have hb1 : 1 ≤ K.params.b := K.b_odd.pos
  have hT := Texp_ne_top (half_pos hcL)
  have hT0 := ENNReal.toReal_nonneg (a := Texp (cL / 2))
  have h := wnorm_pull_le (K.params.b ^ j) (Nat.one_le_pow _ _ hb1) h0 h2 hcL.le
    (pow_nonneg hCL.le j) (jm K.params i j) (jm_decay (hlift i j)) F
  rw [growth_eq CL _ hCL.le _ j hT] at h
  refine h.trans ?_
  have hW : F.wnorm ν = ENNReal.ofReal (F.wnorm ν).toReal := (ENNReal.ofReal_toReal hF).symm
  refine (mul_le_mul_right (wnorm_mono F h1) _).trans ?_
  conv_lhs => rw [hW, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  have hM : 0 < max 1 (CL * (K.params.b : ℝ) ^ 4) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [Real.exp_nat_mul, Real.exp_log hM, ← pow_mul, mul_comm n j, pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right _ _) j)
    (by positivity)

/-- `u^m ℓ⁴ u^{1-θ} (C^j)^θ ≤ b^{-j}` for `u = b^{-2j}`, `ℓ = b^j`, `m ≥ 2`. -/
theorem key_pow_le {b : ℝ} (hb : 1 < b) {CL θ : ℝ} (hCL : 0 ≤ CL) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4)
    (hθL : θ * Real.log (max 1 CL) ≤ 2 * Real.log b / 4) (j m : ℕ) (hm : 2 ≤ m) :
    ((b⁻¹) ^ (2 * j)) ^ m * ((b ^ j) ^ 4 * (((b⁻¹) ^ (2 * j)) ^ (1 - θ) * (CL ^ j) ^ θ)) ≤
      (b⁻¹) ^ j := by
  have hb0 : 0 < b := by linarith
  have hlam : 0 < 2 * Real.log b := by have := Real.log_pos hb; linarith
  have hn := Lib.Misc.numeric_bound (l := 1) (a := 0) le_rfl hlam hθ0 hθ hθL j
  simp only [max_self, mul_zero, Real.exp_zero, one_mul, pow_one, mul_one] at hn
  have e1 : (Real.exp (2 * Real.log b))⁻¹ ^ j = (b⁻¹) ^ (2 * j) := by
    rw [show 2 * Real.log b = Real.log (b ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity), ← inv_pow, ← pow_mul]
  have e2 : Real.exp (Real.log (max 1 CL)) = max 1 CL :=
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  have e3 : Real.exp (-(2 * Real.log b / 2 * j)) = (b⁻¹) ^ j := by
    rw [show 2 * Real.log b / 2 * j = j * Real.log b by ring, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log hb0, inv_pow]
  rw [e1, e2, e3] at hn
  have h1 : ((b⁻¹) ^ (2 * j)) ^ (1 - θ) * (CL ^ j) ^ θ ≤ (b⁻¹) ^ j := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn
    exact Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hCL (le_max_right _ _) j) hθ0.le
  have hbi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb.le
  have h2 : ((b⁻¹) ^ (2 * j)) ^ m * (b ^ j) ^ 4 ≤ 1 := by
    rw [← pow_mul, ← pow_mul]
    calc (b⁻¹) ^ (2 * j * m) * b ^ (j * 4) ≤ (b⁻¹) ^ (j * 4) * b ^ (j * 4) := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hbi ?_)
            (by positivity)
          nlinarith
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow]
  calc ((b⁻¹) ^ (2 * j)) ^ m * ((b ^ j) ^ 4 * (((b⁻¹) ^ (2 * j)) ^ (1 - θ) * (CL ^ j) ^ θ))
      = (((b⁻¹) ^ (2 * j)) ^ m * (b ^ j) ^ 4) * (((b⁻¹) ^ (2 * j)) ^ (1 - θ) * (CL ^ j) ^ θ) := by
        ring
    _ ≤ 1 * (b⁻¹) ^ j := mul_le_mul h2 h1 (by positivity) zero_le_one
    _ = (b⁻¹) ^ j := one_mul _

/-- The row sums of the curl coefficients. -/
theorem tsum_cj_row {J : Kern} {R : ℝ≥0∞} (hR : ∀ e, ∑' f, ENNReal.ofReal |J e f| ≤ R) (pl : Plaq ℤ) :
    ∑' e, ENNReal.ofReal |Cj J pl e| ≤ 4 * R := by
  calc ∑' e, ENNReal.ofReal |Cj J pl e| ≤ ∑' e, ∑ k : Fin 4, ENNReal.ofReal |J (pl.links k) e| :=
        ENNReal.tsum_le_tsum fun e => by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (cj_le_links J pl e)
    _ = ∑ k : Fin 4, ∑' e, ENNReal.ofReal |J (pl.links k) e| :=
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ ≤ ∑ _k : Fin 4, R := Finset.sum_le_sum fun k _ => hR _
    _ = 4 * R := by simp

end YMFlow.M2.Proofs.ScalingAll
