module

public import SigmaModel.Statements.Exp.Scales

/-!
# LargeStep

The scale inequalities of L1016–L1030 and L1302–L1311, including the
Gaussian tail scale at L1580.
-/

public section

namespace SigmaModel
namespace LargeStep

private theorem window_comparison {b h p : ℝ} (hh : 0 < h) (hp : 0 ≤ p)
    (hl : h / 2 ≤ b) (hu : b ≤ 2 * h) :
    (√b)⁻¹ * p ≤ 2 * (p / √h) ∧ p / √h ≤ 2 * ((√b)⁻¹ * p) := by
  have hb : 0 < b := by linarith
  have sb := Real.sqrt_pos.2 hb
  have sh := Real.sqrt_pos.2 hh
  have hs₁ : √h ≤ 2 * √b := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt hb.le]
      linarith
  have hs₂ : √b ≤ 2 * √h := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt hh.le]
      linarith
  constructor
  · rw [← div_eq_inv_mul, ← mul_div_assoc, div_le_div_iff₀ sb sh]
    nlinarith only [mul_le_mul_of_nonneg_left hs₁ hp]
  · rw [← div_eq_inv_mul, ← mul_div_assoc, div_le_div_iff₀ sh sb]
    nlinarith only [mul_le_mul_of_nonneg_left hs₂ hp]

private theorem quarter_window {x P : ℝ} (hx : 1 ≤ x) (hP : 8 ≤ P) :
    (⌈x ^ 2⌉₊ : ℝ) ≤ 2 * (x ^ P) ^ (1 / 4 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hpow : x ^ 2 ≤ (x ^ P) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul hx0, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith
  have hceil := Nat.ceil_lt_add_one (sq_nonneg x)
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  linarith

private theorem tails_of_scale {K A M p F : ℝ} (hK : 1 ≤ K)
    (hAK : K ≤ A) (hA4 : 4 ≤ A) (hM : 0 ≤ M) (hp : 1 ≤ p) (hKp : K ≤ p)
    (hMp : M ≤ 2 * p ^ (1 / 4 : ℝ)) (hF : 0 ≤ F)
    (h : F * Real.exp (-M / A) ≤ 1) :
    F * Real.exp (-M / K) ≤ 1 ∧ F * Real.exp (-p ^ 2 / K) ≤ 1 ∧
    F * Real.exp (-p ^ (1 / 4 : ℝ) / 2) ≤ 1 := by
  have hk : 0 < K := by linarith
  have ha : 0 < A := by linarith
  have hweight : -p ^ (1 / 4 : ℝ) / 2 ≤ -M / A := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) ha]
    have hq := Real.rpow_nonneg (by linarith : 0 ≤ p) (1 / 4)
    nlinarith only [hMp, mul_le_mul_of_nonneg_right hA4 hq]
  have hgauss : -p ^ 2 / K ≤ -p ^ (1 / 4 : ℝ) / 2 := by
    have hq : p ^ (1 / 4 : ℝ) ≤ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rw [div_le_div_iff₀ hk (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [mul_le_mul_of_nonneg_left hq hk.le,
      mul_le_mul_of_nonneg_right hKp (show 0 ≤ p by linarith), sq_nonneg p]
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hF) h
    rw [div_le_div_iff₀ hk ha]
    exact mul_le_mul_of_nonpos_left hAK (neg_nonpos.mpr hM)
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hgauss.trans hweight)) hF).trans h
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hweight) hF).trans h

private theorem scale_products {K A M p u h X b : ℝ} {s : ℕ}
    (hK : 1 ≤ K) (hA : K * 6 ^ s ≤ A) (hA' : 2 * K * 3 ^ s ≤ A)
    (hM : 1 ≤ M) (hp : 1 ≤ p) (hu : 0 < u) (hh : 1 ≤ h)
    (huh : 1 ≤ u * h) (hX : 0 ≤ X) (hbig : X ≤ 3 * M * p)
    (hb : 0 ≤ b) (hbh : b ≤ 2 * h) (hs : A * M ^ (2 * s) * p ^ (2 * s) * u ≤ 1) :
    (∀ e, 0 ≤ e → e ≤ 2 * u → K * X ^ s * e ≤ 1) ∧
      K * X ^ s * b ^ s ≤ A * h ^ (2 * s + 1) := by
  have hA0 : 1 ≤ A := calc
    1 ≤ K * 6 ^ s := by
      exact one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by norm_num))
    _ ≤ A := hA
  have hm := pow_le_pow_right₀ hM (show s ≤ 2 * s by omega)
  have hp' := pow_le_pow_right₀ hp (show s ≤ 2 * s by omega)
  have hprod : A * (M ^ s * p ^ s) * u ≤ 1 := by
    calc
      _ ≤ A * M ^ (2 * s) * p ^ (2 * s) * u := by
        calc
          A * (M ^ s * p ^ s) * u ≤ A * (M ^ (2 * s) * p ^ (2 * s)) * u := by
            gcongr
          _ = _ := by ring
      _ ≤ 1 := hs
  have hprod' : M ^ s * p ^ s ≤ h := calc
    _ ≤ A * (M ^ s * p ^ s) * (u * h) := by
      have h₁ : M ^ s * p ^ s ≤ A * (M ^ s * p ^ s) := by
        exact le_mul_of_one_le_left (by positivity) hA0
      exact h₁.trans (le_mul_of_one_le_right (by positivity) huh)
    _ = (A * (M ^ s * p ^ s) * u) * h := by ring
    _ ≤ h := by simpa using mul_le_mul_of_nonneg_right hprod (by linarith : 0 ≤ h)
  have hX' : X ^ s ≤ 3 ^ s * (M ^ s * p ^ s) := by
    simpa only [mul_pow, mul_assoc] using pow_le_pow_left₀ hX hbig s
  refine ⟨fun e he heu => ?_, ?_⟩
  · calc
      K * X ^ s * e ≤ K * (3 ^ s * (M ^ s * p ^ s)) * (2 * u) := by gcongr
      _ = (2 * K * 3 ^ s) * (M ^ s * p ^ s) * u := by ring
      _ ≤ A * (M ^ s * p ^ s) * u := by gcongr
      _ ≤ 1 := hprod
  · have hb' : b ^ s ≤ 2 ^ s * h ^ s := by
      simpa only [mul_pow] using pow_le_pow_left₀ hb hbh s
    calc
      K * X ^ s * b ^ s ≤ K * (3 ^ s * (M ^ s * p ^ s)) * (2 ^ s * h ^ s) := by
        gcongr
      _ = (K * 6 ^ s) * (M ^ s * p ^ s) * h ^ s := by
        rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]
        ring
      _ ≤ A * h * h ^ s := by gcongr
      _ ≤ A * h ^ (2 * s + 1) := by
        rw [mul_assoc, ← pow_succ']
        gcongr
        omega

private theorem scale_depth {n L k : ℕ} {H : ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (hH : 2 ≤ H) : 2 ≤ stepH n L H k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL')) (by positivity)
  exact hH.trans (le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg _)))

private theorem spread {n L k s : ℕ} {H P D A K : ℝ} {X : StepData} {Cl : StepClass}
    {σ : ℕ → ℕ → ℝ} {a W Kc : ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hH : 2 ≤ H) (hk : 1 ≤ k)
    (hK : 1 ≤ K) (hA : 4 ≤ A) (hAK : K ≤ A) (hP : 8 ≤ P)
    (hS : IsLargeScales n L H P D (2 * s + 1) A)
    (hX : X.IsRegular Cl n L σ a W Kc P H k) :
    A ≤ (X.M : ℝ) ∧ A ≤ (X.M' : ℝ) ∧
      (X.M' ≤ X.M ∧ (X.M : ℝ) ≤ 2 * X.M') ∧
      (0 < X.u ∧ X.u ≤ X.u' ∧ X.u' ≤ 2 * X.u) ∧
      1 ≤ X.p ∧ X.M ≤ 2 * X.p ^ (1 / 4 : ℝ) ∧
      K * (X.M : ℝ) ^ s ≤ X.p ∧
      A * (X.M : ℝ) ^ (2 * s) * X.p ^ (2 * s) * X.u ≤ 1 ∧
      (X.eps * X.p ≤ 2 * X.u ∧ X.u ≤ 2 * (X.eps * X.p)) ∧
      K * Real.log (2 / X.u) ≤ X.M := by
  have hk' : k - 1 + 1 = k := by omega
  have hlog : 1 ≤ Real.log (stepH n L H k) := by linarith [hS.log k]
  have hM (j : ℕ) : A ≤ (stepM n L H j : ℝ) := by
    unfold stepM
    have hj := hS.log j
    have hs : Real.log (stepH n L H j) ≤ Real.log (stepH n L H j) ^ 2 := by
      nlinarith only [mul_nonneg (show 0 ≤ Real.log (stepH n L H j) by linarith)
        (show 0 ≤ Real.log (stepH n L H j) - 1 by linarith)]
    exact hj.trans (hs.trans (Nat.le_ceil _))
  have ha : 0 < A := by linarith
  have hinv : A⁻¹ ≤ 1 := (inv_le_one₀ ha).mpr (by linarith)
  have hm := hS.ratioM (k - 1)
  have hur := hS.ratioU (k - 1)
  rw [hk', ← hX.scaleM.1, ← hX.scaleM.2] at hm
  rw [hk', ← hX.scaleU.1, ← hX.scaleU.2] at hur
  have hm₁ : A ≤ (X.M : ℝ) := by simpa only [hX.scaleM.1] using hM k
  have hm₂ : A ≤ (X.M' : ℝ) := by simpa only [hX.scaleM.2] using hM (k - 1)
  have hp : 1 ≤ X.p := by
    rw [hX.scaleP, stepP]
    exact Real.one_le_rpow hlog (by linarith)
  have hhu : 0 < stepH n L H k := lt_of_lt_of_le (by norm_num) (scale_depth hn hL hH)
  have hstep : X.u = X.p / √(stepH n L H k) := by
    rw [hX.scaleU.1, stepU, hX.scaleP]
  have hu : 0 < X.u := by
    rw [hstep]
    exact div_pos (by linarith) (Real.sqrt_pos.2 hhu)
  have hpow : s ≤ 2 * s + 1 := by omega
  have hpow' : 2 * s ≤ 2 * s + 1 := by omega
  have hsmall := hS.small k
  have hcost := hS.window k
  rw [← hX.scaleM.1, ← hX.scaleP, ← hX.scaleU.1] at hsmall
  rw [← hX.scaleM.1, ← hX.scaleP] at hcost
  refine ⟨hm₁, hm₂, ⟨by exact_mod_cast hm.1, hm.2.trans ?_⟩, ⟨hu, hur.1, hur.2.trans ?_⟩,
    hp, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by linarith) hu.le
  · rw [hX.scaleM.1, hX.scaleP, stepM, stepP]
    exact quarter_window hlog hP
  · refine le_trans ?_ hcost
    have h := pow_le_pow_right₀ (show 1 ≤ (X.M : ℝ) by linarith) hpow
    exact mul_le_mul hAK h (by positivity) ha.le
  · refine le_trans ?_ hsmall
    have h := pow_le_pow_right₀ (show 1 ≤ (X.M : ℝ) by linarith) hpow'
    have h' := pow_le_pow_right₀ hp hpow'
    gcongr
  · rw [StepData.eps, hstep]
    exact window_comparison hhu (by linarith) hX.strength.1 hX.strength.2
  · have hmask := hS.mask k
    rw [← hX.scaleU.1, ← hX.scaleM.1] at hmask
    rcases le_or_gt 0 (Real.log (2 / X.u)) with hlog' | hlog'
    · exact (mul_le_mul_of_nonneg_right hAK hlog').trans hmask
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ K) hlog'.le).trans
        (Nat.cast_nonneg _)

/-- The large-scale estimates in the variables of a regular observation step. -/
theorem proof_of (hScales : LargeScales.Stmt) : LargeStep.Stmt := by
  intro n s Cl hn
  obtain ⟨P₀, hScales⟩ := hScales (2 * s + 1)
  refine ⟨max P₀ 8, fun P hP L hL K hK => ?_⟩
  obtain ⟨D₀, hScales⟩ := hScales P ((le_max_left _ _).trans hP)
  let A : ℝ := 4 * K * 6 ^ s
  have hKs : 1 ≤ K * 6 ^ s :=
    one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by norm_num))
  have hA : 4 ≤ A := by dsimp [A]; linarith only [hKs]
  have hAs : K * 6 ^ s ≤ A := by dsimp [A]; linarith only [hKs]
  have hAK : K ≤ A := (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))).trans hAs
  have hAs' : 2 * K * 3 ^ s ≤ A := calc
    _ ≤ 2 * (K * 6 ^ s) := by
      rw [mul_assoc]
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 6) s
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by linarith)) (by norm_num)
    _ ≤ A := by dsimp [A]; linarith only [hKs]
  obtain ⟨H₀, hScales⟩ := hScales D₀ le_rfl n L hn hL A (by linarith)
  refine ⟨max H₀ 2, fun H hH σ a W Kc k hk X hX => ?_⟩
  have hH' : 2 ≤ H := (le_max_right _ _).trans hH
  have hS := hScales H ((le_max_left _ _).trans hH)
  obtain ⟨hM, hM', hm, hu, hp, hMp, hc, hs, hw, hmask⟩ :=
    spread hn hL hH' hk hK hA hAK ((le_max_right _ _).trans hP) hS hX
  have hnrm := hX.isNormal (by omega : 2 ≤ n) (by omega : 1 ≤ L) hH'
  let b₀ := stepH n L H k
  have hh : 1 ≤ b₀ := by linarith [scale_depth (k := k) hn hL hH']
  have hub : 1 ≤ X.u * b₀ := by
    have hd : 0 < √b₀ := Real.sqrt_pos.2 (by linarith)
    have hroot : √b₀ ≤ b₀ := (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith⟩
    have hu' : X.u = X.p / √b₀ := by rw [hX.scaleU.1, stepU, hX.scaleP]
    rw [hu', div_mul_eq_mul_div, le_div_iff₀ hd, one_mul]
    exact hroot.trans (le_mul_of_one_le_left (by linarith) hp)
  have hbig : X.big ≤ 3 * (X.M : ℝ) * X.p := by
    have hM₁ : 1 ≤ (X.M : ℝ) := by linarith
    have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ (X.M : ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hM₁ (show 0 ≤ X.p by linarith)
    unfold StepData.big
    nlinarith only [h₁, h₂, hM₁]
  obtain ⟨hsmall, hF⟩ := scale_products hK hAs hAs' (by linarith) hp hu.1 hh hub
    (by linarith [hnrm.big]) hbig (by linarith [hnrm.strength]) hX.strength.2 hs
  have ht : K * X.big ^ s * X.b ^ s * Real.exp (-(X.M : ℝ) / A) ≤ 1 := calc
    _ ≤ (A * b₀ ^ (2 * s + 1)) * Real.exp (-(X.M : ℝ) / A) :=
      mul_le_mul_of_nonneg_right hF (Real.exp_nonneg _)
    _ ≤ 1 := by
      rw [mul_comm, ← mul_assoc, hX.scaleM.1]
      exact hS.tail k
  have hKp : K ≤ X.p := (le_mul_of_one_le_right (by linarith)
    (one_le_pow₀ (by linarith : 1 ≤ (X.M : ℝ)))).trans hc
  obtain ⟨htail, hgauss, hweight⟩ :=
    tails_of_scale hK hAK hA (Nat.cast_nonneg _) hp hKp hMp
      (by have := hnrm.big; have := hnrm.strength; positivity) ht
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have he' : X.eps ≤ 2 * X.u := (le_mul_of_one_le_right he hp).trans hw.1
  exact ⟨hnrm, hp, ⟨hAK.trans hM, hAK.trans hM'⟩, hm, hu, hw,
    hsmall X.eps he he', hc, hmask, htail, hgauss, hweight⟩

end LargeStep
end SigmaModel
