module

public import SigmaModel.Proofs.Mob.Radial.Scales
public import SigmaModel.Proofs.Mob.Radial.Support
public import SigmaModel.Proofs.Spin.Contraction.Scales
public import SigmaModel.Proofs.Spin.Linear.Window

/-!
# Uniform polynomial budgets on the logarithmic interval
L5243–L5261. Logarithmic costs fit into a fixed power of the initial
stiffness, independently of the requested moment.
-/

public section

namespace SigmaModel.MobRadialBounds

open SpinPredictionBounds SpinLinearBounds

/-- Absorb arbitrary fixed constants and powers of logarithms into one stiffness factor. -/
theorem log_budget (C : ℝ) (hC : 0 ≤ C) (K : ℕ) :
    ∃ T : ℝ, 1 < T ∧ ∀ x ≥ T, C*(1+Real.log x)^K ≤ x := by
  obtain ⟨T,hT,H⟩ := SpinContraction.noise_mul_log_pow_small K
    (ε := (C+1)⁻¹) (by positivity)
  refine ⟨T,hT,fun x hx => ?_⟩
  have hx₁ : 1 < x := hT.trans_le hx
  have hxpos : 0 < x := by linarith
  have hlog : 0 ≤ 1+Real.log x := by linarith [Real.log_nonneg hx₁.le]
  have h := H x (1+Real.log x) hx hlog (by linarith)
  unfold spinNoise at h
  rw [← div_eq_inv_mul] at h
  have hh := (div_le_iff₀ (Real.sqrt_pos.mpr hxpos)).mp h
  have he : (C+1)⁻¹*Real.sqrt x = Real.sqrt x/(C+1) := by ring
  rw [he] at hh
  have hprod := (le_div_iff₀ (by positivity : 0 < C+1)).mp hh
  have hroot : Real.sqrt x ≤ x := by
    apply (Real.sqrt_le_left hxpos.le).2
    nlinarith
  exact (show C*(1+Real.log x)^K ≤ Real.sqrt x from by
    nlinarith only [hprod,pow_nonneg hlog K]).trans hroot

/-- The ambient window and its sixfold enlargement have polynomial cardinality of arbitrarily
small fixed degree; the same holds for the summed squared distance from their centre. -/
theorem window_budget :
    ∃ T : ℝ, 1 < T ∧ ∀ b ≥ T,
      ((2*spinRadius 1 b+1)^2 : ℝ) ≤ b ∧
      ((2*(6*spinRadius 1 b)+1)^2 : ℝ) ≤ b ∧
      ∀ o : Lattice,
        (∑ y : spinWindow o (spinRadius 1 b), euclNorm (y.1-o)^2) ≤ b := by
  obtain ⟨T,hT,H⟩ := log_budget 625 (by norm_num) 40
  let T' := max T (Real.exp 1)
  refine ⟨T',hT.trans_le (le_max_left _ _),fun b hb => ?_⟩
  have hlog : 1 ≤ Real.log b := by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hb)
  let r := (spinRadius 1 b : ℝ)
  have hr : r ≤ 2*Real.log b^10 := radius_le_of_log_ge_one hlog
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hpow : 1 ≤ Real.log b^10 := one_le_pow₀ hlog
  have hN : (2*r+1)^2 ≤ 25*Real.log b^20 := by
    calc
      _ ≤ (5*Real.log b^10)^2 := by gcongr; linarith
      _ = _ := by ring
  have hP : (2*(6*r)+1)^2 ≤ 625*Real.log b^20 := by
    calc
      _ ≤ (25*Real.log b^10)^2 := by gcongr; linarith
      _ = _ := by ring
  have hB := H b ((le_max_left _ _).trans hb)
  have h20 : 625*Real.log b^20 ≤ b := by
    refine le_trans ?_ hB
    gcongr
    calc
      _ ≤ (1+Real.log b)^20 := by gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  refine ⟨?_,hP.trans h20,fun o => ?_⟩
  · exact hN.trans (by nlinarith only [h20,pow_nonneg (by linarith : 0 ≤ Real.log b) 20])
  calc
    _ ≤ ∑ _y : spinWindow o (spinRadius 1 b), (2*r)^2 := by
      apply Finset.sum_le_sum
      intro y _
      exact pow_le_pow_left₀ (by unfold euclNorm; positivity) (window_distance y) _
    _ = (2*r+1)^2*(2*r)^2 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,window_card,nsmul_eq_mul]
      push_cast
      rfl
    _ ≤ (25*Real.log b^20)*(16*Real.log b^20) := by
      gcongr
      calc
        _ ≤ (4*Real.log b^10)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = _ := by ring
    _ ≤ 625*(1+Real.log b)^40 := by
      calc
        _ = 400*Real.log b^40 := by ring
        _ ≤ _ := by gcongr <;> linarith
    _ ≤ b := hB

/-- Comparable strengths have the same inverse-power bounds, with one spare power
absorbing any fixed comparison factor. -/
theorem inverse_budget (M : ℝ) (hM : 0 < M) :
    ∃ T : ℝ, 1 < T ∧ ∀ x ≥ T, ∀ b ≥ x/4,
      b^(-M) ≤ x^(1-M) := by
  refine ⟨max 2 (4^M),by linarith [le_max_left (2:ℝ) (4^M)],?_⟩
  intro x hx b hb
  have hxpos : 0 < x := by linarith [le_max_left (2:ℝ) (4^M)]
  have h := Real.rpow_le_rpow_of_nonpos (show 0 < x/4 by positivity) hb (neg_nonpos.mpr hM.le)
  rw [Real.div_rpow hxpos.le (by norm_num),Real.rpow_neg (by norm_num : 0 ≤ (4:ℝ)),
    div_inv_eq_mul] at h
  refine h.trans ?_
  calc
    _ ≤ x^(-M)*x := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) (by positivity)
    _ = _ := by
      nth_rw 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hxpos]
      congr 1
      ring

/-- A fixed polynomial loss is absorbed in the excess inverse-stiffness accuracy. -/
theorem step_budget {x b C Cd a A U U' B N P T S M : ℝ}
    (hx : 2 ≤ x) (hb₀ : 0 ≤ b) (_hC : 0 ≤ C) (hCd : 0 ≤ Cd) (hA : 0 ≤ A)
    (hU : 0 ≤ U) (_hU' : 0 ≤ U') (hB : 0 ≤ B) (hN : 0 ≤ N) (hP : 0 ≤ P)
    (hT : 0 ≤ T) (_hM : 2 < M)
    (hC' : C ≤ x) (hCd' : Cd ≤ x) (ha' : |a| ≤ x^5) (hA' : A ≤ x)
    (hU₁ : U ≤ x^6) (hU₂ : U' ≤ x^6) (hB' : B ≤ x^7)
    (hN' : N ≤ x^2) (hP' : P ≤ x^2) (hT' : T ≤ x^(-M-29))
    (hS : x^(M+30) ≤ S) (hb : b^(-(M+30)) ≤ x^(-M-29)) :
    C*(Real.sqrt (Cd*N*B*(N*B))*P/S + Cd*b^(-(M+30))*(U+B)) +
      (U+|a| * A+U')*T ≤ x^(-M-3) := by
  have hxpos : 0 < x := by linarith
  have hSpos : 0 < S := (Real.rpow_pos_of_pos hxpos _).trans_le hS
  have hroot : Real.sqrt (Cd*N*B*(N*B)) ≤ x^10 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc
      _ ≤ x*x^2*x^7*(x^2*x^7) := by gcongr
      _ ≤ (x^10)^2 := by
        rw [show x*x^2*x^7*(x^2*x^7) = x^19 by ring,← pow_mul]
        exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hU7 : U ≤ x^7 := hU₁.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsum : U+B ≤ 2*x^7 := by linarith
  have hsum' : U+|a| * A+U' ≤ 3*x^6 := by
    have h := mul_le_mul ha' hA' hA (by positivity : 0 ≤ x^5)
    nlinarith only [h,hU₁,hU₂]
  have h₁ := div_le_div_of_nonneg_left (show 0 ≤ x^10*x^2 by positivity)
    (Real.rpow_pos_of_pos hxpos (M+30)) hS
  have hcalc : x^10*x^2 / x^(M+30) = x^(-M-18) := by
    rw [← pow_add,← Real.rpow_natCast,← Real.rpow_sub hxpos]
    norm_num
    congr 1
    ring
  have h₂ : Cd*b^(-(M+30))*(U+B) ≤ x*x^(-M-29)*(2*x^7) := by
    gcongr
  have h₃ : Real.sqrt (Cd*N*B*(N*B))*P/S ≤ x^(-M-18) :=
    (div_le_div_of_nonneg_right (mul_le_mul hroot hP' hP (by positivity)) hSpos.le).trans
      (h₁.trans_eq hcalc)
  have h₄ : C*(Real.sqrt (Cd*N*B*(N*B))*P/S + Cd*b^(-(M+30))*(U+B)) ≤
      x*(x^(-M-18)+x*x^(-M-29)*(2*x^7)) := by
    gcongr
  calc
    _ ≤ x*(x^(-M-18)+x*x^(-M-29)*(2*x^7)) + (3*x^6)*x^(-M-29) :=
      add_le_add h₄ (mul_le_mul hsum' hT' hT (by positivity))
    _ = x^(-M-17)+2*x^(-M-20)+3*x^(-M-23) := by
      have he (n : ℕ) (a : ℝ) : x^n*x^a = x^((n:ℝ)+a) := by
        rw [Real.rpow_add hxpos,Real.rpow_natCast]
      calc
        _ = x^1*x^(-M-18)+2*(x^9*x^(-M-29))+3*(x^6*x^(-M-29)) := by ring
        _ = _ := by
          rw [he,he,he]
          norm_num
          congr 2 <;> ring
    _ ≤ 6*x^(-M-6) := by
      have h₁' := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
        (show -M-17 ≤ -M-6 by linarith)
      have h₂' := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
        (show -M-20 ≤ -M-6 by linarith)
      have h₃' := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
        (show -M-23 ≤ -M-6 by linarith)
      linarith
    _ ≤ x^3*x^(-M-6) := by
      gcongr
      nlinarith only [hx,pow_nonneg (by linarith : 0 ≤ x-2) 3,
        sq_nonneg (x-2)]
    _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_add hxpos]; congr 1; norm_num; ring

/-- Reference errors are smaller than the target order after restoring the coefficients. -/
theorem reference_budget {x M v C B S : ℝ} (hx : 2 ≤ x) (_hM : 2 < M)
    (hv : 1/2 ≤ v) (hC : 0 ≤ C) (hC' : C ≤ x) (hB : 1 ≤ B)
    (hS : x^(M+30) ≤ S) (hInv : B^(-(M+30)) ≤ x^(-M-29)) :
    v⁻¹ * (C*((Real.sqrt B)⁻¹/S+B^(-(M+30)))) ≤ x^(-M-9) := by
  have hxpos : 0 < x := by linarith
  have hvpos : 0 < v := by linarith
  have hSpos : 0 < S := (Real.rpow_pos_of_pos hxpos _).trans_le hS
  have hv₂ : v⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hvpos).2 (by linarith)
  have hroot : (Real.sqrt B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hB)
  have hdiv : (Real.sqrt B)⁻¹/S ≤ x^(-M-29) := by
    calc
      _ ≤ 1/(x^(M+30)) := (div_le_div_of_nonneg_right hroot hSpos.le).trans
        (div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hxpos _) hS)
      _ = x^(-(M+30)) := by rw [one_div,Real.rpow_neg hxpos.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc
    _ ≤ 2*(x*(2*x^(-M-29))) := by
      apply mul_le_mul hv₂ _ (by positivity) (by norm_num)
      apply mul_le_mul hC' _ (by positivity) hxpos.le
      linarith only [hInv,hdiv]
    _ = 4*(x*x^(-M-29)) := by ring
    _ = 4*x^(-M-28) := by
      rw [show x*x^(-M-29) = x^((1:ℝ)+(-M-29)) by
        rw [Real.rpow_add hxpos,Real.rpow_one]]
      congr 2
      ring
    _ ≤ x^2*x^(-M-28) := mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) = 2^2).le.trans (pow_le_pow_left₀ (by norm_num) hx 2)) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_natCast,← Real.rpow_add hxpos]
      norm_num
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

end SigmaModel.MobRadialBounds
