module

public import SigmaModel.Statements.Exp.Scales

/-! The large-height bounds used in `FarPrediction` (L1306–L1311, L1395). -/

public section

namespace SigmaModel.FarPrediction

variable (X : StepData)

theorem large_tail {K a C : ℝ} (hK : 1 ≤ K) (h : X.IsLarge 20 K)
    (_hC : 0 ≤ C) (hCK : 4 * C ≤ K) (ha : K⁻¹ ≤ a) :
    C * Real.exp (-a * X.M) ≤ X.u ^ 2 := by
  have hK₀ : 0 < K := by linarith
  have hb := h.normal.strength
  have hb₀ : 0 < X.b := by linarith
  have hu := h.ratioU.1
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have heq : X.eps ^ 2 * X.b = 1 := by
    unfold StepData.eps
    rw [inv_pow, Real.sq_sqrt hb₀.le, inv_mul_cancel₀ hb₀.ne']
  have hle : X.eps ≤ 2 * X.u :=
    (le_mul_of_one_le_right he h.one_le_p).trans h.window.1
  have hsq : X.eps ^ 2 ≤ (2 * X.u) ^ 2 := pow_le_pow_left₀ he hle 2
  have huB : 1 ≤ 4 * X.u ^ 2 * X.b := by
    nlinarith [mul_le_mul_of_nonneg_right hsq hb₀.le, heq]
  have hbig := h.normal.big
  have hpow : X.b ≤ X.b ^ 20 := le_self_pow₀ hb (by norm_num)
  have hpow' : 1 ≤ X.big ^ 20 := one_le_pow₀ hbig
  have hprod : X.b ≤ X.big ^ 20 * X.b ^ 20 :=
    hpow.trans (le_mul_of_one_le_left (by positivity) hpow')
  have hmul := mul_le_mul_of_nonneg_left hprod hK₀.le
  rw [← mul_assoc] at hmul
  have ht := (mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg (-(X.M : ℝ) / K))).trans
    h.tail
  have hrate : -a * (X.M : ℝ) ≤ -(X.M : ℝ) / K := by
    rw [div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) X.M)]
  have hExp := Real.exp_le_exp.mpr hrate
  have ht' : (4 * C) * X.b * Real.exp (-a * X.M) ≤ 1 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right hCK hb₀.le) hExp
      (Real.exp_nonneg _) (by positivity)).trans ht
  have htail : 4 * (C * Real.exp (-a * X.M)) * X.b ≤ 1 := by
    convert ht' using 1
    ring
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 4 * X.b)
  nlinarith only [htail, huB]

theorem large_delta {K C : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) (h : X.IsLarge 20 K) :
    K * (64 * C * (X.u' * (1 + (X.M : ℝ)) ^ 8)) ≤ 256 * C := by
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hp : 0 ≤ X.p := by linarith [h.one_le_p]
  have hbig := h.normal.big
  have hbig' : 1 + (X.M : ℝ) ≤ X.big := by unfold StepData.big; linarith
  have hp' : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hu : X.u' ≤ 4 * (X.eps * X.p) := by linarith [h.ratioU.2.2, h.window.2]
  have hpow : X.big ^ 9 ≤ X.big ^ 20 := pow_le_pow_right₀ hbig (by norm_num)
  calc
    _ ≤ K * (64 * C * ((4 * (X.eps * X.p)) * X.big ^ 8)) := by gcongr
    _ ≤ K * (64 * C * ((4 * (X.eps * X.big)) * X.big ^ 8)) := by gcongr
    _ = 256 * C * (K * X.big ^ 9 * X.eps) := by ring
    _ ≤ 256 * C * (K * X.big ^ 20 * X.eps) := by gcongr
    _ ≤ _ := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left h.small (by positivity : 0 ≤ 256 * C)

theorem range_lower : (X.M : ℝ) / 100000 - 1 ≤ X.range := by
  have h := Nat.mod_add_div X.M (10 ^ 5)
  have hmod := Nat.mod_lt X.M (by decide : 0 < 10 ^ 5)
  change X.M % 100000 + 100000 * X.range = X.M at h
  have h' : ((X.M % 100000 : ℕ) : ℝ) + 100000 * (X.range : ℝ) = X.M := by exact_mod_cast h
  have hm : ((X.M % 100000 : ℕ) : ℝ) < 100000 := by exact_mod_cast hmod
  linarith

theorem cutRange_lower : (X.M : ℝ) / 1000000 - 1 ≤ cutRange X.M := by
  have h := Nat.mod_add_div X.M (1000000)
  have hm := Nat.mod_lt X.M (by decide : 0 < 1000000)
  have he : cutRange X.M = X.M / 1000000 := by
    unfold cutRange
    rw [Nat.div_div_eq_div_mul]
    norm_num
  have h' : ((X.M % 1000000 : ℕ) : ℝ) + 1000000 * ((X.M / 1000000 : ℕ) : ℝ) = X.M := by
    exact_mod_cast h
  have hm' : ((X.M % 1000000 : ℕ) : ℝ) < 1000000 := by exact_mod_cast hm
  rw [he]
  linarith

@[expose] def deltaScale (X : StepData) (C : ℝ) : ℝ :=
  64 * C * (X.u' * (1 + (X.M : ℝ)) ^ 8)

@[expose] noncomputable def cutError (X : StepData) (c B : ℝ) : ℝ :=
  B * Real.exp (-c * ((cutRange X.M : ℝ) / X.g.side - 1))

structure ComparisonScales (X : StepData) (R C Cμ c B cw Cw a T r₀ : ℝ) : Prop where
  geometry : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M
  window : r₀ ≤ X.range
  delta_pos : 0 ≤ deltaScale X C
  delta_small : deltaScale X C ≤ 1
  delta_mean : (R + 1) * deltaScale X C ≤ 1
  chart : Cμ * deltaScale X C ≤ 1 / 16
  upper : deltaScale X C ≤ 128 * C * X.big ^ 8 * X.u
  cut : (4 + 4 * R) * cutError X c B ≤ (deltaScale X C) ^ 2
  defect : Cw * Real.exp (-cw * X.range) ≤ (deltaScale X C) ^ 2
  exterior : T * Real.exp (-(a / 2) * (X.M / (4 * (X.g.side : ℝ)) - 1)) ≤ X.u ^ 2

private theorem inv_le_ratio {K a d : ℝ} (hK : 0 < K) (ha : 0 < a) (hd : 0 < d)
    (h : d / a ≤ K) : K⁻¹ ≤ a / d := by
  apply (le_div_iff₀ hd).mpr
  rw [inv_mul_le_iff₀ hK]
  exact (div_le_iff₀ ha).mp h

theorem comparison_scales (L : ℕ) (R C Cμ c B cw Cw a T r₀ : ℝ)
    (hR : 1 ≤ R) (hC : 1 ≤ C) (hμ : 0 ≤ Cμ) (hc : 0 < c) (hB : 0 ≤ B)
    (hcw : 0 < cw) (hCw : 0 ≤ Cw) (ha : 0 < a) (hT : 0 ≤ T) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ X : StepData, 1 ≤ X.g.side →
      X.g.side ≤ 5 * L → X.IsLarge 20 K →
      ComparisonScales X R C Cμ c B cw Cw a T r₀ := by
  let A := (4 + 4 * R) * B * Real.exp (2 * c)
  let D := Cw * Real.exp cw
  let E := T * Real.exp (a / 2)
  let ks : Fin 9 → ℝ := ![1000 * (5 * (L : ℝ) + 2), 100000 * (max r₀ 0 + 1),
    5000000 * L / c, 100000 / cw, 40 * L / a, 4 * A, 4 * D, 4 * E,
    256 * C * (1 + R + 16 * Cμ)]
  let K := 1 + ∑ i : Fin 9, max 0 (ks i)
  have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => le_max_left _ _)
  have hK₀ : 0 < K := by linarith
  have hk (i : Fin 9) : ks i ≤ K := by
    refine (le_max_right 0 (ks i)).trans ?_
    have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => le_max_left 0 (ks j))
      (Finset.mem_univ i)
    dsimp [K]
    linarith
  refine ⟨K, hK, fun X hside hL h => ?_⟩
  have hside₁ : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hside
  have hside₀ : (0 : ℝ) < X.g.side := by linarith
  have hsideL : (X.g.side : ℝ) ≤ 5 * L := by exact_mod_cast hL
  have hu' : 0 < X.u' := h.ratioU.1.trans_le h.ratioU.2.1
  have hδ : 0 ≤ deltaScale X C := by unfold deltaScale; positivity
  have hδK := large_delta X hK hC h
  change K * deltaScale X C ≤ 256 * C at hδK
  have hcoeff : 256 * C * (1 + R + 16 * Cμ) ≤ K := hk 8
  have hδs : (1 + R + 16 * Cμ) * deltaScale X C ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 256 * C)
    calc
      _ = (256 * C * (1 + R + 16 * Cμ)) * deltaScale X C := by ring
      _ ≤ K * deltaScale X C := mul_le_mul_of_nonneg_right hcoeff hδ
      _ ≤ _ := by simpa using hδK
  have hδ₁ : deltaScale X C ≤ 1 := by
    exact (le_mul_of_one_le_left hδ (by linarith)).trans hδs
  have hδR : (R + 1) * deltaScale X C ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (by linarith) hδ).trans hδs
  have hδμ : Cμ * deltaScale X C ≤ 1 / 16 := by
    have h' := (mul_le_mul_of_nonneg_right
      (show 16 * Cμ ≤ 1 + R + 16 * Cμ by linarith) hδ).trans hδs
    linarith
  have hδu : X.u ≤ deltaScale X C := by
    unfold deltaScale
    have hp : 1 ≤ (1 + (X.M : ℝ)) ^ 8 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) X.M])
    calc
      _ ≤ X.u' := h.ratioU.2.1
      _ ≤ X.u' * (1 + (X.M : ℝ)) ^ 8 := le_mul_of_one_le_right
        (h.ratioU.1.le.trans h.ratioU.2.1) hp
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  have hδsq : X.u ^ 2 ≤ (deltaScale X C) ^ 2 :=
    pow_le_pow_left₀ h.ratioU.1.le hδu 2
  have hgeom : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M := by
    have h0 : 1000 * (5 * (L : ℝ) + 2) ≤ K := hk 0
    linarith [h.range.1]
  have hwin : r₀ ≤ X.range := by
    have h1 : 100000 * (max r₀ 0 + 1) ≤ K := hk 1
    linarith [h.range.1, range_lower X, le_max_left r₀ 0]
  have hδupper : deltaScale X C ≤ 128 * C * X.big ^ 8 * X.u := by
    have hbig : 1 + (X.M : ℝ) ≤ X.big := by
      unfold StepData.big
      linarith [h.one_le_p]
    unfold deltaScale
    calc
      _ ≤ 64 * C * ((2 * X.u) * X.big ^ 8) := by
        have hratio := h.ratioU.2.2
        have hu := h.ratioU.1
        gcongr
      _ = _ := by ring
  refine ⟨hgeom, hwin, hδ, hδ₁, hδR, hδμ, hδupper, ?_, ?_, ?_⟩
  · have hka : 1000000 * (X.g.side : ℝ) / c ≤ K := by
      have hk' : 5000000 * (L : ℝ) / c ≤ K := hk 2
      exact (div_le_div_of_nonneg_right (by linarith) hc.le).trans hk'
    have hrate := inv_le_ratio hK₀ hc (by positivity : 0 < 1000000 * (X.g.side : ℝ)) hka
    have hpref : 4 * A ≤ K := hk 5
    have htail := large_tail X hK h (C := A) (by dsimp [A]; positivity) hpref hrate
    refine le_trans ?_ (htail.trans hδsq)
    unfold cutError
    dsimp [A]
    have hdist : (X.M : ℝ) / (1000000 * X.g.side) - 2 ≤
        (cutRange X.M : ℝ) / X.g.side - 1 := by
      rw [← div_div]
      have hdiv := div_le_div_of_nonneg_right (cutRange_lower X) hside₀.le
      rw [sub_div] at hdiv
      linarith [div_le_self (zero_le_one' ℝ) hside₁]
    have hexp : Real.exp (-c * ((cutRange X.M : ℝ) / X.g.side - 1)) ≤
        Real.exp (2 * c) * Real.exp (-(c / (1000000 * X.g.side)) * X.M) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have he := mul_le_mul_of_nonneg_left hdist hc.le
      have hEq : c * ((X.M : ℝ) / (1000000 * X.g.side)) =
          c / (1000000 * X.g.side) * X.M := by ring
      linarith only [he, hEq]
    calc
      _ = ((4 + 4 * R) * B) * Real.exp (-c * ((cutRange X.M : ℝ) / X.g.side - 1)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
  · have hrate := inv_le_ratio hK₀ hcw (by norm_num : 0 < (100000 : ℝ)) (hk 3)
    have hpref : 4 * D ≤ K := hk 6
    have htail := large_tail X hK h (C := D) (by dsimp [D]; positivity) hpref hrate
    refine le_trans ?_ (htail.trans hδsq)
    dsimp [D]
    have hexp : Real.exp (-cw * X.range) ≤
        Real.exp cw * Real.exp (-(cw / 100000) * X.M) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (range_lower X) hcw.le]
    exact (mul_le_mul_of_nonneg_left hexp hCw).trans_eq (by ring)
  · have hka : 8 * (X.g.side : ℝ) / a ≤ K := by
      have hk' : 40 * (L : ℝ) / a ≤ K := hk 4
      exact (div_le_div_of_nonneg_right (by linarith) ha.le).trans hk'
    have hrate := inv_le_ratio hK₀ ha (by positivity : 0 < 8 * (X.g.side : ℝ)) hka
    have hpref : 4 * E ≤ K := hk 7
    have htail := large_tail X hK h (C := E) (by dsimp [E]; positivity) hpref hrate
    refine le_trans ?_ htail
    dsimp [E]
    rw [mul_assoc, ← Real.exp_add]
    have he : -(a / 2) * (X.M / (4 * (X.g.side : ℝ)) - 1) =
        a / 2 + -(a / (8 * (X.g.side : ℝ))) * X.M := by
      field_simp
      ring
    rw [he]

end SigmaModel.FarPrediction
