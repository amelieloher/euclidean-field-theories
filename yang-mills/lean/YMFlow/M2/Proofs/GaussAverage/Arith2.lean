module

public import YMFlow.M2.Proofs.GaussAverage.Arith
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Series.Series02

/-!
# l.gaussaverage, helper: the final arithmetic, part 2 (09:38)

The factor of the near tuples, the far tuples and the bad event as powers of `B = 1 + log β` times powers of
`β`, and the final bound `C β^{-u+ε}`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- `X B^q β^a ≤ X (1 + 2q/ε)^q β^{-u+ε}` for `a ≤ -u + ε/2`. -/
theorem term_le {β X q a u ε : ℝ} (hβ : 1 ≤ β) (hX : 0 ≤ X) (hq : 0 ≤ q) (hε : 0 < ε)
    (ha : a ≤ -u + ε / 2) :
    X * (1 + Real.log β) ^ q * β ^ a ≤ X * (1 + q / (ε / 2)) ^ q * β ^ (-u + ε) := by
  have hβ0 : 0 < β := by linarith
  have h1 := polylog_le hβ hq (half_pos hε)
  calc X * (1 + Real.log β) ^ q * β ^ a ≤ X * ((1 + q / (ε / 2)) ^ q * β ^ (ε / 2)) * β ^ a := by
        gcongr
    _ = X * (1 + q / (ε / 2)) ^ q * β ^ (a + ε / 2) := by rw [Real.rpow_add hβ0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ (by linarith))
        (by have := Real.rpow_nonneg (show (0:ℝ) ≤ 1 + q / (ε / 2) by positivity) q; positivity)

/-- `(K B³)^p = K^p B^{3p}`. -/
theorem mul_cube_rpow {K B p : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) :
    (K * B ^ 3) ^ p = K ^ p * B ^ (3 * p) := by
  rw [Real.mul_rpow hK (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hB]
  norm_num

variable {c₀ C₀ u β : ℝ}

/-- **The factor of the near tuples**: `Q ≤ 16 (K_R B³)^{8+D}`. -/
theorem Qn_le (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hu : 0 ≤ u) (hβ : 3 ≤ β) {D : ℝ} (hD : 0 ≤ D) :
    Qn (Rr c₀ C₀ u β) D ≤
      16 * ((2 * Wc C₀ u / c₀ + 3) * (1 + Real.log β) ^ 3) ^ (8 + D) := by
  set R := Rr c₀ C₀ u β
  have hR1 : (1 : ℝ) ≤ 2 * R + 1 := by have := Nat.cast_nonneg (α := ℝ) R; linarith
  have h2 := two_R_le hc₀ hC₀ hu hβ
  unfold Qn
  have e1 : (((4 * (2 * R + 1) ^ 4 : ℕ) : ℝ)) ^ 2 * (1 + 2 * (R : ℝ)) ^ D =
      16 * (2 * (R : ℝ) + 1) ^ (8 + D) := by
    rw [Real.rpow_add (by linarith), show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    rw [show 1 + 2 * (R : ℝ) = 2 * R + 1 by ring]
    ring
  rw [e1]
  gcongr

/-- `Kp(c₀/(2L), D) ≤ n! (8/c₀)^n e^{c₀/8} B^{2n}`. -/
theorem Kp_le (hc₀ : 0 < c₀) (hβ : 3 ≤ β) (D : ℝ) :
    Kp (c₀ / (1 + Real.log β ^ 2) / 2) D ≤
      (⌈D⌉₊.factorial : ℝ) * (8 / c₀) ^ ⌈D⌉₊ * Real.exp (c₀ / 8) * (1 + Real.log β) ^ (2 * ⌈D⌉₊) := by
  have hl := Lib.Gaussian.one_le_log hβ
  set L := 1 + Real.log β ^ 2
  have hL1 : 1 ≤ L := by simp only [L]; nlinarith
  have hLB : L ≤ (1 + Real.log β) ^ 2 := by simp only [L]; nlinarith
  unfold Kp
  have e1 : 4 / (c₀ / L / 2) = 8 / c₀ * L := by field_simp; ring
  rw [e1, mul_pow, pow_mul]
  have h1 : Real.exp (c₀ / L / 2 / 4) ≤ Real.exp (c₀ / 8) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_div, div_div, div_le_div_iff_of_pos_left hc₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : L ^ ⌈D⌉₊ ≤ ((1 + Real.log β) ^ 2) ^ ⌈D⌉₊ := pow_le_pow_left₀ (by positivity) hLB _
  have := Real.exp_pos (c₀ / L / 2 / 4)
  calc (⌈D⌉₊.factorial : ℝ) * ((8 / c₀) ^ ⌈D⌉₊ * L ^ ⌈D⌉₊) * Real.exp (c₀ / L / 2 / 4) ≤
      (⌈D⌉₊.factorial : ℝ) * ((8 / c₀) ^ ⌈D⌉₊ * ((1 + Real.log β) ^ 2) ^ ⌈D⌉₊) * Real.exp (c₀ / 8) := by
        gcongr
    _ = _ := by ring

/-- The constant `P₂` of `Sρ`. -/
@[expose] def P2 (c₀ : ℝ) : ℝ := 24 * (32 / c₀) ^ 4 * Real.exp (c₀ / 32) * 4 * (1 + 32 / c₀)

/-- `Sρ(c₀/(8L)) ≤ P₂ B^{10}`. -/
theorem Sρ_le (hc₀ : 0 < c₀) (hβ : 3 ≤ β) :
    Lib.Series.Sρ (c₀ / (1 + Real.log β ^ 2) / 8) ≤ P2 c₀ * (1 + Real.log β) ^ 10 := by
  have hl := Lib.Gaussian.one_le_log hβ
  set L := 1 + Real.log β ^ 2
  have hL1 : 1 ≤ L := by simp only [L]; nlinarith
  have hLB : L ≤ (1 + Real.log β) ^ 2 := by simp only [L]; nlinarith
  set y := c₀ / L / 8
  have hy : 0 < y := by positivity
  unfold Lib.Series.Sρ P2
  have hc4 : ⌈(4 : ℝ)⌉₊ = 4 := by norm_num
  rw [hc4]
  have e1 : 4 / y = 32 / c₀ * L := by simp only [y]; field_simp; ring
  have h1 : Real.exp (y / 4) ≤ Real.exp (c₀ / 32) := by
    refine Real.exp_le_exp.2 ?_
    simp only [y]
    rw [div_div, div_div, div_le_div_iff_of_pos_left hc₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 := Lib.Series.inv_one_sub_exp_le hy
  have h3 : 1 + 4 / y ≤ (1 + 32 / c₀) * L := by
    rw [e1]; nlinarith [show 0 ≤ 32 / c₀ by positivity]
  have h4 : L ^ 4 * L ≤ (1 + Real.log β) ^ 10 := by
    calc L ^ 4 * L = L ^ 5 := by ring
      _ ≤ ((1 + Real.log β) ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) hLB 5
      _ = _ := by ring
  have hpos : 0 ≤ (1 - Real.exp (-(y / 4)))⁻¹ := by
    have : Real.exp (-(y / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact inv_nonneg.2 (by linarith)
  rw [e1, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
  calc (Nat.factorial 4 : ℝ) * (32 / c₀ * L) ^ 4 * Real.exp (y / 4) * 4 * (1 - Real.exp (-(y / 4)))⁻¹ ≤
      24 * ((32 / c₀) ^ 4 * L ^ 4) * Real.exp (c₀ / 32) * 4 * ((1 + 32 / c₀) * L) := by
        rw [mul_pow]
        have : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [this]
        gcongr
        exact h2.trans h3
    _ = 24 * (32 / c₀) ^ 4 * Real.exp (c₀ / 32) * 4 * (1 + 32 / c₀) * (L ^ 4 * L) := by ring
    _ ≤ _ := by gcongr

/-- **The far tuples**: `farB ≤ C₀ P₃ B^{2n+20} β^{C₀ - W/2}`. -/
theorem farB_le (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hβ : 3 ≤ β) (D : ℝ) :
    farB c₀ C₀ β D (Rr c₀ C₀ u β) ≤
      C₀ * ((⌈D⌉₊.factorial : ℝ) * (8 / c₀) ^ ⌈D⌉₊ * Real.exp (c₀ / 8) * max 1 (P2 c₀) ^ 2) *
        (1 + Real.log β) ^ ((2 * ⌈D⌉₊ + 20 : ℕ) : ℝ) * β ^ (C₀ - Wc C₀ u / 2) := by
  have hβ0 : 0 < β := by linarith
  have hl := Lib.Gaussian.one_le_log hβ
  have hB : 1 ≤ 1 + Real.log β := by linarith
  have h1 := exp_R_le (C₀ := C₀) (u := u) hc₀ hβ
  have h2 := Kp_le hc₀ hβ D
  have h3 := Sρ_le hc₀ hβ
  have h4 : max 1 (Lib.Series.Sρ (c₀ / (1 + Real.log β ^ 2) / 8)) ≤ max 1 (P2 c₀) * (1 + Real.log β) ^ 10 := by
    refine max_le ?_ (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hB)
  have hK := Kp_nonneg (a := c₀ / (1 + Real.log β ^ 2) / 2) (by positivity) D
  unfold farB
  rw [Real.rpow_natCast, sub_eq_add_neg, Real.rpow_add hβ0]
  calc C₀ * β ^ C₀ * Real.exp (-(c₀ / (1 + Real.log β ^ 2) * (Rr c₀ C₀ u β : ℝ) / 2)) *
        Kp (c₀ / (1 + Real.log β ^ 2) / 2) D * max 1 (Lib.Series.Sρ (c₀ / (1 + Real.log β ^ 2) / 8)) ^ 2 ≤
      C₀ * β ^ C₀ * β ^ (-(Wc C₀ u / 2)) *
        ((⌈D⌉₊.factorial : ℝ) * (8 / c₀) ^ ⌈D⌉₊ * Real.exp (c₀ / 8) * (1 + Real.log β) ^ (2 * ⌈D⌉₊)) *
        (max 1 (P2 c₀) * (1 + Real.log β) ^ 10) ^ 2 := by
        have := Real.rpow_nonneg hβ0.le C₀
        gcongr
    _ = _ := by ring

/-- The constant of the bad event. -/
@[expose] def P4 (N : ℕ) (c₀ C₀ u V : ℝ) : ℝ :=
  Real.sqrt (8 * Fintype.card (LieIdx N) * (2 * Wc C₀ u / c₀ + 3) ^ 4 *
    Real.exp (Wc C₀ u ^ 2 / (4 * (1 / (8 * Lib.Misc.nn N ^ 2 * V)))))

/-- **The bad event**: `τ^{1/2} ≤ P₄ B^6 β^{-W/2}` when `t ≥ ℓ/2`. -/
theorem tau_le (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hu : 0 ≤ u) (hβ : 3 ≤ β) {V t : ℝ} (hV : 0 < V)
    (ht : Real.log β / 2 ≤ t) :
    tauB N (Rr c₀ C₀ u β) V t ^ ((1 : ℝ) / 2) ≤
      P4 N c₀ C₀ u V * (1 + Real.log β) ^ 6 * β ^ (-(Wc C₀ u / 2)) := by
  have hβ0 : 0 < β := by linarith
  have hl := Lib.Gaussian.one_le_log hβ
  have hκ := Lib.Gaussian.κN_pos N
  set W := Wc C₀ u
  set ρ' := 1 / (8 * Lib.Misc.nn N ^ 2 * V)
  have hρ' : 0 < ρ' := by positivity
  set KR := 2 * W / c₀ + 3
  have hKR : 0 ≤ KR := by have := W_pos (C₀ := C₀) (u := u) hC₀ hu; positivity
  have h2R := two_R_le (u := u) hc₀ hC₀ hu hβ
  have hexp : Real.exp (-((t / Lib.Misc.nn N) ^ 2 / (2 * V))) ≤ Real.exp (W ^ 2 / (4 * ρ')) * β ^ (-W) := by
    refine le_trans (Real.exp_le_exp.2 ?_) (Lib.Gaussian.exp_neg_sq_le hρ' hβ0)
    have h1 : Real.log β ^ 2 / 4 ≤ t ^ 2 := by nlinarith
    have e : (t / Lib.Misc.nn N) ^ 2 / (2 * V) = t ^ 2 / (2 * Lib.Misc.nn N ^ 2 * V) := by field_simp
    rw [e, neg_le_neg_iff]
    simp only [ρ']
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (Lib.Misc.nn N), mul_pos (mul_pos hκ hκ) hV]
  have hτ : tauB N (Rr c₀ C₀ u β) V t ≤
      (P4 N c₀ C₀ u V * (1 + Real.log β) ^ 6 * β ^ (-(W / 2))) ^ 2 := by
    have hsq : P4 N c₀ C₀ u V ^ 2 = 8 * Fintype.card (LieIdx N) * KR ^ 4 * Real.exp (W ^ 2 / (4 * ρ')) :=
      Real.sq_sqrt (by positivity)
    have hb : (β ^ (-(W / 2))) ^ 2 = β ^ (-W) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]; norm_num
    rw [mul_pow, mul_pow, hsq, hb]
    unfold tauB
    have hR4 : (2 * (Rr c₀ C₀ u β : ℝ) + 1) ^ 4 ≤ (KR * (1 + Real.log β) ^ 3) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2R 4
    have := Real.exp_pos (-((t / Lib.Misc.nn N) ^ 2 / (2 * V)))
    calc 4 * (2 * (Rr c₀ C₀ u β : ℝ) + 1) ^ 4 * Fintype.card (LieIdx N) *
          (2 * Real.exp (-((t / Lib.Misc.nn N) ^ 2 / (2 * V)))) ≤
        4 * (KR * (1 + Real.log β) ^ 3) ^ 4 * Fintype.card (LieIdx N) *
          (2 * (Real.exp (W ^ 2 / (4 * ρ')) * β ^ (-W))) := by gcongr
      _ = _ := by ring
  calc tauB N (Rr c₀ C₀ u β) V t ^ ((1 : ℝ) / 2) ≤
      ((P4 N c₀ C₀ u V * (1 + Real.log β) ^ 6 * β ^ (-(W / 2))) ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (tauB_nonneg _ _ _ _) hτ (by norm_num)
    _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by unfold P4; positivity)]
        norm_num

/-- The final constant. -/
@[expose] def Cfin (N : ℕ) (c₀ C₀ u ε D V CRp : ℝ) : ℝ :=
  let KR := 2 * Wc C₀ u / c₀ + 3
  let q1 := 3 * (8 + D)
  let q4 : ℝ := ((2 * ⌈D⌉₊ + 20 : ℕ) : ℝ)
  16 * KR ^ (8 + D) * CRp * (1 + q1 / (ε / 2)) ^ q1 +
    32 * KR ^ (8 + D) * C₀ * (1 + q1 / (ε / 2)) ^ q1 +
    16 * KR ^ (8 + D) * C₀ * P4 N c₀ C₀ u V * (1 + (q1 + 6) / (ε / 2)) ^ (q1 + 6) +
    C₀ * ((⌈D⌉₊.factorial : ℝ) * (8 / c₀) ^ ⌈D⌉₊ * Real.exp (c₀ / 8) * max 1 (P2 c₀) ^ 2) *
      (1 + q4 / (ε / 2)) ^ q4

/-- **The final arithmetic** of (e.gaussaverage). -/
theorem final_le (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hu : 0 ≤ u) {ε D V CRp : ℝ} (hε : 0 < ε) (hD : 0 ≤ D)
    (hV : 0 < V) (hCR : 0 ≤ CRp) (hβ : 3 ≤ β) {t : ℝ} (ht : Real.log β / 2 ≤ t) :
    Qn (Rr c₀ C₀ u β) D * (CRp * β ^ (-u + ε / 2) + 2 * Eb c₀ C₀ β (Rr c₀ C₀ u β) +
        Eb c₀ C₀ β 0 * tauB N (Rr c₀ C₀ u β) V t ^ ((1 : ℝ) / 2)) +
      farB c₀ C₀ β D (Rr c₀ C₀ u β) ≤ Cfin N c₀ C₀ u ε D V CRp * β ^ (-u + ε) := by
  have hβ0 : 0 < β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  have hl := Lib.Gaussian.one_le_log hβ
  have hB : 0 ≤ 1 + Real.log β := by linarith
  set W := Wc C₀ u
  have hW := W_pos (C₀ := C₀) (u := u) hC₀ hu
  set KR := 2 * W / c₀ + 3
  have hKR : 0 ≤ KR := by positivity
  set q1 := 3 * (8 + D)
  have hq1 : 0 ≤ q1 := by positivity
  set B := 1 + Real.log β
  have hQ := Qn_le (u := u) hc₀ hC₀ hu hβ hD
  rw [mul_cube_rpow hKR hB] at hQ
  have hER := Eb_R_le (u := u) hc₀ hC₀ hβ
  have hE0 : Eb c₀ C₀ β 0 = C₀ * β ^ C₀ := by unfold Eb; simp
  have hτ := tau_le (N := N) hc₀ hC₀ hu hβ hV ht
  have hfar := farB_le (u := u) hc₀ hC₀ hβ D
  have hP4 : 0 ≤ P4 N c₀ C₀ u V := by unfold P4; positivity
  have hτ0 := Real.rpow_nonneg (tauB_nonneg N (Rr c₀ C₀ u β) V t) ((1 : ℝ) / 2)
  have hER0 := Eb_nonneg (c := c₀) hC₀ hβ0.le (Rr c₀ C₀ u β : ℝ)
  have hbC := Real.rpow_nonneg hβ0.le C₀
  -- the four terms
  have e3 : C₀ * β ^ C₀ * (P4 N c₀ C₀ u V * B ^ 6 * β ^ (-(W / 2))) =
      C₀ * P4 N c₀ C₀ u V * B ^ (6 : ℝ) * β ^ (C₀ - W / 2) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sub_eq_add_neg,
      Real.rpow_add hβ0]; ring
  have hexp1 : C₀ - W ≤ -u + ε / 2 := by simp only [W, Wc]; linarith
  have hexp2 : C₀ - W / 2 ≤ -u + ε / 2 := by simp only [W, Wc]; linarith
  have h1 := term_le (X := 16 * KR ^ (8 + D) * CRp) hβ1 (by positivity) hq1 hε (le_refl (-u + ε / 2))
  have h2 := term_le (X := 32 * KR ^ (8 + D) * C₀) hβ1 (by positivity) hq1 hε hexp1
  have h3 := term_le (X := 16 * KR ^ (8 + D) * C₀ * P4 N c₀ C₀ u V) hβ1 (by positivity)
    (by positivity : 0 ≤ q1 + 6) hε hexp2
  have h4 := term_le (X := C₀ * ((⌈D⌉₊.factorial : ℝ) * (8 / c₀) ^ ⌈D⌉₊ * Real.exp (c₀ / 8) *
    max 1 (P2 c₀) ^ 2)) hβ1 (by positivity) (q := ((2 * ⌈D⌉₊ + 20 : ℕ) : ℝ)) (Nat.cast_nonneg _) hε hexp2
  have hY : 0 ≤ KR ^ (8 + D) * B ^ q1 := by positivity
  calc Qn (Rr c₀ C₀ u β) D * (CRp * β ^ (-u + ε / 2) + 2 * Eb c₀ C₀ β (Rr c₀ C₀ u β) +
        Eb c₀ C₀ β 0 * tauB N (Rr c₀ C₀ u β) V t ^ ((1 : ℝ) / 2)) + farB c₀ C₀ β D (Rr c₀ C₀ u β) ≤
      16 * (KR ^ (8 + D) * B ^ q1) * (CRp * β ^ (-u + ε / 2) + 2 * (C₀ * β ^ (C₀ - W)) +
        C₀ * β ^ C₀ * (P4 N c₀ C₀ u V * B ^ 6 * β ^ (-(W / 2)))) +
      C₀ * ((⌈D⌉₊.factorial : ℝ) * (8 / c₀) ^ ⌈D⌉₊ * Real.exp (c₀ / 8) * max 1 (P2 c₀) ^ 2) *
        B ^ ((2 * ⌈D⌉₊ + 20 : ℕ) : ℝ) * β ^ (C₀ - W / 2) := by
        rw [hE0]
        gcongr
    _ = 16 * KR ^ (8 + D) * CRp * B ^ q1 * β ^ (-u + ε / 2) +
        32 * KR ^ (8 + D) * C₀ * B ^ q1 * β ^ (C₀ - W) +
        16 * KR ^ (8 + D) * C₀ * P4 N c₀ C₀ u V * B ^ (q1 + 6) * β ^ (C₀ - W / 2) +
        C₀ * ((⌈D⌉₊.factorial : ℝ) * (8 / c₀) ^ ⌈D⌉₊ * Real.exp (c₀ / 8) * max 1 (P2 c₀) ^ 2) *
          B ^ ((2 * ⌈D⌉₊ + 20 : ℕ) : ℝ) * β ^ (C₀ - W / 2) := by
        rw [e3, Real.rpow_add (by positivity : 0 < B)]
        ring
    _ ≤ _ := by
        refine (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans (le_of_eq ?_)
        simp only [Cfin]
        ring

end YMFlow.M2.Proofs.GaussAverage
