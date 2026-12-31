module

public import YMFlow.M2.Proofs.SmallBall.Final
public import YMFlow.M2.Proofs.SmallBall.Lattice
public import YMFlow.M2.Proofs.SmallBall.Closed
public import YMFlow.M2.Proofs.SmallBall.Num
import YMFlow.Lib.Laplace.Laplace01

/-!
# SmallBall, helper: the pieces of the proof for one flow

`drift_bounds` (`α ≤ γ ≤ 2α`, from (e.rough)), `closed_part` (the event is closed), `good_ball` (Step 3:
the ball around `exp(α^{-1/2} B_e)`), `good_event_half` (Step 1: `P[𝒜] ≥ 1/2`), `lambda_bound`,
`count_real` and `final_ennreal` (the final comparison).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.SmallBall

variable {N : ℕ} {ε : ℝ}

/-- `α ≤ γ ≤ 2α` (by (e.rough), if `α ≥ 2κ log b`). -/
theorem drift_bounds {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def (m + 1))
    (h2 : 2 * (kappa N * Real.log K.b) ≤ F.βs (m + 1)) :
    F.βs (m + 1) ≤ F.βs m ∧ F.βs m ≤ 2 * F.βs (m + 1) := by
  have hr := F.rough m hm
  have hkb := (@Lib.Laplace.kappa_b_nonneg _ _ K)
  have hε := K.ε_le
  have hε0 := K.ε_pos.le
  rw [show ε * kappa N * Real.log K.b = ε * (kappa N * Real.log K.b) by ring] at hr
  obtain ⟨h1, h3⟩ := abs_le.1 hr
  have h4 : ε * (kappa N * Real.log K.b) ≤ kappa N * Real.log K.b := by nlinarith
  have h5 : 0 ≤ ε * (kappa N * Real.log K.b) := mul_nonneg hε0 hkb
  constructor <;> linarith

/-- The event is closed when `ρ ≥ α^{-1/2}(|B| + r)` is small. -/
theorem closed_part {L : ℕ+} {c₁ : ℝ} (hc₁ : LogRadius N c₁) {Ke re : ℝ} (hKe : 0 ≤ Ke)
    (hexp : ∀ X : Lie N, ‖X‖ < re → absSU (expSU X) ≤ Ke * ‖X‖)
    (Y : Link (Torus L) → Prop) (B : Field (Torus L) (Lie N)) {a r ρ R : ℝ} (ha : 0 < a)
    (hB : ∀ e, Y e → ‖B e‖ ≤ R) (hρ : a⁻¹ * (R + r) ≤ ρ) (hρre : ρ < re) (hρc : Ke * ρ ≤ c₁ / 2) :
    IsClosed {U : Field (Torus L) (SU N) | ∃ g : Gauge (Torus L) N, ∀ e, Y e →
      absSU (gaugeAct g U e) < c₁ ∧ ‖a • logSU (gaugeAct g U e) - B e‖ ≤ r} := by
  refine isClosed_event hc₁ Y B a r fun e he W hW hl => ?_
  have hLW : ‖logSU W‖ ≤ ρ := by
    have h1 : ‖a • logSU W‖ ≤ r + R := by
      calc ‖a • logSU W‖ = ‖(a • logSU W - B e) + B e‖ := by rw [sub_add_cancel]
        _ ≤ ‖a • logSU W - B e‖ + ‖B e‖ := norm_add_le _ _
        _ ≤ r + R := add_le_add hl (hB e he)
    rw [norm_smul, Real.norm_of_nonneg ha.le] at h1
    refine le_trans ?_ hρ
    rw [inv_mul_eq_div, le_div_iff₀ ha]
    linarith
  have hW' : expSU (logSU W) = W := (hc₁.2.2.1 W hW).2.1
  rw [← hW']
  exact (hexp _ (lt_of_le_of_lt hLW hρre)).trans ((mul_le_mul_of_nonneg_left hLW hKe).trans hρc)

theorem fd_W0_le (hN : 0 < N) {Ke re : ℝ} (hKe : 0 ≤ Ke)
    (hexp : ∀ X : Lie N, ‖X‖ < re → absSU (expSU X) ≤ Ke * ‖X‖) {a ρ : ℝ} (ha : 0 < a) (Bv : Lie N)
    (hB : a⁻¹ * ‖Bv‖ ≤ ρ) (h3 : ρ < re) :
    fd (expSU (a⁻¹ • Bv)) 1 ≤ Real.sqrt N * Ke * ρ := by
  have hX : ‖a⁻¹ • Bv‖ ≤ ρ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 ha).le]; exact hB
  rw [fd_le_sqrt_absSU hN, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact (hexp _ (lt_of_le_of_lt hX h3)).trans (mul_le_mul_of_nonneg_left hX hKe)

/-- **Step 3**: every element of the ball of radius `s` around `exp(a⁻¹ B)` satisfies the condition. -/
theorem good_ball (hN : 0 < N) {c₁ : ℝ} (hc₁ : LogRadius N c₁) {Ke re KL rL : ℝ} (hKe : 0 ≤ Ke)
    (hKL : 0 ≤ KL) (hexp : ∀ X : Lie N, ‖X‖ < re → absSU (expSU X) ≤ Ke * ‖X‖)
    (hlip : ∀ V W : SU N, fd V 1 < rL → fd W 1 < rL → absSU V < c₁ → absSU W < c₁ →
      ‖(logSU V).mat - (logSU W).mat‖ ≤ KL * fd V W)
    {a r s ρ : ℝ} (ha : 0 < a) (Bv : Lie N) (hB : a⁻¹ * ‖Bv‖ ≤ ρ) (hsρ : s ≤ ρ)
    (hsr : a * (KL * s) ≤ r) (h1 : (Real.sqrt N * Ke + 1) * ρ < c₁)
    (h2 : (Real.sqrt N * Ke + 1) * ρ < rL) (h3 : ρ < re) (h4 : ρ < c₁)
    (W : SU N) (hW : fd W (expSU (a⁻¹ • Bv)) < s) :
    absSU W < c₁ ∧ ‖a • logSU W - Bv‖ ≤ r := by
  have hX : ‖a⁻¹ • Bv‖ ≤ ρ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 ha).le]; exact hB
  have hW0 := fd_W0_le hN hKe hexp ha Bv hB h3
  have hk : 0 ≤ Real.sqrt N * Ke := mul_nonneg (Real.sqrt_nonneg _) hKe
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hX
  have hk1 : Real.sqrt N * Ke * ρ ≤ (Real.sqrt N * Ke + 1) * ρ := by nlinarith
  have hW1 : fd W 1 < (Real.sqrt N * Ke + 1) * ρ := by
    calc fd W 1 ≤ fd W (expSU (a⁻¹ • Bv)) + fd (expSU (a⁻¹ • Bv)) 1 := fd_triangle _ _ _
      _ < s + Real.sqrt N * Ke * ρ := add_lt_add_of_lt_of_le hW hW0
      _ ≤ _ := by nlinarith
  have hWc : absSU W < c₁ := lt_of_le_of_lt (absSU_le_fd hN W) (hW1.trans h1)
  refine ⟨hWc, ?_⟩
  have hc := log_claim hN hc₁ hlip ha.le (a⁻¹ • Bv) (lt_of_le_of_lt hX h4)
    (lt_of_le_of_lt (hW0.trans hk1) h2)
    (lt_of_le_of_lt ((absSU_le_fd hN _).trans (hW0.trans hk1)) h1) W hW (hW1.trans h2) hWc hsr hKL
  rwa [smul_inv_smul₀ ha.ne'] at hc

/-- **Step 1**: `P[𝒜] ≥ 1/2`. -/
theorem good_event_half {L : ℕ+} (μ : Measure (Field (Torus L) (SU N))) [IsProbabilityMeasure μ]
    (Ps : Finset (Plaq (Torus L))) (δ T : ℝ)
    (ha : ∀ p ∈ Ps, μ {U | δ < absSU (hol U p)} ≤ ENNReal.ofReal T)
    (hcard : (Ps.card : ℝ) * T ≤ 1 / 2) :
    (2 : ℝ≥0∞)⁻¹ ≤ μ {U | ∀ p ∈ Ps, absSU (hol U p) ≤ δ} := by
  refine le_trans ?_ (measure_good_ge μ Ps δ _ ha)
  have h1 : (Ps.card : ℝ≥0∞) * ENNReal.ofReal T ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hcard).trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  calc (2 : ℝ≥0∞)⁻¹ = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
    _ ≤ _ := tsub_le_tsub_left h1 1

/-- `Λ = P + 2N² log(10N/s) ≤ C x^{2D+4}` for `s = α^{-D}/(α^{1/2}(K_L+1))`. -/
theorem lambda_bound {α x s KL D n Pb C₇ : ℝ} (hα : 0 < α) (hx : x = Real.log α) (hx1 : 1 ≤ x)
    (hs : s = α ^ (-D) / (α ^ (1 / 2 : ℝ) * (KL + 1))) (hKL : 0 ≤ KL) (hn : 1 ≤ n) (hD : 0 ≤ D)
    (hPb : Pb ≤ C₇ * x ^ (2 * D + 4)) (hPb0 : 0 ≤ Pb) :
    0 ≤ Pb + 2 * n ^ 2 * Real.log (10 * n / s) ∧
      Pb + 2 * n ^ 2 * Real.log (10 * n / s) ≤
        (C₇ + 2 * n ^ 2 * (Real.log (10 * n * (KL + 1)) + D + 1)) * x ^ (2 * D + 4) := by
  have hx0 : 0 < x := by linarith
  have hc : (1 : ℝ) ≤ 10 * n * (KL + 1) := by nlinarith
  have e : 10 * n / s = 10 * n * (KL + 1) * α ^ (1 / 2 : ℝ) * α ^ D := by
    rw [hs, Real.rpow_neg hα.le]
    have : 0 < α ^ D := Real.rpow_pos_of_pos hα D
    have : 0 < α ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hα _
    field_simp
  have hlog : Real.log (10 * n / s) = Real.log (10 * n * (KL + 1)) + (1 / 2 + D) * x := by
    rw [e, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hα D).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hα _).ne', Real.log_rpow hα,
      Real.log_rpow hα, ← hx]
    ring
  have hL0 : 0 ≤ Real.log (10 * n * (KL + 1)) := Real.log_nonneg hc
  have hT1 : 1 ≤ x ^ (2 * D + 4) := Real.one_le_rpow hx1 (by linarith)
  have hTx : x ≤ x ^ (2 * D + 4) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [hlog]
  have hn2 : 0 ≤ 2 * n ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  have h1 : Real.log (10 * n * (KL + 1)) + (1 / 2 + D) * x ≤
      (Real.log (10 * n * (KL + 1)) + D + 1) * x ^ (2 * D + 4) := by
    have : (1 / 2 + D) * x ≤ (D + 1) * x ^ (2 * D + 4) := by nlinarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hn2]

/-- The number of links of the cube: `n ≤ 4(d+1)^4 ≤ 64 x^{4D}` if `d ≤ x^D`. -/
theorem count_real {d n : ℕ} {x D : ℝ} (hx : 1 ≤ x) (hD : 0 ≤ D) (hd : (d : ℝ) ≤ x ^ D)
    (hn : n ≤ 4 * (d + 1) ^ 4) : (n : ℝ) ≤ 64 * x ^ (4 * D) := by
  have hx0 : 0 < x := by linarith
  have hxD : 1 ≤ x ^ D := Real.one_le_rpow hx hD
  have h1 : (d : ℝ) + 1 ≤ 2 * x ^ D := by linarith
  have h2 : ((d : ℝ) + 1) ^ 4 ≤ 16 * x ^ (4 * D) := by
    have e : (2 * x ^ D) ^ 4 = 16 * x ^ (4 * D) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ D), ← Real.rpow_mul hx0.le]; norm_num; ring_nf
    exact (pow_le_pow_left₀ (by positivity) h1 4).trans_eq e
  have h3 : (n : ℝ) ≤ 4 * ((d : ℝ) + 1) ^ 4 := by exact_mod_cast hn
  linarith

/-- **The final comparison** in `ℝ≥0∞`. -/
theorem final_ennreal (hN : 0 < N) {s Pb X : ℝ} {n : ℕ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hreal : Real.exp (-X) ≤ Real.exp (-(Pb + 2 * N ^ 2 * Real.log (10 * N / s))) ^ n / 2) :
    ENNReal.ofReal (Real.exp (-X)) ≤
      2⁻¹ * (haarSU N {W | fd W 1 < s} * ENNReal.ofReal (Real.exp (-Pb))) ^ n := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : (s / (10 * N)) ^ (2 * N ^ 2) * Real.exp (-Pb) =
      Real.exp (-(Pb + 2 * N ^ 2 * Real.log (10 * N / s))) := by
    have h1 : s / (10 * N) = Real.exp (-Real.log (10 * N / s)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [h1, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hle : ENNReal.ofReal (Real.exp (-(Pb + 2 * N ^ 2 * Real.log (10 * N / s)))) ≤
      haarSU N {W | fd W 1 < s} * ENNReal.ofReal (Real.exp (-Pb)) := by
    rw [← hq, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (haar_ball_ge hN hs0 hs1) _
  refine le_trans ?_ (mul_le_mul_right (pow_le_pow_left' hle n) _)
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

end YMFlow.M2.Proofs.SmallBall
