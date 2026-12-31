module

public import SigmaModel.Proofs.Cost.Budget.LabelLiftSeries
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Tools.Chain.Scales
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Statements.Cost.LiftLabels

/-! Uniform collar and strength summation for L4802 and L4915. -/

public section

open Filter

namespace SigmaModel.CostLiftTwo

theorem range_sum (L : ℕ) (hL : 2 ≤ L) (c : ℝ) (hc : 0 ≤ c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) (B b : ℕ → ℝ), 1 ≤ B k →
      (∀ i ≤ k, B k ≤ B i ∧ B i ≤ B k + c * ((k-i : ℕ) : ℝ)) →
      (∀ i < k, 1 ≤ b i ∧ b i ≤ 2 * B i) →
      (∑ i ∈ Finset.range k, (L : ℝ)^i * ((L : ℝ) + Real.log (b i)^18)) +
        10 * (L : ℝ)^k ≤ C * (L : ℝ)^k * (1 + Real.log (B k))^18 := by
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by positivity
  obtain ⟨M, hM, hsum⟩ := CostLabelLiftSeries.proof (1/(L : ℝ)) 18 c
    (by positivity) (by rw [div_lt_iff₀ hL0]; linarith) (by norm_num) hc
  refine ⟨10 + ((L : ℝ) + 2^18)*M, by nlinarith, ?_⟩
  intro k B b hBk hB hb
  let T := (L : ℝ)^k * (1+Real.log (B k))^18
  let K : ℝ := (L : ℝ) + 2^18
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hlog : 0 ≤ Real.log (B k) := Real.log_nonneg hBk
  have hTerm (i : ℕ) (hi : i < k) :
      (L : ℝ)^i * ((L : ℝ)+Real.log (b i)^18) ≤
        K*T*((1/(L : ℝ))^(k-i-1) * (B i/B k)^(18 : ℝ)) := by
    have hBi : 1 ≤ B i := hBk.trans (hB i hi.le).1
    have hratio : 1 ≤ B i / B k :=
      (le_div_iff₀ (by positivity)).mpr (by simpa using (hB i hi.le).1)
    have hlogb := Real.log_le_log (by linarith [(hb i hi).1]) (hb i hi).2
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : B i ≠ 0)] at hlogb
    have hlog₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num :
      0 < (2 : ℝ))]
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < B i / B k)
    rw [Real.log_div (by positivity : B i ≠ 0) (by positivity : B k ≠ 0)] at hh
    have hlogbi : Real.log (b i) ≤ 2*(1+Real.log (B k))*(B i/B k) := by
      nlinarith only [hlogb, hlog₂, hh, hlog, hratio,
        mul_nonneg hlog (sub_nonneg.mpr hratio)]
    have hp : Real.log (b i)^18 ≤
        (2 : ℝ)^18*(1+Real.log (B k))^18*(B i/B k)^18 := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (Real.log_nonneg (hb i hi).1) hlogbi _
    have hσ : 1 ≤ (1+Real.log (B k))^18 := one_le_pow₀ (by linarith)
    have hr : 1 ≤ (B i/B k)^18 := one_le_pow₀ hratio
    have hpow : (L : ℝ)^i ≤ (L : ℝ)^k * (1/(L : ℝ))^(k-i-1) := by
      rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have h₂ : (L : ℝ)+Real.log (b i)^18 ≤
        K * (1+Real.log (B k))^18 * (B i/B k)^18 := by
      have ht : 1 ≤ (1+Real.log (B k))^18 * (B i/B k)^18 :=
        one_le_mul_of_one_le_of_one_le hσ hr
      dsimp [K]
      nlinarith only [hp, mul_nonneg hL0.le (sub_nonneg.mpr ht)]
    rw [show (B i / B k) ^ (18 : ℝ) = (B i / B k) ^ (18 : ℕ) by
      exact Real.rpow_natCast _ _]
    dsimp [T]
    calc
      _ ≤ ((L : ℝ)^k * (1/(L : ℝ))^(k-i-1)) *
          (K * (1+Real.log (B k))^18 * (B i/B k)^18) := by gcongr
      _ = _ := by ring
  have hs := hsum k B hBk hB
  have hsum' : (∑ i ∈ Finset.range k, (L : ℝ)^i * ((L : ℝ)+Real.log (b i)^18)) ≤
      K*T*M := by
    calc
      _ ≤ ∑ i ∈ Finset.range k, K*T*((1/(L : ℝ))^(k-i-1)*(B i/B k)^(18 : ℝ)) :=
        Finset.sum_le_sum fun i hi => hTerm i (Finset.mem_range.mp hi)
      _ = K*T*∑ i ∈ Finset.range k, (1/(L : ℝ))^(k-i-1)*(B i/B k)^(18 : ℝ) := by
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by dsimp [K]; positivity)
  have hten : 10 * (L : ℝ)^k ≤ 10*T := by
    dsimp [T]
    have hs : 1 ≤ (1+Real.log (B k))^18 := one_le_pow₀ (by linarith)
    nlinarith only [mul_nonneg (pow_nonneg hL0.le k) (sub_nonneg.mpr hs)]
  calc
    _ ≤ K*T*M + 10*T := add_le_add hsum' hten
    _ = _ := by dsimp [K,T]; ring

theorem relative_budget {L : ℕ} {β x y a C R : ℝ} (hβ : 0 < β) (hx : 0 < x)
    (hy : 0 < y) {i k : ℕ} (hi : i ≤ k) :
    C * ((L : ℝ)^i)^2 * (x/β)*x^a * (R * (L : ℝ)^(2*(k-i))) =
      C*R*((L : ℝ)^k)^2*(y/β)*y^a*(x/y)^(1+a) := by
  have he : (x/y)^(1+a) = (x/y) * x^a / y^a := by
    rw [Real.rpow_add (div_pos hx hy), Real.rpow_one, Real.div_rpow hx.le hy.le]
    ring
  rw [he, ← pow_mul, ← pow_mul]
  have hpow : (L : ℝ)^(i*2) * (L : ℝ)^(2*(k-i)) = (L : ℝ)^(k*2) := by
    rw [← pow_add]
    congr 1
    omega
  have hy' : 0 < y^a := Real.rpow_pos_of_pos hy _
  calc
    _ = ((L : ℝ)^(i*2) * (L : ℝ)^(2*(k-i))) * (C*R*(x/β)*x^a) := by ring
    _ = _ := by rw [hpow]; field_simp

/-- The collar at level m ensures patches for every earlier step, even if the
history extends past the margin level. -/
theorem patch_sides {n L : ℕ} (hL : 2 ≤ L) (hn : 3 ≤ n) (φ : ℝ → ℝ)
    (M₀ : ℝ) (hM : 0 ≤ M₀) :
    ∃ T : ℝ, 1 < T ∧ ∀ (β : ℝ) (b B : ℕ → ℝ) (N J m j : ℕ)
      (t : ℕ → ℕ) [∀ i, NeZero (t i)] (Pper : ℝ),
      2 ≤ Pper → m ≤ J → T ≤ B m →
      (∀ i ≤ N, IsRemaining n β ((L : ℝ)^i) (B i) ∧ |b i-B i| ≤ M₀) →
      LocMarginAt L N m j (t 0) (t 0) (B m) Pper →
      (rectChain t t).IsCompatible (fun _ => ordinaryGrid φ L) J →
      ∀ i ≤ m, Real.log (b i)^30 ≤ t i := by
  let c := 2*stiffGamma n L
  have hc : 0 ≤ c := by dsimp [c]; linarith [SpinPredictionBounds.gamma_pos hn hL]
  have hL' : 0 < L := by omega
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨Tlog, htlog⟩ := eventually_atTop.mp
    (Tools.eventually_log_rpow_le 30 (a := 1) (ε := 1) zero_lt_one zero_lt_one)
  let T := max (2*M₀+4) (max (2*max Tlog 1) (2*(1+c)))
  have hT : 2*M₀+4 ≤ T := le_max_left _ _
  refine ⟨T, by linarith, ?_⟩
  intro β b B N J m j t _ Pper hp hm hbig hB hmargin hX i hi
  have hmN := hmargin.1.le.trans hmargin.2.1
  have hBm : 2*M₀+4 ≤ B m := (le_max_left _ _).trans hbig
  have hBm1 : 1 ≤ B m := by linarith
  have hBi := SpinPredictionBounds.remaining_anti hn hL (hB i (hi.trans hmN)).1
    (hB m hmN).1 hi
  have hspacing := (SpinPredictionBounds.remaining_spacing hn hL
    (hB i (hi.trans hmN)).1 (hB m hmN).1 hi hBm1).2
  have hd := SpinPredictionBounds.log_comparison hM (hBm.trans hBi) (hB i (hi.trans hmN)).2
  have hblog : Tlog ≤ b i := by
    have hT : 2 * max Tlog 1 ≤ B m :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hbig)
    linarith [le_max_left Tlog 1, hd.2.2.2.1]
  have hlog := htlog (b i) hblog
  rw [show Real.log (b i) ^ (30 : ℝ) = Real.log (b i) ^ (30 : ℕ) by
    exact Real.rpow_natCast _ _, Real.rpow_one, one_mul] at hlog
  have hiJ := hi.trans hm
  have hside' (a : ℕ) (ha : a ≤ J) : t 0 = L^a * t a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [ih (by omega), (rectChain_sides φ L t t J hX a (by omega)).1,
        pow_succ, mul_assoc]
  have hside := hside' i hiJ
  have hpow : L^(j-i) ∣ t i := by
    obtain ⟨v,hv⟩ := hmargin.2.2.1
    have he : L^i * t i = L^i * (L^(j-i)*v) := by
      rw [← hside, hv, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (hi.trans hmargin.1.le)]
    exact ⟨v, Nat.eq_of_mul_eq_mul_left (pow_pos hL' i) he⟩
  have ht : (L : ℝ)^(j-i) ≤ t i := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos (t i)) hpow
  have hmj := hmargin.1
  have he : j-i = (m-i)+(j-m) := by omega
  have hmargin' : B m^Pper ≤ (L : ℝ)^(j-m) := hmargin.2.2.2.2
  have hbig' : 2*(1+c) ≤ B m := (le_max_right _ _).trans
    ((le_max_right _ _).trans hbig)
  have hterm : b i ≤ (L : ℝ)^(m-i)*B m^Pper := by
    have hq : (m-i : ℕ) + 1 ≤ L^(m-i) := by
      generalize m-i = a
      induction a with
      | zero => simp
      | succ a ih =>
        rw [pow_succ]
        nlinarith [show 2 ≤ L by omega, show 0 < L^a from pow_pos hL' a]
    have hqr : ((m-i : ℕ) : ℝ)+1 ≤ (L : ℝ)^(m-i) := by exact_mod_cast hq
    have hpowB : B m^2 ≤ B m^Pper := by
      rw [← show B m ^ (2 : ℝ) = B m ^ (2 : ℕ) from Real.rpow_natCast _ _]
      exact Real.rpow_le_rpow_of_exponent_le hBm1 hp
    have hBbound : b i ≤ (L : ℝ)^(m-i)*B m^2 := by
      dsimp [c] at hbig' hc
      have h₁ : b i ≤ 2*(B m + 2*stiffGamma n L*((m-i : ℕ) : ℝ)) := by linarith [hd.2.2.1]
      have h₂ : 2*(B m+2*stiffGamma n L*((m-i : ℕ) : ℝ)) ≤
          B m^2 * (((m-i : ℕ) : ℝ)+1) := by
        have hnon : 0 ≤ ((m-i : ℕ) : ℝ) := by positivity
        nlinarith only [hbig', hc, hBm1, hnon,
          mul_nonneg (sub_nonneg.mpr hbig') (by linarith : 0 ≤ B m),
          mul_nonneg (by linarith : 0 ≤ B m-1) (by linarith : 0 ≤ 2*stiffGamma n L),
          mul_nonneg (by linarith : 0 ≤ B m-1) (by linarith : 0 ≤ B m),
          mul_nonneg (show 0 ≤ B m^2-4*stiffGamma n L by
            nlinarith [mul_nonneg (sub_nonneg.mpr hbig') (by linarith : 0 ≤ B m)]) hnon]
      have hh := mul_le_mul_of_nonneg_left hqr (sq_nonneg (B m))
      exact h₁.trans (h₂.trans (by simpa [mul_comm] using hh))
    exact hBbound.trans (mul_le_mul_of_nonneg_left hpowB (by positivity))
  exact hlog.trans (hterm.trans ((mul_le_mul_of_nonneg_left hmargin' (by positivity)).trans
    (by rwa [← pow_add, ← he])))

end SigmaModel.CostLiftTwo
