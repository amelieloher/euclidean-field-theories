module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M2.Proofs.BackstepM.Num
public import YMFlow.M2.Proofs.BackstepM.Num4

/-!
# BackstepM, helper: the numbers of the event setting (Step 1) and of the collection

For `x = β_m` large and `x/2 ≤ β' ≤ α ≤ x` (`β' = β_{m'+1}`, `α = β_{m'}`) and `R = ⌈(log x)^6⌉`: the
conditions of the setting (e.event) at the level `m'` with `D = 10`, and the bounds for the powers of `log x`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open Filter Real

/-- The logarithms of `α` and `β'` are between `log x / 2` and `log x`. -/
theorem log_between {x α : ℝ} (hL : 2 ≤ Real.log x) (h1 : x / 2 ≤ α) (h2 : α ≤ x) (hx : 0 < x) :
    Real.log x / 2 ≤ Real.log α ∧ Real.log α ≤ Real.log x := by
  have h3 : Real.log (x / 2) ≤ Real.log α := Real.log_le_log (by positivity) h1
  rw [Real.log_div hx.ne' (by norm_num)] at h3
  have h4 := Real.log_two_lt_d9
  exact ⟨by linarith, Real.log_le_log (by linarith) h2⟩

/-- **The numbers of the setting.** -/
theorem ev_setting {ct c₁ κ : ℝ} (Ct kc A : ℝ) (hct : 0 < ct) (hc₁ : 0 < c₁) (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ 10 ≤ Real.log x ∧ 32 * (38 + |Ct|) / ct ≤ Real.log x ∧
      6 * (2 + c₁⁻¹) ≤ Real.log x ∧ Real.exp (-(ct / 32 * Real.log x ^ 4)) ≤ 1 / 2 ∧
      ∀ α β' : ℝ, x / 2 ≤ β' → β' ≤ α → α ≤ x →
        2 + |kc| ≤ Real.log (Real.log β') ∧
        Real.log α ^ 6 ≤ 2 * (⌈Real.log x ^ 6⌉₊ : ℝ) + 1 ∧
        2 * (⌈Real.log x ^ 6⌉₊ : ℝ) + 1 ≤ Real.log α ^ (10 : ℝ) ∧
        Real.log x ^ 9 < Real.sqrt β' ∧
        Real.log x ^ 9 / Real.sqrt β' ≤ α ^ (-(1 / 2 : ℝ)) * Real.log α ^ (10 : ℝ) ∧
        Real.exp (-(Real.log α ^ (10 : ℝ))) ≤ 1 / 2 ∧
        4 * (⌈Real.log x ^ 6⌉₊ : ℝ) < Real.exp ((β' / 2 - A) / κ) ∧
        2 * Real.log α ^ (2 * (10 : ℝ) + 7) < Real.sqrt α ∧
        (8 * (⌈Real.log x ^ 6⌉₊ : ℝ) + 1) * (2 * Real.log α ^ (2 * (10 : ℝ) + 7)) < c₁ * Real.sqrt α := by
  set T : ℝ := max (max 2048 (2 * Real.exp (2 + |kc|))) (max (32 * (38 + |Ct|) / ct)
    (max (6 * (2 + c₁⁻¹)) (32 / ct)))
  have hLT : ∀ᶠ x : ℝ in atTop, T ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hLT, ev_const_logpow_le (8 + 100 / c₁) 33 (δ := 1 / 2) (by norm_num),
    eventually_ge_atTop (max 2 (max (8 * A) (128 * κ ^ 2)))] with x hT hpow hx
  set L := Real.log x with hLdef
  have t1 : 2048 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have t2 : 2 * Real.exp (2 + |kc|) ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have t3 : 32 * (38 + |Ct|) / ct ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have t4 : 6 * (2 + c₁⁻¹) ≤ L :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT
  have t5 : 32 / ct ≤ L :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT
  have x1 : 2 ≤ x := (le_max_left _ _).trans hx
  have x2 : 8 * A ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have x3 : 128 * κ ^ 2 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hhalf : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.exp_neg_one_lt_d9; linarith
  set R : ℝ := (⌈L ^ 6⌉₊ : ℝ)
  have hR1 : L ^ 6 ≤ R := Nat.le_ceil _
  have hR2 : R ≤ L ^ 6 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hL6 : 1 ≤ L ^ 6 := one_le_pow₀ hL1
  have hsqx : x ^ (1 / 2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  rw [hsqx] at hpow
  have hL33 : 0 < L ^ 33 := by positivity
  have p1 : 8 * L ^ 33 ≤ Real.sqrt x := by
    have : 0 ≤ 100 / c₁ * L ^ 33 := by positivity
    linarith
  have p2 : 100 * L ^ 33 ≤ c₁ * Real.sqrt x := by
    have h := mul_le_mul_of_nonneg_left hpow hc₁.le
    have e : c₁ * ((8 + 100 / c₁) * L ^ 33) = 8 * c₁ * L ^ 33 + 100 * L ^ 33 := by field_simp
    have : 0 ≤ 8 * c₁ * L ^ 33 := by positivity
    linarith
  have hsx : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left hx0.le]; nlinarith
  refine ⟨x1, by linarith, t3, t4, ?_, ?_⟩
  · refine (Real.exp_le_exp.2 ?_).trans hhalf
    have h1 : 1 ≤ ct / 32 * L := by
      rw [div_le_iff₀ hct] at t5; linarith
    have h2 : ct / 32 * L ≤ ct / 32 * L ^ 4 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hL1 (by norm_num)) (by positivity)
    linarith
  intro α β' hb1 hb2 hb3
  obtain ⟨la1, la2⟩ := log_between (x := x) (by linarith) (hb1.trans hb2) hb3 hx0
  obtain ⟨lb1, -⟩ := log_between (x := x) (by linarith) hb1 (hb2.trans hb3) hx0
  rw [← hLdef] at la1 la2 lb1
  set la := Real.log α
  have hla0 : 0 ≤ la := by linarith
  have e10 : la ^ (10 : ℝ) = la ^ 10 := by exact_mod_cast Real.rpow_natCast la 10
  have e27 : la ^ (2 * (10 : ℝ) + 7) = la ^ 27 := by
    rw [show 2 * (10 : ℝ) + 7 = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e10, e27]
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β' := by linarith
  have hsβ : 0 < Real.sqrt β' := Real.sqrt_pos.2 hβ0
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.2 hα0
  have s2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hxβ : Real.sqrt x ≤ 3 / 2 * Real.sqrt β' := by
    calc Real.sqrt x ≤ Real.sqrt (2 * β') := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * Real.sqrt β' := Real.sqrt_mul (by norm_num) _
      _ ≤ _ := by gcongr
  have hβα : Real.sqrt β' ≤ Real.sqrt α := Real.sqrt_le_sqrt hb2
  have hαx : Real.sqrt α ≤ Real.sqrt x := Real.sqrt_le_sqrt hb3
  have h10 : L ^ 10 / 1024 ≤ la ^ 10 := by
    calc L ^ 10 / 1024 = (L / 2) ^ 10 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by linarith) la1 10
  have h27 : la ^ 27 ≤ L ^ 27 := pow_le_pow_left₀ hla0 la2 27
  have h9 : L ^ 9 ≤ L ^ 33 := pow_le_pow_right₀ hL1 (by norm_num)
  have h2733 : L ^ 27 ≤ L ^ 33 := pow_le_pow_right₀ hL1 (by norm_num)
  have h633 : L ^ 6 ≤ L ^ 33 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL9 : 0 < L ^ 9 := by positivity
  have h910 : 3 / 2 * L ^ 9 ≤ la ^ 10 := by
    refine le_trans ?_ h10
    have : L ^ 10 = L ^ 9 * L := pow_succ L 9
    rw [this]
    have h3 : L ^ 9 * 2048 ≤ L ^ 9 * L := mul_le_mul_of_nonneg_left t1 hL9.le
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  · have : la ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ hla0 la2 6
    linarith
  · refine le_trans ?_ h10
    have e : L ^ 10 = L ^ 6 * L ^ 4 := by rw [← pow_add]
    have h4 : 5120 ≤ L ^ 4 := by
      have h5 : L * L ≤ L ^ 4 := by
        rw [← sq]; exact pow_le_pow_right₀ hL1 (by norm_num)
      have h6 : 2048 * 2048 ≤ L * L := mul_le_mul t1 t1 (by norm_num) (by linarith)
      linarith
    have h5 : L ^ 6 * 5120 ≤ L ^ 6 * L ^ 4 := mul_le_mul_of_nonneg_left h4 (by linarith)
    rw [e]
    linarith
  · linarith
  · rw [Real.rpow_neg hα0.le, ← Real.sqrt_eq_rpow, div_le_iff₀ hsβ, inv_mul_eq_div, div_mul_eq_mul_div,
      le_div_iff₀ hsα]
    calc L ^ 9 * Real.sqrt α ≤ L ^ 9 * (3 / 2 * Real.sqrt β') :=
          mul_le_mul_of_nonneg_left (hαx.trans hxβ) hL9.le
      _ = 3 / 2 * L ^ 9 * Real.sqrt β' := by ring
      _ ≤ la ^ 10 * Real.sqrt β' := mul_le_mul_of_nonneg_right h910 hsβ.le
  · refine (Real.exp_le_exp.2 ?_).trans hhalf
    have : 1 ≤ L ^ 9 := one_le_pow₀ hL1
    linarith
  · have hy : x / (8 * κ) ≤ (β' / 2 - A) / κ := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (by linarith) hκ.le
    have hy0 : 0 ≤ x / (8 * κ) := by positivity
    have h1 := Real.quadratic_le_exp_of_nonneg hy0
    have h2 : x ≤ (x / (8 * κ)) ^ 2 / 2 := by
      rw [div_pow, div_div, le_div_iff₀ (by positivity), sq x]
      have h3 := mul_le_mul_of_nonneg_left x3 hx0.le
      linarith
    have h3 : Real.exp (x / (8 * κ)) ≤ Real.exp ((β' / 2 - A) / κ) := Real.exp_le_exp.2 hy
    linarith
  · linarith
  · have h5 : (8 * R + 1) * (2 * la ^ 27) ≤ 34 * L ^ 33 := by
      have e : L ^ 33 = L ^ 6 * L ^ 27 := by rw [← pow_add]
      have hR' : 8 * R + 1 ≤ 17 * L ^ 6 := by linarith
      calc (8 * R + 1) * (2 * la ^ 27) ≤ 17 * L ^ 6 * (2 * L ^ 27) := by
            refine mul_le_mul hR' (by linarith) (by positivity) (by positivity)
        _ = _ := by rw [e]; ring
    have h6 : c₁ * Real.sqrt x ≤ c₁ * (3 / 2 * Real.sqrt α) :=
      mul_le_mul_of_nonneg_left (hxβ.trans (by linarith)) hc₁.le
    have h7 : 0 < c₁ * Real.sqrt α := by positivity
    linarith

end YMFlow.M2.Proofs.BackstepM
