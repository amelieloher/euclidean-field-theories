module

public import Phi44Eps.Proofs.S1314.GrowthRate.Setting
import Phi44Eps.Proofs.S1314.GrowthRate.Scalar
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Main
import Phi44Eps.Proofs.S8.CouplingSize.Late
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The growth rate and its first two terms

Paper `paper/phi44eps.tex`, lines 5273–5297: Steps 1 and 2 of the proof of Proposition 14.4. The critical field with `g = 1` is late at all large lengths, so `θ_*(ℓ)` has the size and the product property of its
responses. The rate `1/ν` is the slope of `n ↦ log θ_*(eⁿ)`. For Step 2 the form `β_R g_R = ε + O(ε²)` of Theorem A at late lengths is inserted in e.therm.third directly.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GrowthRate

variable {K : StaticConstants} {ε D : ℝ}

private theorem ferro_one (lam : ℝ) : IsFerroParam 1 (-lam) := ⟨one_pos, fun h => absurd h ENNReal.one_ne_top⟩

private theorem isLate_critical (H : IsGrowth K ε D) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) :
    IsLateSequence K ε (fun _ => 1) (fun _ => criticalMass ε 1) (fun _ => ⊤) N where
  param _ := ferro_one _
  weak _ := H.critical.mono fun _ hR => hR.1
  late := hN.atTop_div_const (mul_pos (one_pos.trans_le H.one_le) (Real.exp_pos _))
  before := by
    simp only [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact tendsto_const_nhds

/-- The size of the responses of the critical field over a fixed ratio, at large lengths. -/
private theorem critical_size (H : IsGrowth K ε D) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {l : ℝ} (hl : 1 ≤ l) : ∀ᶠ k in atTop,
    0 < response ε 1 (criticalMass ε 1) (N k) (N k / l) ∧ Real.log l - D ≤ Real.log (response ε 1 (criticalMass ε 1) (N k) (N k / l)) ∧
      Real.log (response ε 1 (criticalMass ε 1) (N k) (N k / l)) ≤ 2 * Real.log l + D := by
  have hl0 : 0 < l := one_pos.trans_le hl
  filter_upwards [hN.eventually_ge_atTop (K.Rstar * l)] with k hk
  have h1 : 0 < N k := (mul_pos (one_pos.trans_le H.one_le) hl0).trans_le hk
  have h2 := H.size 1 (criticalMass ε 1) (ferro_one _) (N k / l) (N k) ((le_div_iff₀ hl0).2 hk) (div_le_self h1.le hl) (H.critical.mono Icc_subset_Ici_self)
  rwa [div_div_cancel₀ h1.ne'] at h2

/-- The size of `θ_*` (line 5281). -/
theorem thetaStar_size (H : IsGrowth K ε D) {l : ℝ} (hl : 1 ≤ l) :
    0 < thetaStar ε l ∧ Real.log l - D ≤ Real.log (thetaStar ε l) ∧ Real.log (thetaStar ε l) ≤ 2 * Real.log l + D := by
  have h1 := H.late _ _ _ _ (isLate_critical H tendsto_natCast_atTop_atTop) l (one_pos.trans_le hl)
  have h2 := critical_size H tendsto_natCast_atTop_atTop hl
  have h3 : Real.exp (Real.log l - D) ≤ thetaStar ε l := ge_of_tendsto h1 (h2.mono fun k hk => (Real.le_log_iff_exp_le hk.1).1 hk.2.1)
  have h4 : thetaStar ε l ≤ Real.exp (2 * Real.log l + D) := le_of_tendsto h1 (h2.mono fun k hk => (Real.log_le_iff_le_exp hk.1).1 hk.2.2)
  have h5 := (Real.exp_pos _).trans_le h3
  exact ⟨h5, (Real.le_log_iff_exp_le h5).2 h3, (Real.log_le_iff_le_exp h5).2 h4⟩

private theorem critical_log (H : IsGrowth K ε D) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {l : ℝ} (hl : 1 ≤ l) :
    Tendsto (fun k => Real.log (response ε 1 (criticalMass ε 1) (N k) (N k / l))) atTop (𝓝 (Real.log (thetaStar ε l))) :=
  (H.late _ _ _ _ (isLate_critical H hN) l (one_pos.trans_le hl)).log (thetaStar_size H hl).1.ne'

/-- `θ_*` is multiplicative up to a bounded factor (line 5282), at the powers of `e`. -/
private theorem thetaStar_add (H : IsGrowth K ε D) (m n : ℕ) :
    |Real.log (thetaStar ε (Real.exp ((m + n : ℕ) : ℝ))) - Real.log (thetaStar ε (Real.exp m)) - Real.log (thetaStar ε (Real.exp n))| ≤ D := by
  have hm : 1 ≤ Real.exp (m : ℝ) := Real.one_le_exp (Nat.cast_nonneg m)
  have hn : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
  have hmn : 1 ≤ Real.exp ((m + n : ℕ) : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
  have hN : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN' : Tendsto (fun k : ℕ => (k : ℝ) / Real.exp m) atTop atTop := hN.atTop_div_const (Real.exp_pos _)
  have h1 := (((critical_log H hN hmn).sub (critical_log H hN' hn)).sub (critical_log H hN hm)).abs
  rw [sub_right_comm]
  refine le_of_tendsto h1 ?_
  filter_upwards [hN.eventually_ge_atTop (K.Rstar * Real.exp ((m + n : ℕ) : ℝ))] with k hk
  have e : (k : ℝ) / Real.exp ((m + n : ℕ) : ℝ) = (k : ℝ) / Real.exp m / Real.exp n := by rw [Nat.cast_add, Real.exp_add, div_div]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [e]
  refine H.product 1 (criticalMass ε 1) (ferro_one _) _ _ _ ?_ (div_le_self (by positivity) hn) (div_le_self hk0 hm) (H.critical.mono Icc_subset_Ici_self)
  rw [← e]
  exact (le_div_iff₀ (Real.exp_pos _)).2 hk

/-- **Step 1**: the growth rate (e.therm.almost, line 5287), at the powers of `e`. -/
theorem exists_rate (H : IsGrowth K ε D) : ∃ L : ℝ, 1 ≤ L ∧ ∀ n : ℕ, |Real.log (thetaStar ε (Real.exp n)) - L * n| ≤ D :=
  exists_slope (f := fun n => Real.log (thetaStar ε (Real.exp n))) (thetaStar_add H) fun n => by
    have h := (thetaStar_size H (Real.one_le_exp (Nat.cast_nonneg n))).2
    rwa [Real.log_exp] at h

/-! ### Step 2 -/

/-- `β_R g_R = ε + O(ε²)` in the rate of e.therm.third. -/
private theorem rate_close {d b γ ε C C' q : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (h0 : 0 < ε) (h1 : ε ≤ 1) (hγ : 0 < γ) (hq : 0 ≤ q) (hb : |b - 9 / (2 * Real.pi ^ 2)| ≤ C * ε)
    (hg : |γ - 2 * Real.pi ^ 2 / 9 * ε| ≤ C * ε ^ 2) (hd : |d + 1 / 3 * b * γ| ≤ C' * (γ ^ 2 + γ * q)) :
    |d - -(ε / 3)| ≤ (C * (3 + C) + C + C' * (3 + C) ^ 2) * ε ^ 2 + C' * (3 + C) * q := by
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hπ' : Real.pi < 3.15 := Real.pi_lt_d2
  have hγ1 : γ ≤ (3 + C) * ε := by
    have h2 : ε ^ 2 ≤ ε := by nlinarith
    have h3 : 2 * Real.pi ^ 2 / 9 ≤ 3 := by nlinarith
    nlinarith [(abs_le.1 hg).2, mul_le_mul_of_nonneg_left h2 hC, mul_le_mul_of_nonneg_right h3 h0.le]
  have hβ : 9 / (2 * Real.pi ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  have hβ0 : 0 ≤ 9 / (2 * Real.pi ^ 2) := by positivity
  have e : b * γ - ε = (b - 9 / (2 * Real.pi ^ 2)) * γ + 9 / (2 * Real.pi ^ 2) * (γ - 2 * Real.pi ^ 2 / 9 * ε) := by
    field_simp
    ring
  have h4 : |b * γ - ε| ≤ (C * (3 + C) + C) * ε ^ 2 := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hγ, abs_of_nonneg hβ0]
    have h5 : |b - 9 / (2 * Real.pi ^ 2)| * γ ≤ C * ε * ((3 + C) * ε) := mul_le_mul hb hγ1 hγ.le (by positivity)
    have h6 : 9 / (2 * Real.pi ^ 2) * |γ - 2 * Real.pi ^ 2 / 9 * ε| ≤ 1 * (C * ε ^ 2) := mul_le_mul hβ hg (abs_nonneg _) zero_le_one
    linarith
  have h7 : C' * (γ ^ 2 + γ * q) ≤ C' * (3 + C) ^ 2 * ε ^ 2 + C' * (3 + C) * q := by
    have h8 : γ ^ 2 ≤ ((3 + C) * ε) ^ 2 := pow_le_pow_left₀ hγ.le hγ1 2
    have h9 : γ * q ≤ (3 + C) * q := mul_le_mul_of_nonneg_right (hγ1.trans (mul_le_of_le_one_right (by linarith) h1)) hq
    nlinarith [mul_le_mul_of_nonneg_left h8 hC', mul_le_mul_of_nonneg_left h9 hC']
  have h10 : d - -(ε / 3) = (d + 1 / 3 * b * γ) - 1 / 3 * (b * γ - ε) := by ring
  rw [h10]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  nlinarith [abs_nonneg (b * γ - ε)]

/-- The logarithm of `χ_R` grows like `α log R` (line 5295). -/
private theorem log_chi {g : ℝ≥0∞} {lam r R : ℝ} (h1 : ε < 1) (hr : 0 < r) (hR : 0 < R) (hxr : 0 < cutChi ε g lam r) (hxR : 0 < cutChi ε g lam R)
    (hmr : |runningMass ε g lam r - 1| ≤ 1 / 2) (hmR : |runningMass ε g lam R - 1| ≤ 1 / 2) :
    |Real.log (cutChi ε g lam R) - Real.log (cutChi ε g lam r) - alphaExp ε * Real.log (R / r)| ≤ 2 * Real.log 2 := by
  have hG : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by unfold alphaExp; linarith)
  have key : ∀ {S : ℝ}, 0 < S → 0 < cutChi ε g lam S → |runningMass ε g lam S - 1| ≤ 1 / 2 →
      |Real.log (cutChi ε g lam S) - alphaExp ε * Real.log S - Real.log (Real.Gamma (1 - alphaExp ε / 2))| ≤ Real.log 2 := by
    intro S hS hx hm
    obtain ⟨m1, m2⟩ := abs_le.1 hm
    have e : Real.log (runningMass ε g lam S) = Real.log (cutChi ε g lam S) - alphaExp ε * Real.log S - Real.log (Real.Gamma (1 - alphaExp ε / 2)) := by
      rw [runningMass, cutMass, Real.log_mul (div_pos (Real.rpow_pos_of_pos hS _) hG).ne' hx.ne', Real.log_div (Real.rpow_pos_of_pos hS _).ne' hG.ne', Real.log_rpow hS]
      ring
    rw [← e]
    have h3 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ runningMass ε g lam S)
    have h4 := Real.log_le_log (by linarith) (by linarith : runningMass ε g lam S ≤ 2)
    rw [one_div, Real.log_inv] at h3
    exact abs_le.2 ⟨h3, h4⟩
  obtain ⟨a1, a2⟩ := abs_le.1 (key hr hxr hmr)
  obtain ⟨b1, b2⟩ := abs_le.1 (key hR hxR hmR)
  rw [Real.log_div hR.ne' hr.ne']
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Step 2** (lines 5291–5297): `log θ_*(ℓ) = (α - ε/3) log ℓ + O(1 + ε² log ℓ)`, at the powers of `e`. The number `A` depends on `C_w` only. -/
theorem exists_first_order : ∀ᶠ Cw : ℝ in atTop, ∃ A : ℝ, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ D : ℝ, IsGrowth K ε D →
    ∃ B : ℝ, ∀ n : ℕ, |Real.log (thetaStar ε (Real.exp n)) - (alphaExp ε - ε / 3) * n| ≤ B + A * ε ^ 2 * n := by
  filter_upwards [responseCoefficient, lateCoupling] with Cw hr hl
  obtain ⟨C₁, hr⟩ := hr
  obtain ⟨C₂, hl⟩ := hl
  refine ⟨|C₂| * (3 + |C₂|) + |C₂| + |C₁| * (3 + |C₂|) ^ 2,
    ((hr.and hl).and (forStaticConstants_bounds Cw (δ₀ := 1 / 2) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono ?_⟩
  rintro K - ⟨⟨⟨e₁, he₁, hr⟩, e₂, he₂, hl⟩, ⟨-, hδ⟩, -, -⟩
  refine ⟨min (min e₁ e₂) (1 / 10), by positivity, fun ε h0 hε D H => ?_⟩
  simp only [lt_min_iff] at hε
  have hε1 : ε < 1 := by linarith [hε.2]
  refine ⟨D + 2 * Real.log 2 + |C₁| * (3 + |C₂|), fun n => ?_⟩
  have hn : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
  have hN : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN' : Tendsto (fun k : ℕ => (k : ℝ) / Real.exp n) atTop atTop := hN.atTop_div_const (Real.exp_pos _)
  refine le_of_tendsto (((critical_log H hN hn).sub_const _).abs) ?_
  filter_upwards [hN'.eventually_ge_atTop (max K.Rstar (lateLengthWith 2 K.Rstar ε 1))] with k hk
  have hrs := (le_max_left _ _).trans hk
  have hrl := (le_max_right _ _).trans hk
  have eR : (k : ℝ) = (k : ℝ) / Real.exp n * Real.exp n := (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm
  generalize (k : ℝ) / Real.exp n = r at hrs hrl eR
  rw [eR]
  have hr0 : 0 < r := one_pos.trans_le (H.one_le.trans hrs)
  have hexp : ∀ {t : ℝ}, 0 ≤ t → r ≤ r * Real.exp t := fun ht => le_mul_of_one_le_right hr0.le (Real.one_le_exp ht)
  have hw : ∀ a b : ℝ, K.Rstar ≤ a → WeakOn K ε 1 (criticalMass ε 1) (Icc a b) := fun a b ha => H.critical.mono fun x hx => ha.trans hx.1
  have P := fun t (ht : 0 ≤ t) => hr ε h0 hε.1.1 1 (criticalMass ε 1) (ferro_one _) r (r * Real.exp t) hrs (hexp ht) (hw _ _ hrs)
  choose! d hd1 hd2 using fun t (ht : 0 ≤ t) => (P t ht).2.2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the rate of `log (θ/χ)` in the variable `t = log (R/r)`
  have hu : ∀ t ∈ Icc (0 : ℝ) n, HasDerivAt (fun t => Real.log (response ε 1 (criticalMass ε 1) (r * Real.exp t) r / cutChi ε 1 (criticalMass ε 1) (r * Real.exp t))) (d t) t := by
    intro t ht
    have h2 := (hd1 t ht.1).comp t ((Real.hasDerivAt_exp t).const_mul r)
    rwa [div_mul_cancel₀ _ (mul_pos hr0 (Real.exp_pos t)).ne'] at h2
  have hrate : ∀ t ∈ Icc (0 : ℝ) n, |d t - -(ε / 3)| ≤ (|C₂| * (3 + |C₂|) + |C₂| + |C₁| * (3 + |C₂|) ^ 2) * ε ^ 2 + |C₁| * (3 + |C₂|) * Real.exp (-t) := by
    intro t ht
    obtain ⟨l1, l2⟩ := (hl ε h0 hε.1.2 1 one_pos).2 (r * Real.exp t) (hrl.trans (hexp ht.1))
    have q0 := H.coupling_pos (r * Real.exp t) (hrs.trans (hexp ht.1))
    have e1 : r / (r * Real.exp t) = Real.exp (-t) := by rw [div_mul_cancel_left₀ hr0.ne', Real.exp_neg]
    have h3 := hd2 t ht.1
    rw [e1] at h3
    exact rate_close (abs_nonneg _) (abs_nonneg _) h0 hε1.le q0 (Real.exp_pos _).le (l1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h0.le))
      (l2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))) (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  have h4 := abs_rate_le (by positivity) hn0 hu hrate
  obtain ⟨p1, p2, -⟩ := P n hn0
  obtain ⟨p3, p4, -⟩ := P 0 le_rfl
  have hm : ∀ S : ℝ, K.Rstar ≤ S → |runningMass ε 1 (criticalMass ε 1) S - 1| ≤ 1 / 2 := fun S hS => (H.critical S hS).mass.trans hδ
  simp only [Real.exp_zero, mul_one] at h4 p3 p4
  have h5 := log_chi hε1 hr0 (hr0.trans_le (hexp hn0)) p4 p2 (hm r hrs) (hm _ (hrs.trans (hexp hn0)))
  rw [mul_div_cancel_left₀ _ hr0.ne', Real.log_exp] at h5
  have h6 := (H.size 1 (criticalMass ε 1) (ferro_one _) r r hrs le_rfl (hw _ _ le_rfl)).2
  rw [div_self hr0.ne', Real.log_one] at h6
  rw [Real.log_div p1.ne' p2.ne', Real.log_div p3.ne' p4.ne'] at h4
  obtain ⟨a1, a2⟩ := abs_le.1 h4
  obtain ⟨b1, b2⟩ := abs_le.1 h5
  exact abs_le.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩

end Phi44Eps.Proofs.GrowthRate
