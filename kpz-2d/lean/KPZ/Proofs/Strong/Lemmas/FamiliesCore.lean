module

import KPZ.Proofs.Common.Growth
public import KPZ.Statements.Strong.Lemmas.Families
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.Meetings
public import KPZ.Statements.Sec11.Units
import KPZ.Proofs.Sec11.GoodScales.Coordinates
import KPZ.Proofs.Sec11.Optimal.Exchange
import KPZ.Proofs.Sec11.Optimal.Existence
import KPZ.Proofs.Closed.StrongLimitWindowBoundsHolds
import KPZ.Proofs.Closed.StrongLimitExistsAndFixedTimePropertiesHolds
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Closed.GrowthUpperBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Paper 2, Lemma 10.3: the one-case attraction lemma, under its four inputs

The private lemmas are copied from `Proofs/Sec11/Families.lean` (Lemma 11.15 of the original paper). The final
assembly is new: it proves the single case of paper 2 (`|f(y) - f(0)| ≤ S^{-2/25}(T + |y|)` for
every `T ≥ S`) on the events of the proof in the original paper.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.Strong

private theorem families_zero_mem (k : ℕ) : (0 : ℝ × Plane) ∈ observationBox k := by
  exact ⟨⟨by simp, by positivity⟩, by simp⟩

private theorem attained_value_unique {α : Type*} {g : α → ℝ} {a b : ℝ}
    (ha : IsAttainedMax g a) (hb : IsAttainedMax g b) : a = b := by
  obtain ⟨x, hx⟩ := ha.2
  obtain ⟨y, hy⟩ := hb.2
  exact le_antisymm (hx ▸ hb.1 x) (hy ▸ ha.1 y)

private theorem attraction_of_allowed {L : Landscape} {h : LimitHeight}
    {τ r q T n : ℝ} {k : ℕ} {f : Height}
    (hr : 0 < r) (hT : 0 < T) (hn : 0 < n)
    (hstart : -n ≤ τ - 8 * r) (hnT : n ≤ T) (hτn : 0 ≤ τ + n)
    (compose : ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut)
    (update : ∀ (s t : ℝ) (hst : s < t), HasHeightUpdateAt L h s t hst)
    (paths : HasOptimalPaths L) (good : IsGoodScaleAt L τ r q) (anchor : h (0, 0) = 0)
    (ends : ∀ z ∈ observationBox k, IsAllowedEnd τ r q z.1 z.2)
    (future : ∀ z ∈ observationBox k, ∃ (ht : -T < z.1) (a : ℝ),
      IsAttainedMax (fun y => f y + landscapeValue L (-T) z.1 ht y z.2) a ∧
      ∀ y, f y + landscapeValue L (-T) z.1 ht y z.2 = a →
        ‖y‖ ≤ (τ + n) * Real.sqrt (q / r))
    (past : ∀ z ∈ observationBox k, ∃ (ht : -n < z.1) (a : ℝ),
      IsAttainedMax (fun y => limitHeightSlice h (-n) y + landscapeValue L (-n) z.1 ht y z.2) a ∧
      ∀ y, limitHeightSlice h (-n) y + landscapeValue L (-n) z.1 ht y z.2 = a →
        ‖y‖ ≤ (τ + n) * Real.sqrt (q / r)) :
    AttractsOn L h (observationBox k) T f := by
  have h0 := families_zero_mem k
  obtain ⟨t0, b, hb, hbnd⟩ := future (0, 0) h0
  obtain ⟨n0, d, hd, hdnd⟩ := past (0, 0) h0
  refine ⟨t0, b, hb, ?_⟩
  intro z hz
  obtain ⟨tz, a, ha, habnd⟩ := future z hz
  obtain ⟨nz, c, hc, hcnd⟩ := past z hz
  have href : IsAllowedStart τ r q (-n) (0 : Plane) :=
    ⟨hstart, by simpa only [norm_zero, sub_neg_eq_add] using
      mul_nonneg hτn (Real.sqrt_nonneg (q / r))⟩
  have ex := (eq_landscape_sub_of_good_scale_holds L τ r q hr compose paths good
    (-n) z.1 0 0 z.2 0 nz n0 href (ends z hz) (ends (0, 0) h0)).2
  have allow {s : ℝ} (hs : n ≤ s) {y : Plane}
      (hy : ‖y‖ ≤ (τ + n) * Real.sqrt (q / r)) : IsAllowedStart τ r q (-s) y :=
    ⟨(neg_le_neg hs).trans hstart, by
      rw [sub_neg_eq_add]
      exact hy.trans (mul_le_mul_of_nonneg_right (add_le_add_right hs τ) (Real.sqrt_nonneg _))⟩
  obtain ⟨ya, hya⟩ := ha.2
  obtain ⟨yb, hyb⟩ := hb.2
  obtain ⟨yc, hyc⟩ := hc.2
  obtain ⟨yd, hyd⟩ := hd.2
  have eqT := ex f T a b tz t0 hT ha.1 hb.1
    ⟨ya, allow hnT (habnd _ hya), hya⟩ ⟨yb, allow hnT (hbnd _ hyb), hyb⟩
  have eqn := ex (limitHeightSlice h (-n)) n c d nz n0 hn hc.1 hd.1
    ⟨yc, allow le_rfl (hcnd _ hyc), hyc⟩ ⟨yd, allow le_rfl (hdnd _ hyd), hyd⟩
  have hcz := attained_value_unique hc (update (-n) z.1 nz z.2)
  have hd0 := attained_value_unique hd (update (-n) 0 n0 0)
  rw [anchor] at hd0
  exact ⟨tz, (show a = h z + b by linarith only [eqT, eqn, hcz, hd0]) ▸ ha⟩

private theorem initialGrowth_le_twice {T n : ℝ} {f : Height} (hn : 0 < n)
    (hT : T ≤ 2 * n) (hT0 : 0 < T) :
    initialGrowth f n ≤ 2 * initialGrowth f T := by
  refine iSup_le fun y => ?_
  have hd : 0 < n + ‖y‖ := by positivity
  have he : 0 < T + ‖y‖ := by positivity
  calc
    _ ≤ ENNReal.ofReal (2 * (|f y - f 0| / (T + ‖y‖))) := by
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ hd).2
      rw [mul_comm (2 : ℝ), mul_assoc, div_mul_eq_mul_div]
      apply (le_div_iff₀ he).2
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg y]) (abs_nonneg _)
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      exact mul_le_mul_right (le_iSup (fun y => ENNReal.ofReal
        (|f y - f 0| / (T + ‖y‖))) y) 2

private theorem confined_speed {n C b : ℝ} {g : ℝ≥0∞}
    (hn : 0 < n) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hg : g ≤ ENNReal.ofReal (b ^ 2)) :
    C * n * (Real.sqrt g.toReal + n ^ (-1 / 25 : ℝ)) ≤
      n * (C * (b + n ^ (-1 / 25 : ℝ))) := by
  have hgr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hgr
  have hs := Real.sqrt_le_sqrt hgr
  rw [Real.sqrt_sq hb] at hs
  calc
    _ ≤ C * n * (b + n ^ (-1 / 25 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hs _) (mul_nonneg hC hn.le)
    _ = _ := by ring

private theorem families_ae_geometry {η : Mollifier} {Cw δ cStar G : ℝ}
    (hCw : 1 ≤ Cw) (hG : HasUniformGrowthBounds η Cw δ cStar G)
    (h3 : strong_limit_rescale_and_moments.Stmt)
    (h4 : strong_limit_max_composition_all_times.Stmt)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) (hz : IsStrongLimit η Cw P Z) :
    ∀ᵐ ω ∂P, HasOptimalPaths (Z ω).1 ∧ (Z ω).2 (0, 0) = 0 ∧
      (∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt (Z ω).1 s u t hsu hut) ∧
      ∀ (s t : ℝ) (hst : s < t), HasHeightUpdateAt (Z ω).1 (Z ω).2 s t hst := by
  obtain ⟨_, _, _, _, _, hscale⟩ := h3 η Cw δ cStar G hCw hG
  have hq := (hscale Ω P Z hz).1
  let α := δ / (2 + 2 * cStar)
  have hcs : 0 ≤ cStar := hG.1.le.trans hG.2.1
  have hα : 0 < α := div_pos hG.1 (by positivity)
  have hα1 : α ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith [hG.2.1])
  have hδ := hG.1
  obtain ⟨_, _, _, _, hwind⟩ :=
    strong_limit_window_bounds_holds η Cw δ cStar G α hCw hG hα le_rfl
  have hwindow (R : ℕ) : ∀ᵐ ω ∂P, ∃ U : ℝ, 0 ≤ U ∧ ∀ (s t : ℝ) (hst : s < t),
      -(R : ℝ) ≤ s → t ≤ R → ∀ x y, |landscapeGain (Z ω).1 s t hst x y| ≤
        U * (1 + ‖x‖ + ‖y‖) := by
    let r : ℝ := R + 1
    have hr : 0 < r := by positivity
    let q := limitSize P (fun ω => (Z ω).1) r hr
    obtain ⟨_, hq0, _, hF⟩ := hq r hr
    let b := Real.sqrt (r * q)
    have hb : 0 < b := Real.sqrt_pos.2 (mul_pos hr hq0)
    obtain ⟨U, _, hU, _, hwin⟩ := hwind Ω P _ hF (Icc (-1 : ℝ) 1) ordConnected_Icc
      (fun s hs t ht => by linarith only [hs.1, ht.2])
    filter_upwards [hwin] with ω hw
    have hU0 : 0 ≤ U ω := zero_le_one.trans (hU ω)
    refine ⟨q * U ω * 2 ^ (δ / 2) * max 1 b⁻¹, by positivity, ?_⟩
    intro s t hst hs ht x y
    have hs' : s / r ∈ Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ hr).2 (by dsimp [r]; linarith),
      (div_le_iff₀ hr).2 (by dsimp [r]; linarith)⟩
    have ht' : t / r ∈ Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ hr).2 (by dsimp [r]; linarith),
      (div_le_iff₀ hr).2 (by dsimp [r]; linarith)⟩
    have hst' := div_lt_div_of_pos_right hst hr
    have htime (a : ℝ) : r * (a / r) = a := by field_simp
    have hxy (z : Plane) : √(r * q) • (b⁻¹ • z) = z := by
      rw [smul_smul, show √(r * q) * b⁻¹ = 1 from mul_inv_cancel₀ hb.ne', one_smul]
    have h := hw.1 _ _ hst' hs' ht' (b⁻¹ • x) (b⁻¹ • y)
    change |landscapeGain (rescaleLimit r q hr (Z ω)).1 _ _ hst' _ _| ≤ _ at h
    simp only [GoodScalesProof.gain_rescale r q hr hq0, htime, hxy, ← div_eq_inv_mul, abs_div, abs_of_pos (show 0 < q from hq0)] at h
    have hA : 1 ≤ 1 + ‖b⁻¹ • x‖ + ‖b⁻¹ • y‖ := by
      linarith only [norm_nonneg (b⁻¹ • x), norm_nonneg (b⁻¹ • y)]
    have hweight : (1 + ‖b⁻¹ • x‖ + ‖b⁻¹ • y‖) ^ α ≤ max 1 b⁻¹ * (1 + ‖x‖ + ‖y‖) := by
      calc
        _ ≤ (1 + ‖b⁻¹ • x‖ + ‖b⁻¹ • y‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA hα1
        _ = 1 + b⁻¹ * ‖x‖ + b⁻¹ * ‖y‖ := by
          simp only [Real.rpow_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
        _ ≤ _ := by
          have hx := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) b⁻¹) (norm_nonneg x)
          have hy := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) b⁻¹) (norm_nonneg y)
          linarith only [hx, hy, le_max_left 1 b⁻¹]
    have hdur : (t / r - s / r) ^ (δ / 2) ≤ 2 ^ (δ / 2) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hst'.le) (by linarith [hs'.1, ht'.2]) (by positivity)
    apply (div_le_iff₀ hq0).mp at h
    refine h.trans ?_
    calc
      _ ≤ U ω * 2 ^ (δ / 2) * (max 1 b⁻¹ * (1 + ‖x‖ + ‖y‖)) * q := by gcongr
      _ = _ := by ring
  filter_upwards [ae_all_iff.2 hwindow, h4 η Cw hCw Ω P Z hz,
    ((strong_limit_exists_and_fixed_time_properties_holds η Cw hCw).2 Ω P Z hz).1]
    with ω hw hc ha
  exact ⟨exists_optimal_path_of_max_composition_holds _ hc.1 hw, ha, hc⟩

private theorem dyadic_bad_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℕ → Set Ω) {C S : ℝ} (hC : 0 ≤ C) (hS : 0 < S) (hS1 : 1 ≤ S / 2)
    (hB : ∀ j : ℕ, S / 2 ≤ (2 : ℝ) ^ j →
      P (B j) ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ (-2 : ℝ))) :
    P (⋃ j : ℕ, ⋃ (_ : S / 2 ≤ (2 : ℝ) ^ j), B j) ≤
      ENNReal.ofReal (8 * C * S ^ (-2 : ℝ)) := by
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hS1 (by norm_num : (1 : ℝ) < 2)
  let m := if S / 2 ≤ (2 : ℝ) ^ j then j else j + 1
  have hm : S / 2 ≤ (2 : ℝ) ^ m := by
    dsimp [m]
    split
    · assumption
    · exact hj'.le
  have hidx (i : ℕ) (hi : S / 2 ≤ (2 : ℝ) ^ i) : m ≤ i := by
    dsimp [m]
    split
    · exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hj.trans hi)
    · rename_i h
      by_contra! hji
      apply h
      exact hi.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  let a := C * ((2 : ℝ) ^ m) ^ (-2 : ℝ)
  have ha : 0 ≤ a := by positivity
  have hb (i : ℕ) : P (B (m + i)) ≤ ENNReal.ofReal (a * (1 / 4 : ℝ) ^ i) := by
    refine (hB _ (hm.trans (pow_le_pow_right₀ (by norm_num) (by omega)))).trans_eq ?_
    congr 1
    rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
    have he : ((2 : ℝ) ^ i) ^ (-2 : ℝ) = (1 / 4 : ℝ) ^ i := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (i : ℝ),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    rw [he, ← mul_assoc]
  have hsum : Summable (fun i : ℕ => a * (1 / 4 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc
    _ ≤ P (⋃ i : ℕ, B (m + i)) := by
      apply measure_mono
      intro ω hω
      obtain ⟨i, hi⟩ := mem_iUnion.1 hω
      obtain ⟨hi', hiω⟩ := mem_iUnion.1 hi
      exact mem_iUnion.2 ⟨i - m, by rwa [Nat.add_sub_of_le (hidx i hi')]⟩
    _ ≤ ∑' i : ℕ, P (B (m + i)) := measure_iUnion_le _
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (a * (1 / 4 : ℝ) ^ i) := ENNReal.tsum_le_tsum hb
    _ = ENNReal.ofReal (a * (1 - 1 / 4)⁻¹) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum,
        tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < S / 2) hm
        (by norm_num : (-2 : ℝ) ≤ 0)
      rw [show S / 2 = (1 / 2) * S by ring, Real.mul_rpow (by norm_num) hS.le] at hh
      rw [show (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 by norm_num [Real.rpow_neg, Real.rpow_two]] at hh
      have hh' := mul_le_mul_of_nonneg_left hh hC
      dsimp [a]
      have hp : 0 ≤ C * S ^ (-2 : ℝ) := by positivity
      nlinarith only [hh', hp]

private theorem good_prefix_bound {S c : ℝ} {m : ℕ} (hS : 0 < S) (hc : 0 < c)
    (hm : S ^ (1 / 16 : ℝ) < (8 : ℝ) ^ m) :
    Real.exp (-c * m) ≤ S ^ (-(c / (16 * Real.log 8)) : ℝ) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hS] at hm
  rw [Real.rpow_def_of_pos hS]
  apply Real.exp_le_exp.mpr
  have hl : 0 < Real.log 8 := Real.log_pos (by norm_num)
  rw [Real.lt_rpow_iff_log_lt (Real.exp_pos _) (by norm_num), Real.log_exp] at hm
  have h := mul_lt_mul_of_pos_left hm (div_pos hc hl)
  have he : c / Real.log 8 * ((m : ℝ) * Real.log 8) = c * m := by field_simp
  rw [he] at h
  have he' : Real.log S * -(c / (16 * Real.log 8)) =
      -(c / Real.log 8 * (Real.log S * (1 / 16))) := by ring
  rw [he']
  linarith only [h]

private theorem families_cutoff {C R A nₖ : ℝ} (hA : 0 < A) :
    ∃ S₀ ≥ max 2 (2 * nₖ), ∀ S ≥ S₀,
      8 * R * S ^ (1 / 16 : ℝ) ≤ S / 2 ∧
      3 * C * (S / 2) ^ (-1 / 25 : ℝ) ≤ A * S ^ (-1 / 32 : ℝ) := by
  have ht₁ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15 / 16)).const_mul (8 * R)
  have ht₂ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 800)).const_mul
    (3 * C * (1 / 2 : ℝ) ^ (-1 / 25 : ℝ))
  rw [mul_zero] at ht₁ ht₂
  obtain ⟨S₁, h₁⟩ := eventually_atTop.1 (ht₁.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨S₂, h₂⟩ := eventually_atTop.1 (ht₂.eventually_le_const hA)
  refine ⟨max (max 2 (2 * nₖ)) (max S₁ S₂), le_max_left _ _, ?_⟩
  intro S hS
  have hS2 : 2 ≤ S := (le_max_left (2 : ℝ) (2 * nₖ)).trans
    ((le_max_left _ (max S₁ S₂)).trans hS)
  have hS0 : 0 < S := by linarith
  have hs₁ := h₁ S ((le_max_left _ S₂).trans ((le_max_right _ _).trans hS))
  have hs₂ := h₂ S ((le_max_right S₁ _).trans ((le_max_right _ _).trans hS))
  change 8 * R * S ^ (-(15 / 16) : ℝ) ≤ 1 / 2 at hs₁
  change 3 * C * (1 / 2 : ℝ) ^ (-1 / 25 : ℝ) * S ^ (-(7 / 800) : ℝ) ≤ A at hs₂
  constructor
  · have hh := mul_le_mul_of_nonneg_right hs₁ hS0.le
    have he : S ^ (-(15 / 16) : ℝ) * S = S ^ (1 / 16 : ℝ) := by
      calc
        _ = S ^ (-(15 / 16) : ℝ) * S ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hS0]; norm_num
    rw [mul_assoc, he] at hh
    linarith only [hh]
  · have hh := mul_le_mul_of_nonneg_right hs₂ (Real.rpow_nonneg hS0.le (-1 / 32))
    rw [mul_assoc (3 * C * _), ← Real.rpow_add hS0] at hh
    rw [show S / 2 = (1 / 2) * S by ring, Real.mul_rpow (by norm_num) hS0.le]
    rw [show -(7 / 800 : ℝ) + -1 / 32 = -1 / 25 by norm_num] at hh
    simpa only [mul_assoc] using hh

/-- Paper 2, Lemma 10.3 in a window, under the inputs of the original paper's proof of Lemma 11.15
(confinement, good scales, rescaling, composition) and uniform growth bounds. -/
public theorem attractionOnLargeEventWindow_of
    (h1 : strong_limit_slow_maximizers.Stmt) (h2 : strong_limit_no_good_scale_tail.Stmt)
    (h3 : strong_limit_rescale_and_moments.Stmt) (h4 : strong_limit_max_composition_all_times.Stmt)
    {η : Mollifier} {Cw δ cStar G : ℝ} (hCw : 1 ≤ Cw) (hG : HasUniformGrowthBounds η Cw δ cStar G)
    (k : ℕ) (hk : 1 ≤ k) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
        ∃ good : Set.Ioi (0 : ℝ) → Set Ω, Monotone good ∧
          ∀ S, NullMeasurableSet (good S) P ∧
            P (good S)ᶜ ≤ ENNReal.ofReal (C * (S : ℝ) ^ (-c)) ∧
            ∀ ω ∈ good S, ∀ T : ℝ, (S : ℝ) ≤ T → ∀ f : Height,
              (∀ y : Plane, |f y - f 0| ≤ (S : ℝ) ^ (-2 / 25 : ℝ) * (T + ‖y‖)) →
              AttractsOn (Z ω).1 (Z ω).2 (observationBox k) T f := by
  obtain ⟨C, nₖ, hC, hnk, hconf⟩ := h1 η Cw δ cStar G hCw hG k hk
  obtain ⟨D, d, hD, hd, htail⟩ := h2 η Cw δ cStar G hCw hG
  obtain ⟨Q, _, _, hQ, _, hscale⟩ := h3 η Cw δ cStar G hCw hG
  let R : ℝ := max 1 (max (8 * k) ((k : ℝ) ^ 2 * Q))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR : 0 < R := zero_lt_one.trans_le hR1
  let A := Real.sqrt (Q⁻¹ / R)
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  obtain ⟨S₀, hS₀, hcut⟩ := families_cutoff hA (nₖ := nₖ)
  let c := min 2 (d / (16 * Real.log 8))
  have hc : 0 < c := lt_min (by norm_num) (div_pos hd (mul_pos (by norm_num) (Real.log_pos (by norm_num))))
  let M := max (D + 8 * C) (S₀ ^ c)
  have hM : 0 < M := lt_max_of_lt_left (by positivity)
  refine ⟨M, c, hM, hc, ?_⟩
  intro Ω _ P _ Z hz
  let r (i : ℕ) := (8 : ℝ) ^ i * R
  have hr (i : ℕ) : 0 < r i := mul_pos (by positivity) hR
  let q (i : ℕ) := limitSize P (fun ω => (Z ω).1) (r i) (hr i)
  have hri (i : ℕ) : R ≤ r i := by
    exact le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
  have hq (i : ℕ) : Q⁻¹ ≤ q i := by
    obtain ⟨_, hunit, hratio, _⟩ := hscale Ω P Z hz
    have hh := (hratio (r i) 1 zero_lt_one (hR1.trans (hri i))).1
    rw [hunit, div_one, div_one] at hh
    exact (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (hR1.trans (hri i)) hG.1.le)).trans hh
  have ends (i : ℕ) (z : ℝ × Plane) (hzbox : z ∈ observationBox k) :
      IsAllowedEnd k (r i) (q i) z.1 z.2 := by
    obtain ⟨⟨htl, htu⟩, hxs⟩ := hzbox
    have hr8 : 8 * (k : ℝ) ≤ r i :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hri i)
    have hquad : (k : ℝ) ^ 2 * Q ≤ r i :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hri i)
    have hqQ : 0 < Q := by linarith
    have hprod : (k : ℝ) ^ 2 ≤ r i * q i := by
      calc
        _ = ((k : ℝ) ^ 2 * Q) * Q⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul hquad (hq i) (by positivity) (hr i).le
    exact ⟨by linarith only [hr8, htl], htu,
      (show ‖z.2‖ ≤ (k : ℝ) from by simpa only [Metric.mem_closedBall, dist_zero_right] using hxs).trans
        ((Real.le_sqrt (by positivity) (mul_nonneg (hr i).le ((inv_nonneg.mpr hqQ.le).trans (hq i)))).2 hprod)⟩
  let U := {ω | HasOptimalPaths (Z ω).1 ∧ (Z ω).2 (0, 0) = 0 ∧
    (∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt (Z ω).1 s u t hsu hut) ∧
    ∀ (s t : ℝ) (hst : s < t), HasHeightUpdateAt (Z ω).1 (Z ω).2 s t hst}
  have hU : P Uᶜ = 0 := ae_iff.1 (families_ae_geometry hCw hG h3 h4 P Z hz)
  choose! B hBm hBp hBf using fun (j : ℕ) (hj : nₖ ≤ (2 : ℝ) ^ j) =>
    hconf Ω P Z hz ((2 : ℝ) ^ j) hj
  let Good (S : ℝ) := {ω | ∃ i : ℕ, (8 : ℝ) ^ i ≤ S ^ (1 / 16 : ℝ) ∧
    IsGoodScaleAt (Z ω).1 k (r i) (q i)}
  let Bad (S : ℝ) := ⋃ j : ℕ, ⋃ (_ : S / 2 ≤ (2 : ℝ) ^ j), B j
  let E (S : Set.Ioi (0 : ℝ)) := if S₀ ≤ S.val then (Good S.val ∩ (Bad S.val)ᶜ) ∩ U else ∅
  have hgood (S : ℝ) (hS : 1 ≤ S) :
      NullMeasurableSet (Good S) P ∧ P (Good S)ᶜ ≤ ENNReal.ofReal (D * S ^ (-c)) := by
    have hp : 1 ≤ S ^ (1 / 16 : ℝ) := Real.one_le_rpow hS (by norm_num)
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hp (by norm_num : (1 : ℝ) < 8)
    have eq : (Good S)ᶜ = {ω | ∀ i ∈ Ico 0 (0 + (j + 1)),
        ¬ IsGoodScaleAt (Z ω).1 (k : ℝ) (r i) (q i)} := by
      ext ω
      simp only [Good, mem_compl_iff, mem_ofPred_eq, not_exists, not_and, mem_Ico,
        zero_le, zero_add, true_and, Nat.lt_succ_iff]
      have he (i : ℕ) : (8 : ℝ) ^ i ≤ S ^ (1 / 16 : ℝ) ↔ i ≤ j := by
        refine ⟨fun hi => ?_, fun hi => (pow_le_pow_right₀ (by norm_num) hi).trans hj⟩
        by_contra! hji
        exact (not_le_of_gt hj') ((pow_le_pow_right₀ (by norm_num) (show j + 1 ≤ i by omega)).trans hi)
      simp only [he]
    have h := htail Ω P Z hz k R hR 0 (j + 1) (by omega)
    rw [eq]
    refine ⟨by rw [← compl_compl (Good S), eq]; exact h.1.compl, h.2.trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left ((good_prefix_bound (zero_lt_one.trans_le hS) hd hj').trans
      (Real.rpow_le_rpow_of_exponent_le hS (neg_le_neg (min_le_right _ _)))) hD.le
  refine ⟨E, ?_, ?_⟩
  · intro S S' hSS' ω
    have hs : S.val ≤ S'.val := hSS'
    by_cases hS : S₀ ≤ S.val
    · simp only [E, ite_eq_left hS, ite_eq_left (hS.trans hs), mem_inter_iff]
      rintro ⟨⟨⟨i, hi, hgi⟩, hb⟩, hu⟩
      refine ⟨⟨⟨i, hi.trans (Real.rpow_le_rpow S.property.le hs (by norm_num)), hgi⟩, ?_⟩, hu⟩
      intro hbad
      obtain ⟨j, hj⟩ := mem_iUnion.1 hbad
      obtain ⟨hj', hjω⟩ := mem_iUnion.1 hj
      exact hb (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨le_trans (by linarith) hj', hjω⟩⟩)
    · simp [E, hS]
  intro S
  by_cases hS : S₀ ≤ S.val
  · have hS2 : 2 ≤ S.val := (le_max_left _ _).trans (hS₀.trans hS)
    have hSn : nₖ ≤ S.val / 2 := by linarith only [(le_max_right (2 : ℝ) (2 * nₖ)).trans (hS₀.trans hS)]
    have hS1 : 1 ≤ S.val := by linarith
    obtain ⟨hgm, hgp⟩ := hgood S.val hS1
    have hbad : MeasurableSet (Bad S.val) :=
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun hj => hBm _ (hSn.trans hj)
    have hpbad := dyadic_bad_tail P B hC.le S.property (show 1 ≤ S.val / 2 by linarith)
      (fun j hj => hBp j (hSn.trans hj))
    rw [show E S = (Good S.val ∩ (Bad S.val)ᶜ) ∩ U from ite_eq_left hS]
    refine ⟨(hgm.inter hbad.compl.nullMeasurableSet).inter
      (by rw [← compl_compl U]; exact (NullMeasurableSet.of_null hU).compl), ?_, ?_⟩
    · rw [compl_inter, compl_inter, compl_compl]
      refine (measure_union_le _ _).trans ?_
      rw [hU, add_zero]
      refine (measure_union_le _ _).trans ((add_le_add hgp hpbad).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hpow : S.val ^ (-2 : ℝ) ≤ S.val ^ (-c) :=
        Real.rpow_le_rpow_of_exponent_le hS1 (neg_le_neg (show c ≤ 2 from min_le_left _ _))
      refine (add_le_add_right (mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ 8 * C by positivity)) (D * S.val ^ (-c))).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rintro ω ⟨⟨⟨i, hi, hgi⟩, hbadω⟩, hUω⟩
      have hriS : r i ≤ R * S.val ^ (1 / 16 : ℝ) := by
        exact (mul_le_mul_of_nonneg_right hi hR.le).trans_eq (mul_comm _ _)
      have hrstart : 8 * r i ≤ S.val / 2 :=
        (mul_le_mul_of_nonneg_left hriS (by norm_num)).trans (by simpa only [mul_assoc] using (hcut S.val hS).1)
      have hspeed : A * S.val ^ (-1 / 32 : ℝ) ≤ Real.sqrt (q i / r i) := by
        apply (Real.le_sqrt (by positivity) (div_nonneg ((inv_nonneg.mpr (zero_le_one.trans hQ)).trans (hq i)) (hr i).le)).2
        have hsq : (S.val ^ (-1 / 32 : ℝ)) ^ 2 = (S.val ^ (1 / 16 : ℝ))⁻¹ := by
          rw [sq, ← Real.rpow_add S.property, ← Real.rpow_neg S.property.le]
          norm_num
        rw [mul_pow, show A ^ 2 = Q⁻¹ / R from Real.sq_sqrt (by positivity), hsq,
          ← div_eq_mul_inv, div_div]
        exact (div_le_div_of_nonneg_left (by positivity) (hr i) hriS).trans
          (div_le_div_of_nonneg_right (hq i) (hr i).le)
      have run (T : ℝ) (hST : S.val ≤ T) (f : Height)
          (bound : ∀ n : ℝ, S.val / 2 ≤ n → n ≤ T → T ≤ 2 * n → ∃ b : ℝ,
            0 ≤ b ∧ initialGrowth f n ≤ 2 ∧
            initialGrowth f n ≤ ENNReal.ofReal (b ^ 2) ∧
            n ^ (-1 / 25 : ℝ) ≤ b ∧
            C * (b + n ^ (-1 / 25 : ℝ)) ≤ Real.sqrt (q i / r i)) :
          AttractsOn (Z ω).1 (Z ω).2 (observationBox k) T f := by
        obtain ⟨j, hjT, hTj⟩ := exists_nat_pow_near (hS1.trans hST) (by norm_num : (1 : ℝ) < 2)
        let n : ℝ := (2 : ℝ) ^ j
        have hTn : T ≤ 2 * n := by simpa only [n, pow_succ', mul_comm] using hTj.le
        have hSn' : S.val / 2 ≤ n := by linarith
        have hn : 0 < n := by positivity
        have hn1 : 1 ≤ n := by dsimp [n]; exact one_le_pow₀ (by norm_num)
        obtain ⟨b, hb, hfn, hfnb, hnb, hbspd⟩ := bound n hSn' hjT hTn
        have hωB : ω ∉ B j := fun hmem =>
          hbadω (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hSn', hmem⟩⟩)
        obtain ⟨hpast, hmax⟩ := hBf j (hSn.trans hSn') ω hωB
        have hpow : n ^ (-2 / 25 : ℝ) = (n ^ (-1 / 25 : ℝ)) ^ 2 := by
          rw [sq, ← Real.rpow_add hn]
          norm_num
        have hpast₂ : initialGrowth (limitHeightSlice (Z ω).2 (-n)) n ≤ 2 := by
          refine hpast.trans ?_
          rw [← ENNReal.ofReal_ofNat]
          exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)).trans (by norm_num))
        have hpastb : initialGrowth (limitHeightSlice (Z ω).2 (-n)) n ≤ ENNReal.ofReal (b ^ 2) :=
          hpast.trans (ENNReal.ofReal_le_ofReal (hpow.trans_le (pow_le_pow_left₀ (by positivity) hnb 2)))
        have hlim {g : ℝ≥0∞} (hg : g ≤ ENNReal.ofReal (b ^ 2)) :
            C * n * (Real.sqrt g.toReal + n ^ (-1 / 25 : ℝ)) ≤
              ((k : ℝ) + n) * Real.sqrt (q i / r i) :=
          (confined_speed hn hC.le hb hg).trans
            ((mul_le_mul_of_nonneg_left hbspd hn.le).trans
              (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k])
                (Real.sqrt_nonneg _)))
        have hT0 := S.property.trans_le hST
        obtain ⟨hpaths, hanchor, hcompose, hupdate⟩ := hUω
        refine attraction_of_allowed (hr i) hT0 hn (by linarith [Nat.cast_nonneg (α := ℝ) k])
          hjT (by positivity) hcompose hupdate hpaths hgi hanchor (ends i) ?_ ?_
        · intro z hzbox
          obtain ⟨ht, a, ha, hamb⟩ := hmax T z f hjT hTn hzbox hfn
          exact ⟨ht, a, ha, fun y hy => (hamb y hy).trans (hlim hfnb)⟩
        · intro z hzbox
          obtain ⟨ht, a, ha, hamb⟩ := hmax n z _ le_rfl (by linarith) hzbox hpast₂
          exact ⟨ht, a, ha, fun y hy => (hamb y hy).trans (hlim hpastb)⟩
      intro T hST f hf
      have hT0 : 0 < T := S.property.trans_le hST
      have hS1' : (S.val) ^ (-2 / 25 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
      have hfT : initialGrowth f T ≤ ENNReal.ofReal (S.val ^ (-2 / 25 : ℝ)) := by
        refine iSup_le fun y => ENNReal.ofReal_le_ofReal ?_
        exact (div_le_iff₀ (by positivity)).2 (hf y)
      let v := (S.val / 2) ^ (-1 / 25 : ℝ)
      have hv : 0 < v := Real.rpow_pos_of_pos (half_pos S.property) _
      have hvsq : v ^ 2 = (S.val / 2) ^ (-2 / 25 : ℝ) := by
        dsimp [v]
        rw [sq, ← Real.rpow_add (half_pos S.property)]
        norm_num
      have hShalf : S.val ^ (-2 / 25 : ℝ) ≤ (S.val / 2) ^ (-2 / 25 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (half_pos S.property) (by linarith) (by norm_num)
      apply run T hST f
      intro n hn _ hTn
      have hn0 : 0 < n := (half_pos S.property).trans_le hn
      have hfn : initialGrowth f n ≤ ENNReal.ofReal (2 * S.val ^ (-2 / 25 : ℝ)) := by
        refine (initialGrowth_le_twice hn0 hTn hT0).trans ?_
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        exact mul_le_mul_right hfT 2
      have hnv : n ^ (-1 / 25 : ℝ) ≤ v :=
        Real.rpow_le_rpow_of_nonpos (half_pos S.property) hn (by norm_num)
      refine ⟨2 * v, by positivity, hfn.trans ?_, hfn.trans ?_, by linarith only [hnv, hv], ?_⟩
      · rw [← ENNReal.ofReal_ofNat]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hS1'])
      · exact ENNReal.ofReal_le_ofReal (by nlinarith only [hvsq, hShalf])
      · calc
          _ ≤ 3 * C * v := by nlinarith only [hnv, hC]
          _ ≤ _ := ((hcut S.val hS).2).trans hspeed
  · rw [show E S = ∅ from ite_eq_right hS]
    refine ⟨MeasurableSet.empty.nullMeasurableSet, ?_, by simp⟩
    simp only [compl_empty, measure_univ]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg S.property.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos S.property _), one_mul]
    exact (Real.rpow_le_rpow S.property.le (le_of_not_ge hS) hc.le).trans (le_max_right _ _)

end KPZ.Strong
