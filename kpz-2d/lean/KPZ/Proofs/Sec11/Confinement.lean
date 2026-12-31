module

public import KPZ.Statements.Sec11.Attraction
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.Units
import KPZ.Proofs.Sec11.Confinement.Deterministic
import KPZ.Proofs.Sec11.Confinement.Probability
import KPZ.Proofs.Sec11.Confinement.Scaling

/-! Lemma 11.14 (Slow starts). A rescaled gain window and a stationary height
moment give a common event for attainment and confinement. -/

open MeasureTheory Filter Set
open scoped ENNReal

namespace KPZ

private theorem confinement_height_growth {n : ℝ} (hn : 1 ≤ n) (f : C(Plane, ℝ))
    (hf : ∀ x : Plane, |f x - f 0| ≤ n ^ (1 / 50 : ℝ) * (1 + ‖x‖) ^ (9 / 10 : ℝ)) :
    initialGrowth f n ≤ ENNReal.ofReal (n ^ (-2 / 25 : ℝ)) := by
  have hn₀ := zero_lt_one.trans_le hn
  refine iSup_le fun x => ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ?_)
  have hwn := Confinement.spatial_weight_le hn (norm_nonneg x)
    (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (9 / 10 : ℝ) ≤ 1)
  calc
    _ ≤ _ := hf x
    _ ≤ n ^ (1 / 50 : ℝ) * (n ^ ((9 / 10 : ℝ) - 1) * (n + ‖x‖)) :=
      mul_le_mul_of_nonneg_left hwn (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add hn₀]
      congr 2
      norm_num

/-- Lemma 11.14 under the window, rescaling and moment, and fixed-time hypotheses. -/
public theorem strong_limit_slow_maximizers_holds_of
    (h1 : strong_limit_window_bounds.Stmt) (h2 : strong_limit_rescale_and_moments.Stmt)
    (h3 : strong_limit_exists_and_fixed_time_properties.Stmt) :
    strong_limit_slow_maximizers.Stmt := by
  intro η Cw δ cStar G hw hG k hk
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk₀ : 0 ≤ (k : ℝ) := by positivity
  have hδ := hG.1
  have hδ' := hG.2.1
  have hcStar := hG.2.2.1
  let α := δ / (2 + 2 * cStar)
  have hcStar₀ : 0 ≤ cStar := hδ.le.trans hδ'
  have hα : 0 < α := div_pos hδ (by positivity)
  have hα' : α ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 + 2 * cStar)).2
    linarith only [hδ', hcStar, hcStar₀]
  obtain ⟨Cq, _, Cm, hCq, _, hq⟩ := h2 η Cw δ cStar G hw hG
  obtain ⟨Cw', cw', hCw', hcw', hwin⟩ := h1 η Cw δ cStar G α hw hG hα le_rfl
  obtain ⟨N, hN⟩ := Confinement.window_tail_le_inverse_square hCw' hcw'
  let K := 2 * Cq * (1 + (k : ℝ))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨Cd, hCd, hdet⟩ := Confinement.slow_maximizers_of_gain (k := (k : ℝ)) hK
  let C := max Cd (1 + max (Cm 100) 0)
  let nk := max (2 * (k : ℝ) + 1) (max Cq N)
  have hCn : 1 + max (Cm 100) 0 ≤ C := le_max_right _ _
  have hCdC : Cd ≤ C := le_max_left _ _
  refine ⟨C, nk, hCd.trans_le hCdC, ?_, ?_⟩
  · have hb : (k : ℝ) < 2 * (k : ℝ) + 1 := by linarith only [hk₀]
    exact hb.trans_le (le_max_left _ _)
  intro Ω _ P _ Z hZ n hn
  have hnK : 2 * (k : ℝ) + 1 ≤ n := (le_max_left _ _).trans hn
  have hnCq : Cq ≤ n := (le_max_left Cq N).trans ((le_max_right _ _).trans hn)
  have hnN : N ≤ n := (le_max_right Cq N).trans ((le_max_right _ _).trans hn)
  have hn₁ : 1 ≤ n := hCq.trans hnCq
  have hn₀ := zero_lt_one.trans_le hn₁
  obtain ⟨S, hS⟩ := hZ
  let q := limitSize P (fun ω => (Z ω).1)
  obtain ⟨hr, hq1, hqratio, _, _, hm⟩ := hq Ω P Z ⟨S, hS⟩
  have hqn : 0 < q n hn₀ := (hr n hn₀).2.1
  have hZn := (hr n hn₀).2.2.2
  obtain ⟨hqlo, hqhi⟩ := hqratio n 1 zero_lt_one hn₁
  change _ ≤ q n hn₀ / q 1 zero_lt_one at hqlo
  change q n hn₀ / q 1 zero_lt_one ≤ _ at hqhi
  change q 1 zero_lt_one = 1 at hq1
  rw [hq1, div_one, div_one] at hqlo hqhi
  have hnq : 1 ≤ n * q n hn₀ := by
    have hh : 1 ≤ n * Cq⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ (zero_lt_one.trans_le hCq)).2 (by simpa only [one_mul] using hnCq)
    have hqlo' : Cq⁻¹ ≤ q n hn₀ :=
      (le_mul_of_one_le_right (inv_nonneg.mpr (zero_le_one.trans hCq))
        (Real.one_le_rpow hn₁ hδ.le)).trans hqlo
    exact hh.trans (mul_le_mul_of_nonneg_left hqlo' hn₀.le)
  let Zn := fun ω => rescaleLimit n (q n hn₀) hn₀ (Z ω)
  let I := Icc (-2 : ℝ) 1
  have hI : ∀ s ∈ I, ∀ t ∈ I, t - s ≤ 8 := by
    intro s hs t ht
    linarith only [hs.1, ht.2]
  obtain ⟨U, hU, hU₁, htU, hwinAE⟩ := hwin Ω P Zn hZn I ordConnected_Icc hI
  obtain ⟨Sn, hSn⟩ := hZn
  have hUm : Measurable U := Confinement.measurable_of_window_measurable hSn.2.1.fst hU
  have hshift := (h3 η Cw hw).2 Ω P Z ⟨S, hS⟩ |>.2.2.2.2.2.1 (-n) 0
  obtain ⟨Bh, hBh, hpBh, hh⟩ :=
    Confinement.height_bad_event P Z hS.2.1 hn₁ hshift (hm 100 (by norm_num))
  let Bu := {ω | n ^ (1 / 50 : ℝ) < U ω}
  have hBu : MeasurableSet Bu := measurableSet_lt measurable_const hUm
  have hpBu : P Bu ≤ ENNReal.ofReal (n ^ (-2 : ℝ)) :=
    (htU _ (Real.one_le_rpow hn₁ (by norm_num))).trans (ENNReal.ofReal_le_ofReal (hN n hnN hn₁))
  have hgAE := hwinAE.mono fun _ h => h.1
  let badWindow := {ω | ¬ ∀ (s t : ℝ) (hst : s < t), s ∈ I → t ∈ I → ∀ x y,
    |landscapeGain (Zn ω).1 s t hst x y| ≤ U ω * (t - s) ^ (δ / 2) * (1 + ‖x‖ + ‖y‖) ^ α}
  have hnull : P badWindow = 0 := ae_iff.mp hgAE
  let B0 := toMeasurable P badWindow
  have hB0 : MeasurableSet B0 := measurableSet_toMeasurable _ _
  have hpB0 : P B0 = 0 := (measure_toMeasurable badWindow).trans hnull
  refine ⟨(Bh ∪ Bu) ∪ B0, (hBh.union hBu).union hB0, ?_, ?_⟩
  · calc
      _ ≤ P (Bh ∪ Bu) + P B0 := measure_union_le _ _
      _ ≤ P Bh + P Bu := by rw [hpB0, add_zero]; exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (max (Cm 100) 0 * n ^ (-2 : ℝ)) + ENNReal.ofReal (n ^ (-2 : ℝ)) :=
        add_le_add hpBh hpBu
      _ = ENNReal.ofReal ((1 + max (Cm 100) 0) * n ^ (-2 : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCn (by positivity))
  · intro ω hω
    have hωh : ω ∉ Bh := fun hm' => hω (Or.inl (Or.inl hm'))
    have hωu : U ω ≤ n ^ (1 / 50 : ℝ) := le_of_not_gt fun hm' => hω (Or.inl (Or.inr hm'))
    have hωw : ω ∉ badWindow := fun hm' => hω (Or.inr (subset_toMeasurable _ _ hm'))
    have hwindow := of_not_not hωw
    refine ⟨confinement_height_growth hn₁ _ (hh ω hωh), ?_⟩
    intro T z f hT hT' hz hf
    obtain ⟨⟨htl, htu⟩, hx⟩ := hz
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have ht : -T < z.1 := by linarith only [htl, hT, hnK, hk₀]
    have htn : z.1 ≤ n := by linarith only [htu, hnK, hk₀]
    have htime : z.1 - -T ≤ 3 * n := by linarith only [htn, hT']
    have hgain := fun y : Plane => Confinement.gain_le_linear hn₁ hqn hnq hqhi
      (zero_le_one.trans hCq) hδ.le (hδ'.trans hcStar.le) hcStar.le hα.le hα'
      (zero_le_one.trans (hU₁ ω)) hωu (Z ω) hwindow ht (by linarith only [hT']) htn y z.2 hx
    obtain ⟨a, ha, hay⟩ := hdet ht (Z ω).1 z.2 f hn₁ htime hx hf hgain
    refine ⟨ht, a, ha, fun y hy => (hay y hy).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCdC hn₀.le) (by positivity)

end KPZ
