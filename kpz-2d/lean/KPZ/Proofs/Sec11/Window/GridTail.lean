module

public import KPZ.Proofs.Sec11.Window.TimeGrid
public import KPZ.Proofs.Sec11.Window.ScaledTail
import KPZ.Proofs.Sec11.Window.Restriction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-! # A restriction-measurable gain bound on the time grids -/

open Filter MeasureTheory Set Asymptotics
open scoped ENNReal Topology

namespace KPZ.WindowProof

private theorem grid_sum (c γ : ℝ) (hc : 0 < c) (hγ : 0 < γ) :
    Summable (fun n : ℕ => ((2 : ℝ) ^ n + 1) ^ (2 : ℕ) *
      Real.exp (-c * ((2 : ℝ) ^ n) ^ γ)) := by
  have he := (isLittleO_exp_neg_mul_rpow_atTop hc (-3 / γ)).comp_tendsto
    (tendsto_rpow_atTop hγ)
  have he' : (fun r : ℝ => Real.exp (-c * r ^ γ)) =o[atTop] (fun r : ℝ => r ^ (-3 : ℝ)) := by
    refine he.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change (x ^ γ) ^ (-3 / γ) = x ^ (-3 : ℝ)
    rw [← Real.rpow_mul hx.le]
    congr 1
    field_simp
  have hp : (fun r : ℝ => (r + 1) ^ (2 : ℕ)) =O[atTop] (fun r : ℝ => r ^ (2 : ℕ)) := by
    refine IsBigO.of_bound 4 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have h := hp.mul he'.isBigO
  have h' : (fun r : ℝ => (r + 1) ^ (2 : ℕ) * Real.exp (-c * r ^ γ)) =O[atTop]
      (fun r : ℝ => r⁻¹) := by
    refine h.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change x ^ (2 : ℕ) * x ^ (-3 : ℝ) = x⁻¹
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    norm_num [Real.rpow_neg_one]
  have h'' := h'.comp_tendsto (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ)))
  have hg : Summable (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) := by
    simp only [← inv_pow]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact summable_of_isBigO_nat hg h''

private abbrev GridPairs (n : ℕ) := Fin (2 ^ n + 1) × Fin (2 ^ n + 1)

private def validPair {n : ℕ} (p : GridPairs n) : Prop :=
  p.1.val < p.2.val ∧ p.2.val ≤ p.1.val + 10

noncomputable section

private def gridRandom {Ω : Type} (L : Ω → Landscape) (α a d K β : ℝ)
    (hd : 0 < d) (n : ℕ) (p : GridPairs n) (ω : Ω) : ℝ≥0∞ :=
  open Classical in
  if h : validPair p then
    weightedGain α (landscapeGain (L ω) (timeGrid a d n p.1) (timeGrid a d n p.2)
      (timeGrid_strictMono a d hd n h.1)) / ENNReal.ofReal (K * timeStep d n ^ β)
  else 0

private theorem measurable_gridRandom {Ω : Type} (L : Ω → Landscape) (I : Set ℝ)
    (α a d K β : ℝ) (hd : 0 < d) (hI : closure I = Icc a (a+d))
    (n : ℕ) (p : GridPairs n) :
    Measurable[landscapeSigma L I] (gridRandom L α a d K β hd n p) := by
  change Measurable[landscapeSigma L I] (fun ω => gridRandom L α a d K β hd n p ω)
  by_cases hp : validPair p
  · have h₁ : timeGrid a d n p.1 ∈ closure I :=
      hI ▸ timeGrid_mem a d hd (Nat.le_of_lt_succ p.1.isLt)
    have h₂ : timeGrid a d n p.2 ∈ closure I :=
      hI ▸ timeGrid_mem a d hd (Nat.le_of_lt_succ p.2.isLt)
    let Ls := fun ω => kernelSlice (L ω) ⟨(timeGrid a d n p.1, timeGrid a d n p.2),
      timeGrid_strictMono a d hd n hp.1⟩
    have hm : Measurable[landscapeSigma L I] Ls :=
      measurable_slice_closure L I (timeGrid_strictMono a d hd n hp.1) h₁ h₂
    have hw := (measurable_slice_weightedGain α
      (timeGrid a d n p.2 - timeGrid a d n p.1)).comp hm
    simp only [gridRandom, dite_eq_left hp]
    exact hw.div measurable_const
  · simp only [gridRandom, dite_eq_right hp]
    exact measurable_const

private theorem step_reserve (d δ B : ℝ) (hd : 0 < d) (hd8 : d ≤ 8) (hδ : 0 < δ)
    (hB : 0 < B) (n : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 10 * timeStep d n) :
    B * r ^ (3 * δ / 4) * (((2 : ℝ) ^ n) ^ (δ / 4)) ≤
      (B * (10 : ℝ) ^ (3 * δ / 4) * (8 : ℝ) ^ (δ / 4)) * timeStep d n ^ (δ / 2) := by
  have hs := timeStep_pos hd n
  have h := Real.rpow_le_rpow hr.le hr' (by positivity : 0 ≤ 3 * δ / 4)
  have he : timeStep d n * (2 : ℝ) ^ n = d := by
    unfold timeStep
    exact div_mul_cancel₀ _ (by positivity)
  have hsplit : 3 * δ / 4 = δ / 2 + δ / 4 := by ring
  calc
    _ ≤ B * (10 * timeStep d n) ^ (3 * δ / 4) * ((2 : ℝ) ^ n) ^ (δ / 4) := by gcongr
    _ = B * (10 : ℝ) ^ (3 * δ / 4) * d ^ (δ / 4) * timeStep d n ^ (δ / 2) := by
      have hrp : timeStep d n ^ (3 * δ / 4) =
          timeStep d n ^ (δ / 2) * timeStep d n ^ (δ / 4) := by
        rw [← Real.rpow_add hs, ← hsplit]
      have hdp : d ^ (δ / 4) = timeStep d n ^ (δ / 4) * ((2 : ℝ) ^ n) ^ (δ / 4) :=
        (congrArg (fun x : ℝ => x ^ (δ / 4)) he).symm.trans (Real.mul_rpow hs.le (by positivity))
      rw [Real.mul_rpow (by norm_num : 0 ≤ (10 : ℝ)) hs.le, hrp, hdp]
      ring
    _ ≤ _ := by gcongr

private theorem gridRandom_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Ω → Landscape} {α a d δ B C c : ℝ}
    (hd : 0 < d) (hd8 : d ≤ 8) (hδ : 0 < δ) (hB : 0 < B)
    (htail : ∀ s t : ℝ, ∀ hst : s < t, t - s ≤ 8 → ∀ z ≥ (1 : ℝ),
      P {ω | ENNReal.ofReal (B * (t - s) ^ (3 * δ / 4) * z) <
        weightedGain α (landscapeGain (L ω) s t hst)} ≤
        ENNReal.ofReal (C * Real.exp (-c * z)))
    (n : ℕ) (p : GridPairs n) (z : ℝ) (hz : 1 ≤ z) :
    P {ω | ENNReal.ofReal z < gridRandom L α a d
      (B * (10 : ℝ) ^ (3 * δ / 4) * (8 : ℝ) ^ (δ / 4)) (δ / 2) hd n p ω} ≤
      ENNReal.ofReal (C * Real.exp (-c * (z * ((2 : ℝ) ^ n) ^ (δ / 4)))) := by
  let K := B * (10 : ℝ) ^ (3 * δ / 4) * (8 : ℝ) ^ (δ / 4)
  have hK : 0 < K := by dsimp [K]; positivity
  have hs := timeStep_pos hd n
  by_cases hp : validPair p
  · let s := timeGrid a d n p.1
    let t := timeGrid a d n p.2
    have hst : s < t := timeGrid_strictMono a d hd n hp.1
    have hr : 0 < t - s := sub_pos.mpr hst
    have h8 : t - s ≤ 8 := by
      have h₁ := timeGrid_mem a d hd (Nat.le_of_lt_succ p.1.isLt)
      have h₂ := timeGrid_mem a d hd (Nat.le_of_lt_succ p.2.isLt)
      change a ≤ s ∧ s ≤ a + d at h₁
      change a ≤ t ∧ t ≤ a + d at h₂
      linarith [h₁.1, h₂.2]
    have h10 : t - s ≤ 10 * timeStep d n := by
      change timeGrid a d n p.2 - timeGrid a d n p.1 ≤ _
      rw [timeGrid_sub]
      have hh : ((p.2.val : ℝ) - p.1.val) ≤ 10 := by
        have hcast : (p.2.val : ℝ) ≤ (p.1.val : ℝ) + 10 := by exact_mod_cast hp.2
        linarith
      exact mul_le_mul_of_nonneg_right hh hs.le
    have hZ : 1 ≤ z * ((2 : ℝ) ^ n) ^ (δ / 4) :=
      one_le_mul_of_one_le_of_one_le hz (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity))
    refine (measure_mono ?_).trans (htail s t hst h8 _ hZ)
    intro ω hω
    simp only [mem_ofPred_eq, gridRandom, dite_eq_left hp] at hω
    have hfin : ENNReal.ofReal (K * timeStep d n ^ (δ / 2)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    have hh := (ENNReal.lt_div_iff_mul_lt (Or.inl hfin) (Or.inl ENNReal.ofReal_ne_top)).mp hω
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ z)] at hh
    exact (ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_left (step_reserve d δ B hd hd8 hδ hB n _ hr h10)
        (show 0 ≤ z by linarith)
      linarith only [this])).trans_lt hh
  · simp only [gridRandom, dite_eq_right hp, not_lt_zero, ofPred_false, measure_empty, zero_le]

private theorem grid_sup_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (V : ∀ n : ℕ, GridPairs n → Ω → ℝ≥0∞) {C c γ : ℝ} (hC : 0 < C) (hc : 0 < c) (hγ : 0 < γ)
    (hV : ∀ n p z, 1 ≤ z → P {ω | ENNReal.ofReal z < V n p ω} ≤
      ENNReal.ofReal (C * Real.exp (-c * (z * ((2 : ℝ) ^ n) ^ γ)))) :
    let A := ∑' n : ℕ, ((2 : ℝ) ^ n + 1) ^ (2 : ℕ) *
      Real.exp (-(c / 2) * ((2 : ℝ) ^ n) ^ γ)
    ∀ z ≥ (1 : ℝ), P {ω | ENNReal.ofReal z < ⨆ n, ⨆ p, V n p ω} ≤
      ENNReal.ofReal (C * A * Real.exp (-(c / 2) * z)) := by
  intro A z hz
  let f := fun n : ℕ => ((2 : ℝ) ^ n + 1) ^ (2 : ℕ) * Real.exp (-(c / 2) * ((2 : ℝ) ^ n) ^ γ)
  have hf := grid_sum (c / 2) γ (by positivity) hγ
  let D := C * Real.exp (-(c / 2) * z)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsplit (v : ℝ) (hv : 1 ≤ v) : -c * (z * v) ≤ -(c / 2) * z + -(c / 2) * v := by
    have hvz : z ≤ z * v := le_mul_of_one_le_right (by linarith) hv
    have hzv : v ≤ z * v := le_mul_of_one_le_left (by linarith) hz
    have he : z + v ≤ 2 * (z * v) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left he hc.le]
  have hlevel (n : ℕ) : P (⋃ p : GridPairs n, {ω | ENNReal.ofReal z < V n p ω}) ≤
      ENNReal.ofReal (D * f n) := by
    have hpoint (p : GridPairs n) :
        P {ω | ENNReal.ofReal z < V n p ω} ≤ ENNReal.ofReal
          (D * Real.exp (-(c / 2) * ((2 : ℝ) ^ n) ^ γ)) := by
      have hh := Real.exp_le_exp.mpr (hsplit (((2 : ℝ) ^ n) ^ γ)
        (Real.one_le_rpow (one_le_pow₀ (by norm_num)) hγ.le))
      rw [Real.exp_add] at hh
      refine (hV n p z hz).trans (ENNReal.ofReal_le_ofReal ?_)
      exact (mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by dsimp [D]; ring)
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hpoint).trans ?_)
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod]
    simp only [Fintype.card_fin, nsmul_eq_mul, ← pow_two]
    have he : (((2 ^ n + 1) ^ 2 : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal (((2 : ℝ) ^ n + 1) ^ (2 : ℕ)) := by
      rw [← ENNReal.ofReal_natCast]
      push_cast
      rfl
    rw [he, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [f]; ring_nf; rfl)
  have he : {ω | ENNReal.ofReal z < ⨆ n, ⨆ p, V n p ω} =
      ⋃ n, ⋃ p, {ω | ENNReal.ofReal z < V n p ω} := by
    ext ω
    simp only [mem_ofPred_eq, lt_iSup_iff, mem_iUnion]
  rw [he]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hlevel).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hD (by positivity))
    (hf.mul_left D), tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal (by change D * A ≤ _; dsimp [D]; ring_nf; rfl)

private theorem ae_finite_sup {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (V : Ω → ℝ≥0∞) {C c : ℝ} (hc : 0 < c)
    (hV : ∀ z ≥ (1 : ℝ), P {ω | ENNReal.ofReal z < V ω} ≤
      ENNReal.ofReal (C * Real.exp (-c * z))) : ∀ᵐ ω ∂P, V ω ≠ ⊤ := by
  have hlim : Tendsto (fun z : ℝ => ENNReal.ofReal (C * Real.exp (-c * z))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C
    have he : Tendsto ENNReal.ofReal (𝓝 (C * 0)) (𝓝 (ENNReal.ofReal (C * 0))) :=
      ENNReal.continuous_ofReal.tendsto _
    have ht := he.comp h
    change Tendsto (fun z : ℝ => ENNReal.ofReal (C * Real.exp (-c * z))) atTop
      (𝓝 (ENNReal.ofReal (C * 0))) at ht
    simpa only [mul_zero, ENNReal.ofReal_zero] using ht
  have hz : P {ω | V ω = ⊤} ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ((eventually_ge_atTop 1).mono fun z hz => ?_)
    refine (measure_mono (show {ω | V ω = ⊤} ⊆ {ω | ENNReal.ofReal z < V ω} from ?_)).trans (hV z hz)
    intro ω hω
    exact (show ENNReal.ofReal z < (⊤ : ℝ≥0∞) from ENNReal.ofReal_lt_top).trans_le (le_of_eq hω.symm)
  exact ae_iff.mpr (by simpa only [not_not] using le_antisymm hz (zero_le))

/-- The window-grid bound, with an exponential tail and exact restriction measurability. -/
public theorem grid_gain_bound
    (h1 : strong_limit_rescale_and_moments.Stmt)
    (h2 : strong_limit_exists_and_fixed_time_properties.Stmt)
    (h3 : scaled_kernel_estimates.Stmt)
    (η : Mollifier) (Cw δ cStar G α : ℝ) (hw : 1 ≤ Cw)
    (hg : HasUniformGrowthBounds η Cw δ cStar G)
    (hα : 0 < α) (hα' : α ≤ δ / (2 + 2 * cStar)) :
    ∃ K C c : ℝ, 0 < K ∧ 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
        ∀ (I : Set ℝ) (a d : ℝ) (hd : 0 < d), d ≤ 8 → closure I = Icc a (a+d) →
          ∃ U₀ : Ω → ℝ, Measurable[landscapeSigma (fun ω => (Z ω).1) I] U₀ ∧
            (∀ ω, 1 ≤ U₀ ω) ∧
            (∀ z ≥ (1 : ℝ), P {ω | z < U₀ ω} ≤ ENNReal.ofReal (C * Real.exp (-c * z))) ∧
            ∀ᵐ ω ∂P, ∀ n i j : ℕ, ∀ hij : i < j,
              j ≤ 2 ^ n → j ≤ i + 10 → ∀ x y : Plane,
              |landscapeGain (Z ω).1 (timeGrid a d n i) (timeGrid a d n j)
                (timeGrid_strictMono a d hd n hij) x y| ≤
              K * U₀ ω * timeStep d n ^ (δ / 2) * (1 + ‖x‖ + ‖y‖) ^ α := by
  obtain ⟨B, C, c, hB, hC, hc, htail⟩ := fixed_gain_tail h1 h2 h3 η Cw δ cStar G α hw hg hα hα'
  have hδ := hg.1
  let A := ∑' n : ℕ, ((2 : ℝ) ^ n + 1) ^ (2 : ℕ) *
      Real.exp (-(c / 2) * ((2 : ℝ) ^ n) ^ (δ / 4))
  have hA : 0 ≤ A := tsum_nonneg fun n => by positivity
  let K := B * (10 : ℝ) ^ (3 * δ / 4) * (8 : ℝ) ^ (δ / 4)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, C * (A+1), c/2, hK, by positivity, by positivity, ?_⟩
  intro Ω _ P _ Z hZ I a d hd hd8 hI
  let V := gridRandom (fun ω => (Z ω).1) α a d K (δ / 2) hd
  let W := fun ω => ⨆ n, ⨆ p, V n p ω
  have hWm : Measurable[landscapeSigma (fun ω => (Z ω).1) I] W :=
    Measurable.iSup fun n => Measurable.iSup fun p =>
      measurable_gridRandom (fun ω => (Z ω).1) I α a d K (δ / 2) hd hI n p
  have hW := grid_sup_tail V hC hc (show 0 < δ / 4 by positivity)
    (gridRandom_tail hd hd8 hδ hB (htail Ω P Z hZ))
  have hfinite := ae_finite_sup W (show 0 < c/2 by positivity) hW
  let U₀ := fun ω => max 1 (W ω).toReal
  refine ⟨U₀, measurable_const.max hWm.ennreal_toReal, fun _ => le_max_left .., ?_, ?_⟩
  · intro z hz
    refine (measure_mono (show {ω | z < U₀ ω} ⊆ {ω | ENNReal.ofReal z < W ω} from ?_)).trans
      ((hW z hz).trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith)))
    intro ω hω
    change z < max 1 (W ω).toReal at hω
    have hh := (lt_max_iff.mp hω).resolve_left (not_lt_of_ge hz)
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith : 0 ≤ z)).2 hh |>.trans_le
      ENNReal.ofReal_toReal_le
  · filter_upwards [hfinite] with ω hω n i j hij hj hgap x y
    let p : GridPairs n := (⟨i, by omega⟩, ⟨j, by omega⟩)
    have hp : validPair p := ⟨hij,hgap⟩
    have hV : V n p ω ≤ ENNReal.ofReal (U₀ ω) := by
      have hw : V n p ω ≤ W ω := (le_iSup (fun p => V n p ω) p).trans
        (le_iSup (fun n => ⨆ p, V n p ω) n)
      refine hw.trans ?_
      rw [← ENNReal.ofReal_toReal hω]
      exact ENNReal.ofReal_le_ofReal (le_max_right ..)
    simp only [V, gridRandom, dite_eq_left hp] at hV
    have hs : 0 < K * timeStep d n ^ (δ / 2) := mul_pos hK (Real.rpow_pos_of_pos (timeStep_pos hd n) _)
    have hfin : ENNReal.ofReal (K * timeStep d n ^ (δ / 2)) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hs
    have hh := (ENNReal.div_le_iff_le_mul (Or.inl hfin) (Or.inl ENNReal.ofReal_ne_top)).mp hV
    rw [← ENNReal.ofReal_mul (show 0 ≤ U₀ ω by exact zero_le_one.trans (le_max_left ..))] at hh
    have hv := (le_iSup_of_le x (le_iSup _ y)).trans hh
    have hb : 0 < (1 + ‖x‖ + ‖y‖) ^ α := by positivity
    have he := (div_le_iff₀ hb).mp
      ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ U₀ ω * (K * timeStep d n ^ (δ / 2)))).mp hv)
    exact he.trans_eq (by ring)

end

end KPZ.WindowProof
