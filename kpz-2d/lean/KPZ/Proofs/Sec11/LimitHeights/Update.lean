module

import KPZ.Proofs.Sec11.LimitMaximum.Anchor
public import KPZ.Proofs.Sec11.LimitHeights.Interpolate
public import KPZ.Statements.Sec11.Kernels
import KPZ.Proofs.Sec11.LimitHeights.Sequence
import KPZ.Proofs.Sec11.Kernels.ModulusMoment
import KPZ.Proofs.Sec11.Kernels.Moments
import KPZ.Proofs.Sec11.Kernels.ModulusSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The attained stationary update, tight confinement and convergence in probability
of the prelimit error in Step 1 of the proof of Theorem 11.1. -/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.LimitHeights

variable {η : Mollifier} {Cw δ cStar G : ℝ}

open KernelEstimates (tail_one tail_majorant_tendsto)

private theorem pos_below {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < a := by
  by_cases h : a = ⊤
  · exact ⟨1, one_pos, h ▸ ENNReal.ofReal_lt_top⟩
  · have hp : 0 < a.toReal := ENNReal.toReal_pos ha.ne' h
    exact ⟨a.toReal / 2, half_pos hp, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (half_lt_self hp) |>.trans_le (ENNReal.ofReal_toReal h).le⟩

private theorem radius_bounded {S : ℕ → StationaryScale η Cw} {V : ∀ n, (S n).Ω → ℝ≥0∞}
    {B c : ℝ} (hc : 0 < c) (hm : ∀ n, Measurable (V n))
    (hV : ∀ᶠ n in atTop, eLpNorm (V n) 1 (S n).P ≤ ENNReal.ofReal B) :
    IsBoundedInProbability (fun n => (S n).P) (fun n ω => 2 + c * (V n ω).toReal) := by
  refine ⟨fun n => (((ENNReal.measurable_toReal.comp (hm n)).const_mul c).const_add 2).aemeasurable, ?_⟩
  have hRT : Tendsto (fun R : ℝ => (R - 2) / c) atTop atTop := by
    simpa only [sub_eq_add_neg, div_eq_mul_inv, id_eq] using
      (tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id).atTop_mul_const (inv_pos.mpr hc)
  refine tendsto_const_nhds.squeeze' ((tail_majorant_tendsto B).comp hRT)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with R hR
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hV] with n hn
  refine (measure_mono ?_).trans (tail_one (hm n) (div_pos (sub_pos.mpr hR) hc) hn)
  intro ω hω
  have h : (R - 2) / c < (V n ω).toReal := (div_lt_iff₀ hc).mpr (by
    change R < 2 + c * (V n ω).toReal at hω
    linarith)
  exact (ENNReal.ofReal_lt_ofReal_iff ((div_pos (sub_pos.mpr hR) hc).trans h)).mpr h |>.trans_le
    ENNReal.ofReal_toReal_le

private theorem prob_union_six {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Set Ω} (E : Fin 6 → Set Ω) {k : ℝ}
    (hA : A ≤ᵐ[P] ⋃ i, E i) (hE : ∀ i, P (E i) ≤ ENNReal.ofReal k) :
    P A ≤ ENNReal.ofReal (6 * k) := calc
  _ ≤ P (⋃ i, E i) := measure_mono_ae hA
  _ ≤ ∑ i, P (E i) := measure_iUnion_fintype_le _ _
  _ ≤ ∑ _ : Fin 6, ENNReal.ofReal k := Finset.sum_le_sum fun i _ => hE i
  _ = _ := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_natCast 6,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rfl

theorem stationary_update (hstat : StationaryHeightBounds.Stmt) (hker : scaled_kernel_estimates.Stmt)
    (hw : 1 ≤ Cw) (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → StationaryScale η Cw} (hS : IsJointScaling η (fun n => (S n).toKernelScale))
    {M s t : ℝ} (hM : 1 ≤ M) (hst : s < t) :
    ∃ N : ∀ n, (S n).Ω → ℝ, IsBoundedInProbability (fun n => (S n).P) N ∧
      (∀ᶠ n in atTop, ∀ᵐ ω ∂(S n).P, 0 ≤ N n ω ∧
        ∀ y : Plane, ‖y‖ < M →
          IsAttainedMax (objective (S n) s s t ω y) (maximum (S n) s s t ω y) ∧
          ∀ x, objective (S n) s s t ω y x = maximum (S n) s s t ω y → ‖x‖ < M + N n ω) ∧
      ErrorsTendToZero (fun n => (S n).P) (fun n => updateError (S n) M s s t t) := by
  classical
  let d := t - s
  let ε := min 1 (min d d⁻¹)
  have hd : 0 < d := sub_pos.mpr hst
  have hε : 0 < ε := lt_min one_pos (lt_min hd (inv_pos.mpr hd))
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεd : ε ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hdε : d ≤ 1 / ε := by
    rw [one_div]
    exact (le_inv_comm₀ hd hε).2 ((min_le_right _ _).trans (min_le_right _ _))
  let α := δ / (2 + 2 * cStar)
  have hα : α ≤ 1 := by
    have hc : 0 ≤ cStar := hg.1.le.trans hg.2.1
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [hg.2.1])
  let W := fun n => (S n).toKernelScale
  obtain ⟨Ck, hCk, hkm⟩ := hker η Cw δ cStar G hw hg 1 ε le_rfl hε hε₁
  obtain ⟨Ch, hCh, hhm⟩ := sequence_bounds hstat hw hg (p := 1) le_rfl
  have hH := hhm S hS
  have hK := hkm W hS
  have ht := KernelEstimates.eventually_admissible W hS hst
  have hT := hS.1.eventually_ge_atTop 1
  let g (n : ℕ) (ω : (S n).Ω) := weightedGain α (fun x y => (S n).gain η s t x y ω)
  let V (n : ℕ) (ω : (S n).Ω) :=
    spatialWeight (S n) s 0 1 ω + spatialWeight (S n) (lag (S n) s) 0 1 ω +
      if (S n).T * s + 2 ≤ (S n).T * t then g n ω else 0
  have hVeq (n : ℕ) (hn : (S n).T * s + 2 ≤ (S n).T * t) :
      V n = spatialWeight (S n) s 0 1 + spatialWeight (S n) (lag (S n) s) 0 1 + g n := by
    funext ω
    simp only [V, ite_eq_left hn, Pi.add_apply]
  have hgmeas (n : ℕ) (hn : (S n).T * s + 2 ≤ (S n).T * t) : Measurable (g n) :=
    KernelEstimates.measurable_weightedGain (S n).toKernelScale η α s t hn
  have hVmeas (n : ℕ) : Measurable (V n) := by
    have hh := (spatialWeight_measurable (S n) s 0 zero_le_one).add
      (spatialWeight_measurable (S n) (lag (S n) s) 0 zero_le_one)
    by_cases hn : (S n).T * s + 2 ≤ (S n).T * t
    · rw [hVeq n hn]
      exact hh.add (hgmeas n hn)
    · have heq : V n = spatialWeight (S n) s 0 1 + spatialWeight (S n) (lag (S n) s) 0 1 := by
        funext ω
        simp only [V, ite_eq_right hn, add_zero, Pi.add_apply]
      rw [heq]
      exact hh
  have hparts (n : ℕ) (hn : (S n).T * s + 2 ≤ (S n).T * t) (ω : (S n).Ω) :
      spatialWeight (S n) s 0 1 ω ≤ V n ω ∧
      spatialWeight (S n) (lag (S n) s) 0 1 ω ≤ V n ω ∧ g n ω ≤ V n ω := by
    simp only [V, ite_eq_left hn]
    exact ⟨le_self_add.trans le_self_add, le_add_self.trans le_self_add, le_add_self⟩
  let B := Ch + Ch + (Ck * d ^ (3 * δ / 4) + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hglim : limsup (fun n => eLpNorm (g n) 1 (S n).P) atTop ≤
      ENNReal.ofReal (Ck * d ^ (3 * δ / 4)) := by
    have h := (hK.1 s d hd hdε).2
    simpa only [show s + d = t by dsimp [d]; ring, ENNReal.ofReal_one] using h
  have hgn : ∀ᶠ n in atTop, eLpNorm (g n) 1 (S n).P ≤
      ENNReal.ofReal (Ck * d ^ (3 * δ / 4) + 1) := by
    apply Eventually.mono (eventually_lt_of_limsup_lt (hglim.trans_lt ?_)) fun _ h => h.le
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  have hVnorm : ∀ᶠ n in atTop, eLpNorm (V n) 1 (S n).P ≤ ENNReal.ofReal B := by
    filter_upwards [ht, hgn, hH.1 (fun _ => s), hH.1 (fun n => lag (S n) s)] with n hn hg' h₁ h₂
    have hh := eLpNorm_add_le (f := spatialWeight (S n) s 0 1)
      (g := spatialWeight (S n) (lag (S n) s) 0 1) (μ := (S n).P) le_rfl
    have hh' := eLpNorm_add_le
      (f := spatialWeight (S n) s 0 1 + spatialWeight (S n) (lag (S n) s) 0 1)
      (g := g n) (μ := (S n).P) (show (1 : ℝ≥0∞) ≤ 1 from le_rfl)
    rw [ENNReal.ofReal_one] at h₁ h₂
    have hsum := (hh'.trans (add_le_add_left hh _)).trans (add_le_add (add_le_add h₁.2 h₂.2) hg')
    rw [← ENNReal.ofReal_add hCh.le hCh.le, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
    change (S n).T * s + 2 ≤ (S n).T * t at hn
    rw [hVeq n hn]
    exact hsum
  let c := 80 * d * (M + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  let N (n : ℕ) (ω : (S n).Ω) := 2 + c * (V n ω).toReal
  have hconf : ∀ᶠ n in atTop, ∀ᵐ ω ∂(S n).P, ∀ (R : ℝ), 0 ≤ R →
      V n ω ≤ ENNReal.ofReal R → ∀ u ∈ ({s, lag (S n) s} : Set ℝ), ∀ y : Plane, ‖y‖ < M + 1 →
      IsAttainedMax (objective (S n) u s t ω y) (maximum (S n) u s t ω y) ∧
        ∀ x, objective (S n) u s t ω y x = maximum (S n) u s t ω y → ‖x‖ < M + 2 + c * R := by
    filter_upwards [ht, hT] with n hn hT'
    let U := S n
    have hT₀ := zero_lt_one.trans_le hT'
    filter_upwards [periodic_ae U (U.T * s), periodic_ae U (U.T * lag U s),
      KPZ.stationaryScale_heightSlice_apply_ae U s, KPZ.stationaryScale_heightSlice_apply_ae U (lag
        U s)] with ω hp₁ hp₂ hv₁ hv₂ R hR hVR u hu y hy
    have hb (u : ℝ) (hW : spatialWeight U u 0 1 ω ≤ V n ω)
        (hp : IsPeriodic U.side (U.H (U.T * u) ω))
        (hv : ∀ x, U.heightSlice u ω x =
          (smoothedHeight 1 (U.H (U.T * u) ω) (U.radius η • x) -
            smoothedHeight 1 (U.H 0 ω) 0 -
            velocity η U.d U.v U.Pp U.ξp * (U.T * u)) / U.size η U.T) :
        IsAttainedMax (objective U u s t ω y) (maximum U u s t ω y) ∧
          ∀ x, objective U u s t ω y x = maximum U u s t ω y → ‖x‖ < M + 2 + c * R := by
      have hh := attained_laplace U hT₀ hn hst (by linarith : 1 ≤ M + 1) hR hα
        (hW.trans hVR) ((hparts n hn ω).2.2.trans hVR) hp hv hy
      exact ⟨hh.1, fun x hx => (hh.2.1 x hx).trans_le (by dsimp [confineRadius, c, d]; linarith)⟩
    rcases (show u = s ∨ u = lag U s from by simpa only [mem_insert_iff, mem_singleton_iff] using hu) with heq | heq
    · rw [heq]
      exact hb s (hparts n hn ω).1 hp₁ hv₁
    · rw [heq]
      exact hb (lag U s) (hparts n hn ω).2.1 hp₂ hv₂
  have hVfin : ∀ᶠ n in atTop, ∀ᵐ ω ∂(S n).P, V n ω ≠ ⊤ := by
    filter_upwards [hVnorm] with n hn
    exact KernelEstimates.ae_finite_enorm one_ne_zero ENNReal.one_ne_top
      (hn.trans_lt ENNReal.ofReal_lt_top)
  have hmax : ∀ᶠ n in atTop, ∀ᵐ ω ∂(S n).P, 0 ≤ N n ω ∧ ∀ y : Plane, ‖y‖ < M →
      IsAttainedMax (objective (S n) s s t ω y) (maximum (S n) s s t ω y) ∧
        ∀ x, objective (S n) s s t ω y x = maximum (S n) s s t ω y → ‖x‖ < M + N n ω := by
    filter_upwards [hconf, hVfin] with n hn hfin
    filter_upwards [hn, hfin] with ω hω hf
    refine ⟨by dsimp [N]; positivity, fun y hy => ?_⟩
    have hh := hω (V n ω).toReal ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hf).ge
      s (by simp) y (hy.trans (lt_add_one _))
    exact ⟨hh.1, fun x hx => (hh.2 x hx).trans_le (by dsimp [N]; linarith)⟩
  refine ⟨N, radius_bounded hc hVmeas hVnorm, hmax, ?_, ?_⟩
  · filter_upwards [hmax, ht] with n hn ht'
    exact updateError_aemeasurable (S n) (zero_lt_one.trans_le hM) ht'
      (hn.mono fun ω h => ⟨M + N n ω, h.2⟩)
  · intro level hlevel
    obtain ⟨l, hl, hll⟩ := pos_below hlevel
    let e := l / 6
    have he : 0 < e := by dsimp [e]; positivity
    have hel : ENNReal.ofReal (6 * e) ≤ level :=
      (ENNReal.ofReal_le_ofReal (show 6 * e ≤ l by dsimp only [e]; linarith)).trans hll.le
    rw [tendsto_order]
    refine ⟨fun a ha => (not_lt_of_ge zero_le ha).elim, fun a ha => ?_⟩
    obtain ⟨k₀, hk₀, hka⟩ := pos_below ha
    let k := k₀ / 6
    have hk : 0 < k := by dsimp [k]; positivity
    have hka' : ENNReal.ofReal (6 * k) < a :=
      (ENNReal.ofReal_le_ofReal (show 6 * k ≤ k₀ by dsimp only [k]; linarith)).trans_lt hka
    obtain ⟨R, hR, hRtail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((tail_majorant_tendsto B).eventually_lt_const (ENNReal.ofReal_pos.mpr hk))).exists
    let Q := M + 2 + c * R
    have hQ : M + 1 ≤ Q := by dsimp only [Q]; linarith [mul_nonneg hc.le hR.le]
    have hQ₁ : 1 ≤ Q := (by linarith : 1 ≤ M + 1).trans hQ
    have hδq : 0 < δ / 4 := by positivity [hg.1]
    let D := Ch * Q + (Ck + 1) * Q ^ 2
    obtain ⟨τ, hτ, hτε, hτc⟩ := small_power (q := δ / 4) (c := D) (d := k * e)
      (m := ε / 2) hδq (mul_pos hk he) (half_pos hε)
    have hτ₁ : τ ≤ 1 := by linarith
    have hτs : Ch * Q * τ ^ (δ / 2) ≤ k * e := by
      refine le_trans (mul_le_mul ?_ ?_ (Real.rpow_nonneg hτ.le _) (by positivity)) hτc
      · exact le_add_of_nonneg_right (by positivity)
      · exact Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ (by linarith [hg.1])
    have hτk : (Ck + 1) * Q ^ 2 * τ ^ (δ / 4) ≤ k * e :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (Real.rpow_nonneg hτ.le _)).trans hτc
    let Z (n : ℕ) (ω : (S n).Ω) := kernelModulus Q τ (fun x y => (S n).landscape η s t x y ω)
      (fun x y => (S n).landscape η s t x y ω)
    have hzlim : limsup (fun n => eLpNorm (Z n) 1 (S n).P) atTop ≤
        ENNReal.ofReal (Ck * Q ^ 2 * τ ^ (δ / 4)) := by
      have hh := hK.2.2 Q s t s t τ hQ₁ hεd hdε (by simpa using hτ.le) hτε
      simpa only [ENNReal.ofReal_one] using hh.2
    have hzn : ∀ᶠ n in atTop, eLpNorm (Z n) 1 (S n).P ≤
        ENNReal.ofReal ((Ck + 1) * Q ^ 2 * τ ^ (δ / 4)) := by
      apply Eventually.mono (eventually_lt_of_limsup_lt (hzlim.trans_lt ?_)) fun _ h => h.le
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (lt_add_one _) (by positivity))
          (Real.rpow_pos_of_pos hτ _))
    obtain ⟨E, hE, hgrid⟩ := grid_update hw hg hS hM hR.le hst he hα
    have hlag₁ := lag_tendsto hstat hw hg hS (s := s) hQ₁ he
    have hlag₂ := lag_tendsto hstat hw hg hS (s := t) hQ₁ he
    have hk' : 0 < ENNReal.ofReal k := ENNReal.ofReal_pos.mpr hk
    have hsp := hH.2.2.1 Q τ (fun n => lag (S n) t) hQ₁ hτ hτ₁
    have htest {D' : ℝ} (hD' : D' ≤ k * e) :
        ENNReal.ofReal D' / ENNReal.ofReal e ≤ ENNReal.ofReal k := by
      rw [← ENNReal.ofReal_div_of_pos he]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ he).mpr hD')
    filter_upwards [hT, ht, hzn, hsp, hVnorm, hconf, hgrid,
      hE.eventually_lt_const hk', hlag₁.eventually_lt_const hk', hlag₂.eventually_lt_const hk',
      KernelEstimates.eventually_inv_small hS (by norm_num : (0 : ℝ) < 1 / 2),
      KernelEstimates.eventually_inv_small hS (half_pos hτ)]
      with n hT' ht' hzn' hsp' hvn hcn hgrid' hEn hl₁ hl₂ hm₁ hm₂
    let U := S n
    let A : Fin 6 → Set U.Ω := ![
      {ω | ENNReal.ofReal R < V n ω}, E n,
      {ω | ENNReal.ofReal e < spaceOsc U Q (lag U t) τ ω},
      {ω | ENNReal.ofReal e < Z n ω},
      {ω | ENNReal.ofReal e < timeOsc U Q (lag U s) s ω},
      {ω | ENNReal.ofReal e < timeOsc U Q (lag U t) t ω}]
    have hAn (i : Fin 6) : U.P (A i) ≤ ENNReal.ofReal k := by
      fin_cases i
      · exact (tail_one (hVmeas n) hR hvn).trans hRtail.le
      · exact hEn.le
      · exact (tail_one (spaceOsc_measurable U Q (lag U t) τ) he
          (by simpa only [ENNReal.ofReal_one] using hsp'.2)).trans (htest hτs)
      · exact (tail_one (KernelEstimates.measurable_modulus (η := η) U.toKernelScale
          (zero_lt_one.trans_le hQ₁) hτ.le ht' ht') he hzn').trans (htest hτk)
      · exact hl₁.le
      · exact hl₂.le
    refine (prob_union_six A ?_ hAn).trans_lt hka'
    filter_upwards [hcn, hgrid'] with ω ho hgo hω
    by_contra hbad
    have hnot (i : Fin 6) : ω ∉ A i := fun hi => hbad (mem_iUnion.mpr ⟨i, hi⟩)
    have hVR : V n ω ≤ ENNReal.ofReal R := le_of_not_gt (hnot 0)
    have hh := interpolate_update U (zero_lt_one.trans_le hT') (by linarith) (by linarith)
      hQ he.le
      (fun u hu y hy => ho R hR.le hVR u hu y hy)
      (hgo (hnot 1) ((hparts n ht' ω).2.1.trans hVR) ((hparts n ht' ω).2.2.trans hVR))
      (le_of_not_gt (hnot 2)) (le_of_not_gt (hnot 3))
      (le_of_not_gt (hnot 4)) (le_of_not_gt (hnot 5))
    exact (not_lt_of_ge (hh.trans hel)) hω

end KPZ.LimitHeights
