module

public import KPZ.Proofs.Sec11.LimitExistence.Metric
public import KPZ.Statements.Sec11.LimitSteps
public import KPZ.Statements.Sec11.Kernels
import KPZ.Proofs.Sec11.LimitExistence.Moments
import KPZ.Proofs.Sec11.LimitExistence.Tightness
import KPZ.Proofs.Sec11.LimitIndependence.KernelSlice

/-! Compact spatial increments at different times, using the estimates
of Lemma 11.2 and of Steps 1 and 2 of the proof of Theorem 11.1. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.LimitExistenceProof

variable {η : Mollifier} {Cw δ cs G : ℝ} {S : ℕ → StationaryScale η Cw}

private theorem ofReal_spatialDistance_le {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    (j : ℕ) (f g : C(E, ℝ)) {V : ℝ≥0∞}
    (h : ∀ x : E, ‖x‖ ≤ (j : ℝ) + 1 → ENNReal.ofReal |f x - g x| ≤ V) :
    ENNReal.ofReal (spatialDistance j f g) ≤ V := by
  by_cases hv : V = ∞
  · rw [hv]
    exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal hv]
    exact spatialDistance_le j f g ENNReal.toReal_nonneg fun x hx =>
      (ENNReal.ofReal_le_iff_le_toReal hv).1 (h x hx)

private theorem eventually_spatial_moment {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {a b : ∀ n, (S n).Ω → C(E, ℝ)} {X : ∀ n, (S n).Ω → ℝ≥0∞} (j : ℕ)
    {p B : ℝ} (hp : 0 < p) (hB : 0 < B)
    (hX : ∀ᶠ n in atTop, MemLp (X n) (ENNReal.ofReal p) (S n).P)
    (hL : limsup (fun n => eLpNorm (X n) (ENNReal.ofReal p) (S n).P) atTop ≤
      ENNReal.ofReal B)
    (h : ∀ᶠ n in atTop, ∀ ω, ENNReal.ofReal (spatialDistance j (a n ω) (b n ω)) ≤ X n ω) :
    ∀ᶠ n in atTop, (∫⁻ ω, ENNReal.ofReal (spatialDistance j (a n ω) (b n ω)) ^ p ∂(S n).P)
      ≤ ENNReal.ofReal (2 * B) ^ p := by
  have hb : ENNReal.ofReal B < ENNReal.ofReal (2 * B) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  filter_upwards [hX, h, eventually_lt_of_limsup_lt (hL.trans_lt hb)] with n hn hm hb'
  exact (lintegral_mono fun ω => ENNReal.rpow_le_rpow (hm ω) hp.le).trans
    (lintegral_rpow_le_of_eLpNorm_le hp hn hb'.le)

public theorem kernel_time_window (a : OrderedTimes) :
    ∃ (e ρ : ℝ), 0 < e ∧ e ≤ 1 ∧ 0 < ρ ∧
      ∀ s t : OrderedTimes, dist s a < ρ → dist t a < ρ →
        e ≤ s.1.2 - s.1.1 ∧ s.1.2 - s.1.1 ≤ 1 / e ∧ 2 * dist s t ≤ e / 2 := by
  let d := a.1.2 - a.1.1
  have hd : 0 < d := sub_pos.2 a.2
  let e := min 1 (min (d / 2) (1 / (d + 1)))
  have he : 0 < e := lt_min zero_lt_one (lt_min (half_pos hd) (by positivity))
  have he' : e ≤ 1 := min_le_left _ _
  have hed : e ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have heinv : d + 1 ≤ 1 / e := by
    rw [le_div_iff₀ he, mul_comm, ← le_div_iff₀ (by positivity : 0 < d + 1)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e, e/16, he, he', by positivity, ?_⟩
  intro s t hs ht
  have hsa : dist s.1 a.1 < e / 16 := hs
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hsa
  obtain ⟨hs₁, hs₂⟩ := hsa
  have ht' := dist_triangle s a t
  rw [dist_comm a t] at ht'
  change e ≤ s.1.2 - s.1.1 ∧ s.1.2 - s.1.1 ≤ 1 / e ∧ 2 * dist s t ≤ e / 2
  exact ⟨by linarith [(abs_lt.1 hs₁).2, (abs_lt.1 hs₂).1],
    (show s.1.2 - s.1.1 ≤ d + 1 by linarith [(abs_lt.1 hs₁).1, (abs_lt.1 hs₂).2]).trans heinv,
    by linarith⟩

public theorem kernel_temporal (h1 : scaled_kernel_estimates.Stmt) (hCw : 1 ≤ Cw)
    (hG : HasUniformGrowthBounds η Cw δ cs G)
    (hS : IsJointScaling η (fun n => (S n).toKernelScale))
    {p e : ℝ} (hp : 1 ≤ p) (he : 0 < e) (he1 : e ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : OrderedTimes), e ≤ s.1.2 - s.1.1 →
      s.1.2 - s.1.1 ≤ 1 / e → 2 * dist s t ≤ e / 2 → ∀ j : ℕ,
      ∀ᶠ n in atTop, (∫⁻ ω, ENNReal.ofReal (spatialDistance j
        ((S n).continuousSlice η s ω) ((S n).continuousSlice η t ω)) ^ p ∂(S n).P) ≤
        ENNReal.ofReal (C * dist s t ^ (δ / 4) * ((j : ℝ) + 2)^2) ^ p := by
  obtain ⟨C, hC, h⟩ := h1 η Cw δ cs G hCw hG p e hp he he1
  have hmod := (h (fun n => (S n).toKernelScale) hS).2.2
  refine ⟨2 * C * 2 ^ (δ / 4), by positivity, ?_⟩
  intro s t hes hse hst j
  by_cases hEq : s = t
  · subst t
    exact Eventually.of_forall fun n => by
      simp only [spatialDistance_self, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp), lintegral_zero, zero_le]
  have hpos : 0 < dist s t := dist_pos.2 hEq
  have hdist : |s.1.1 - t.1.1| + |s.1.2 - t.1.2| ≤ 2 * dist s t := by
    change _ ≤ 2 * dist s.1 t.1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    linarith [le_max_left |s.1.1 - t.1.1| |s.1.2 - t.1.2|,
      le_max_right |s.1.1 - t.1.1| |s.1.2 - t.1.2|]
  have hM : 1 ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨hLp, hL⟩ := hmod (j+2) _ _ _ _ _ hM hes hse hdist hst
  have hbound : 0 < C * ((j : ℝ)+2)^2 * (2 * dist s t) ^ (δ / 4) := by positivity
  have hh := eventually_spatial_moment (a := fun n => (S n).continuousSlice η s)
    (b := fun n => (S n).continuousSlice η t) j (zero_lt_one.trans_le hp) hbound hLp hL
  have hdom : ∀ᶠ n in atTop, ∀ ω, ENNReal.ofReal (spatialDistance j
      ((S n).continuousSlice η s ω) ((S n).continuousSlice η t ω)) ≤
      kernelModulus (j+2) (2 * dist s t)
        (fun x y => (S n).landscape η s.1.1 s.1.2 x y ω)
        (fun x y => (S n).landscape η t.1.1 t.1.2 x y ω) := by
    filter_upwards [eventually_kernel_guard hS s, eventually_kernel_guard hS t] with n hn hn' ω
    apply ofReal_spatialDistance_le
    intro x hx
    rw [fixedTimes_continuousSlice_apply _ s hn ω x.1 x.2,
      fixedTimes_continuousSlice_apply _ t hn' ω x.1 x.2]
    have h₁ : ‖x.1‖ < (j : ℝ) + 2 := by
      have hh := (le_max_left ‖x.1‖ ‖x.2‖).trans hx
      linarith
    have h₂ : ‖x.2‖ < (j : ℝ) + 2 := by
      have hh := (le_max_right ‖x.1‖ ‖x.2‖).trans hx
      linarith
    exact le_iSup_of_le x.1 (le_iSup_of_le x.2 (le_iSup_of_le x.1 (le_iSup_of_le x.2
      (le_iSup_of_le ⟨h₁, h₂, h₁, h₂, by simpa only [sub_self, norm_zero, add_zero]
        using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (dist_nonneg (x := s) (y := t)))⟩ le_rfl))))
  have heq : 2 * (C * ((j : ℝ)+2)^2 * (2 * dist s t) ^ (δ / 4)) =
      2 * C * 2 ^ (δ / 4) * dist s t ^ (δ / 4) * ((j : ℝ)+2)^2 := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg]
    ring
  simpa only [heq] using hh hdom

public theorem height_temporal (h2 : Foundations.scaled_height_estimates.Stmt) (hCw : 1 ≤ Cw)
    (hG : HasUniformGrowthBounds η Cw δ cs G)
    (hS : IsJointScaling η (fun n => (S n).toKernelScale)) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : ℝ), dist s t ≤ 1 → ∀ j : ℕ,
      ∀ᶠ n in atTop, (∫⁻ ω, ENNReal.ofReal (spatialDistance j
        ((S n).heightSlice s ω) ((S n).heightSlice t ω)) ^ p ∂(S n).P) ≤
        ENNReal.ofReal (C * dist s t ^ (δ / 2) * ((j : ℝ) + 2)^2) ^ p := by
  obtain ⟨C, hC, h⟩ := h2 η Cw δ cs G hCw hG p hp
  have htime := (h S hS).2.2.2.1
  refine ⟨2*C, by positivity, ?_⟩
  have ordered (s t : ℝ) (hst : s < t) (hts : dist s t ≤ 1) (j : ℕ) :
      ∀ᶠ n in atTop, (∫⁻ ω, ENNReal.ofReal (spatialDistance j
        ((S n).heightSlice s ω) ((S n).heightSlice t ω)) ^ p ∂(S n).P) ≤
        ENNReal.ofReal (2*C * dist s t ^ (δ / 2) * ((j : ℝ) + 2)^2) ^ p := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst.le)] at hts ⊢
    have hM : 1 ≤ (j : ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    obtain ⟨hLp, hL⟩ := htime (j+2) s t hM hst (by linarith)
    have hB : 0 < C * ((j : ℝ)+2) * (t-s)^(δ/2) := by positivity
    have hle : 2 * (C * ((j : ℝ)+2) * (t-s)^(δ/2)) ≤
        2*C * (t-s)^(δ/2) * ((j : ℝ)+2)^2 := by
      rw [show 2 * (C * ((j : ℝ)+2) * (t-s)^(δ/2)) =
        (2*C * (t-s)^(δ/2)) * ((j : ℝ)+2) by ring]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hM (by norm_num)) (by positivity)
    have hh := eventually_spatial_moment (a := fun n => (S n).heightSlice s)
      (b := fun n => (S n).heightSlice t) j (zero_lt_one.trans_le hp) hB hLp hL
    refine (hh (Eventually.of_forall fun n ω => ?_)).mono fun n hn =>
      hn.trans (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (zero_le_one.trans hp))
    apply ofReal_spatialDistance_le
    intro x hx
    rw [abs_sub_comm]
    exact le_iSup_of_le x (le_iSup_of_le (by linarith : ‖x‖ < (j : ℝ)+2) le_rfl)
  intro s t hst j
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact ordered s t hlt hst j
  · exact Eventually.of_forall fun n => by
      simp only [spatialDistance_self, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp), lintegral_zero, zero_le]
  · have hh := ordered t s hgt (by rwa [dist_comm]) j
    rw [dist_comm t s] at hh
    exact hh.mono fun n hn => by
      simpa only [spatialDistance_comm j ((S n).heightSlice t _)
        ((S n).heightSlice s _)] using hn

end KPZ.LimitExistenceProof
