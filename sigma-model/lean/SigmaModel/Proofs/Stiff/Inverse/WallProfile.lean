module

public import SigmaModel.Proofs.Stiff.WallLimit.Profiles
public import SigmaModel.Proofs.Stiff.Interpolation.Profiles

/-!
# ConditionalInverse: uniform wall derivatives from the value of the smoothed wall
P2:L2483–2486 and P2:L2552–2562.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory Set Filter
open scoped Topology

noncomputable section

private theorem pole_first {S a c₁ c₂ : ℝ} {f : ℝ → ℝ}
    (h : ∀ u ∈ Ioo a S, f u = (S-u)⁻¹ + c₁*u + c₂) {s : ℝ}
    (hs : s ∈ Ioo a S) : deriv f s = ((S-s)⁻¹)^2 + c₁ := by
  have he : f =ᶠ[𝓝 s] fun u => (S-u)⁻¹ + c₁*u + c₂ := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact h u hu
  rw [he.deriv_eq]
  have hd := (HasDerivAt.inv ((hasDerivAt_id s).const_sub S)
    (sub_ne_zero.mpr hs.2.ne')).add (((hasDerivAt_id s).const_mul c₁).add_const c₂)
  change HasDerivAt (fun u => (S-u)⁻¹ + (c₁*u+c₂)) (- -1 / (S-s)^2+c₁*1) s at hd
  rw [show (fun u => (S-u)⁻¹ + c₁*u + c₂) =
    (fun u => (S-u)⁻¹ + (c₁*u+c₂)) from funext (fun u => add_assoc _ _ _), hd.deriv]
  rw [neg_neg, mul_one, one_div, inv_pow]

private theorem pole_second {S a c₁ c₂ : ℝ} {f : ℝ → ℝ}
    (h : ∀ u ∈ Ioo a S, f u = (S-u)⁻¹ + c₁*u + c₂) {s : ℝ}
    (hs : s ∈ Ioo a S) : deriv (deriv f) s = 2 * ((S-s)⁻¹)^3 := by
  have he : deriv f =ᶠ[𝓝 s] fun u => ((S-u)⁻¹)^2 + c₁ := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact pole_first h hu
  rw [he.deriv_eq]
  have hd := ((HasDerivAt.inv ((hasDerivAt_id s).const_sub S)
    (sub_ne_zero.mpr hs.2.ne')).pow 2).add_const c₁
  change HasDerivAt (fun u => ((S-u)⁻¹)^2 + c₁)
    ((2 : ℝ) * (S-s)⁻¹ ^ (2-1 : ℕ) * (- -1/(S-s)^2)) s at hd
  rw [hd.deriv]
  norm_num
  simp only [← inv_pow]
  ring

/-- Bounds up to the pole, with an explicit inverse distance factor. -/
theorem wall_deriv_pole_bound {D : Tests} (hD : D.Valid) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, 0 ≤ s → s < 2*D.σ^2 →
      deriv D.wall s ≤ C * (1 + (2*D.σ^2-s)⁻¹)^2 ∧
      deriv (deriv D.wall) s ≤ C * (1 + (2*D.σ^2-s)⁻¹)^3 := by
  let S := 2*D.σ^2
  have h := ConditionalWallLimit.wallFacts hD
  obtain ⟨a, ha, c₁, c₂, htop⟩ := h.top
  have hS : 0 < S := by have := h.sigma; positivity
  have hmax : max (0 : ℝ) a < S := max_lt hS ha
  obtain ⟨q, hq₀, hq⟩ := exists_between hmax
  have haq := (le_max_right (0 : ℝ) a).trans_lt hq₀
  have h1 : ContinuousOn (deriv D.wall) (Icc 0 q) := by
    intro s hs
    exact (ConditionalWallLimit.wall1_contDiffAt h (hs.2.trans_lt hq)).continuousAt
      |>.continuousWithinAt
  have h2 : ContinuousOn (deriv (deriv D.wall)) (Icc 0 q) := by
    intro s hs
    exact (ConditionalWallLimit.wall2_contDiffAt h (hs.2.trans_lt hq)).continuousAt
      |>.continuousWithinAt
  obtain ⟨C₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  obtain ⟨C₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
  let C := max (max C₁ C₂) (max (1 + |c₁|) 2)
  have hC : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 2).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun s hs hlt => ?_⟩
  let u := (S-s)⁻¹
  have hpos : 0 ≤ u := inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
  have hpow (m : ℕ) : 1 ≤ (1+u)^m := one_le_pow₀ (by linarith)
  by_cases hsq : s ≤ q
  · refine ⟨?_, ?_⟩
    · have hC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      exact ((le_abs_self _).trans (h₁ s ⟨hs, hsq⟩)).trans
        (hC₁.trans (le_mul_of_one_le_right (zero_le_one.trans hC) (hpow 2)))
    · have hC₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      exact ((le_abs_self _).trans (h₂ s ⟨hs, hsq⟩)).trans
        (hC₂.trans (le_mul_of_one_le_right (zero_le_one.trans hC) (hpow 3)))
  · have hps : s ∈ Ioo a S := ⟨haq.trans (lt_of_not_ge hsq), hlt⟩
    have hc₁ : 1 + |c₁| ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC₂ : 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    rw [pole_first htop hps, pole_second htop hps]
    change u^2 + c₁ ≤ C*(1+u)^2 ∧ 2*u^3 ≤ C*(1+u)^3
    have hle (m : ℕ) : u^m ≤ (1+u)^m := pow_le_pow_left₀ hpos (by linarith) _
    refine ⟨?_, mul_le_mul hC₂ (hle 3) (by positivity) (zero_le_one.trans hC)⟩
    calc
      _ ≤ (1+u)^2 + |c₁| * (1+u)^2 :=
        add_le_add (hle 2) ((le_abs_self _).trans
          (le_mul_of_one_le_right (abs_nonneg _) (hpow 2)))
      _ = (1+|c₁|)*(1+u)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _)

open ConditionalWallLimit in
open ConditionalInterpolation in
private theorem wall_clipped_pole {D : Tests} (ht : D.Valid) (ψ : PassProfile 1 2) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ m ≥ N₀, ∀ s : ℝ, 0 ≤ s →
        let S := 2*D.σ^2
        let u := min s (S - 1/(m : ℝ))
        0 ≤ u ∧ u < S ∧
          1 + (S-u)⁻¹ ≤ K * (1 + wallApprox D ψ m s) := by
  let h := wallFacts ht
  let S := 2*D.σ^2
  obtain ⟨a, ha, c₁, c₂, htop⟩ := h.top
  have hS : 0 < S := by have := h.sigma; positivity
  obtain ⟨q, hq, hqS⟩ := exists_between (show max (0 : ℝ) a < S from max_lt hS ha)
  have hq₀ : 0 < q := (le_max_left _ _).trans_lt hq
  have haq : a < q := (le_max_right _ _).trans_lt hq
  obtain ⟨n, hn⟩ := exists_nat_gt (2/(S-q))
  let N₀ := max 1 n
  let R := max ((S-q)⁻¹) (|c₁| * S + |c₂|)
  have hR : 0 ≤ R := (by positivity : 0 ≤ |c₁| * S + |c₂|).trans (le_max_right _ _)
  refine ⟨N₀, le_max_left _ _, 3+2*R, by linarith, fun m hm s hs => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hN : 2/(S-q) < (m : ℝ) := hn.trans_le (by
    exact_mod_cast (le_max_right 1 n).trans hm)
  have h2m : 2/(m : ℝ) < S-q := by
    have hmr := (div_lt_iff₀ (sub_pos.mpr hqS)).mp hN
    exact (div_lt_iff₀ hm₀).mpr (by linarith)
  let u := min s (S-1/(m : ℝ))
  let v := min s (S-2/(m : ℝ))
  have hdiv : 2/(m : ℝ) = 2*(1/(m : ℝ)) := by ring
  have h1m : (0 : ℝ) < 1/(m : ℝ) := by positivity
  have h₂m : (0 : ℝ) < 2/(m : ℝ) := by positivity
  have hv0 : 0 ≤ v := le_min hs (by linarith)
  have hvS : v < S := (min_le_right _ _).trans_lt (by linarith)
  have huv : v ≤ u := min_le_min le_rfl (by linarith)
  have huS : u < S := (min_le_right _ _).trans_lt (by linarith)
  have hdist : S-v ≤ 2*(S-u) := by
    by_cases hs' : s ≤ S-2/(m : ℝ)
    · have hu : u = s := min_eq_left (hs'.trans (by linarith))
      have hv : v = s := min_eq_left hs'
      rw [hu, hv]
      have : s < S := hs'.trans_lt (by linarith)
      linarith
    · have hv : v = S-2/(m : ℝ) := min_eq_right (le_of_not_ge hs')
      have hu : u ≤ S-1/(m : ℝ) := min_le_right _ _
      rw [hv]
      linarith
  have hinv : (S-u)⁻¹ ≤ 2*(S-v)⁻¹ := by
    rw [← one_div (S-u), ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (sub_pos.mpr huS) (sub_pos.mpr hvS)).mpr
    simpa using hdist
  have hwall : D.wall v ≤ wallApprox D ψ m s := by
    rw [← wallApprox_eq_wall h ψ hm1 (min_le_right s _)]
    simp only [wallApprox_eq_ramp]
    exact (wall_hump ht ψ m).monotone_ramp (min_le_left s _)
  have hf0 : 0 ≤ wallApprox D ψ m s := by
    rw [wallApprox_eq_ramp]
    exact (wall_hump ht ψ m).ramp_nonneg _
  have hvbound : (S-v)⁻¹ ≤ R + wallApprox D ψ m s := by
    by_cases hvq : v ≤ q
    · calc
        _ ≤ (S-q)⁻¹ := inv_anti₀ (sub_pos.mpr hqS) (sub_le_sub_left hvq _)
        _ ≤ R := le_max_left _ _
        _ ≤ _ := le_add_of_nonneg_right hf0
    · have hvq' := haq.trans (lt_of_not_ge hvq)
      have hval := htop v ⟨hvq', hvS⟩
      have he : |c₁ * v| ≤ |c₁| * S := by
        rw [abs_mul, abs_of_nonneg hv0]
        exact mul_le_mul_of_nonneg_left hvS.le (abs_nonneg _)
      have hr : |c₁ * v| + |c₂| ≤ R := (add_le_add he le_rfl).trans (le_max_right _ _)
      linarith [neg_abs_le (c₁*v), neg_abs_le c₂]
  change 0 ≤ u ∧ u < S ∧ 1 + (S-u)⁻¹ ≤ (3+2*R)*(1+wallApprox D ψ m s)
  exact ⟨hv0.trans huv, huS, by nlinarith [mul_nonneg hR hf0]⟩

open ConditionalWallLimit intervalIntegral in
private theorem wall_derivs_clip {D : Tests} (ht : D.Valid) (ψ : PassProfile 1 2)
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s)
    (hu0 : 0 ≤ min s (2*D.σ^2-1/(m : ℝ))) (huS : min s (2*D.σ^2-1/(m : ℝ)) < 2*D.σ^2) :
    let u := min s (2*D.σ^2 - 1/(m : ℝ))
    0 ≤ deriv (wallApprox D ψ m) s ∧
    deriv (wallApprox D ψ m) s ≤ deriv D.wall u ∧
    0 ≤ deriv (deriv (wallApprox D ψ m)) s ∧
    deriv (deriv (wallApprox D ψ m)) s ≤ deriv (deriv D.wall) u := by
  let h := wallFacts ht
  let S := 2*D.σ^2
  let u := min s (S-1/(m : ℝ))
  let k := wallWeight D ψ m
  have hk : Continuous k := (wallWeight_contDiff h ψ m).continuous
  have hf := funext (wallApprox_eq D ψ m)
  have hd : deriv (wallApprox D ψ m) s = ∫ r in (0 : ℝ)..s, k r := by
    rw [hf, prim_deriv hk]
  have hd2 : deriv (deriv (wallApprox D ψ m)) s = k s := by
    rw [hf, prim_deriv2 hk]
  have hIntegral : (∫ r in (0 : ℝ)..s, k r) = ∫ r in (0 : ℝ)..u, k r := by
    by_cases hs' : s ≤ S - 1/(m : ℝ)
    · rw [show u = s from min_eq_left hs']
    · have he : u = S - 1/(m : ℝ) := min_eq_right (le_of_not_ge hs')
      have hu' : u ≤ s := min_le_left _ _
      have hz : (∫ r in u..s, k r) = 0 := by
        refine integral_zero_ae (.of_forall fun r hr => ?_)
        rw [uIoc_of_le hu'] at hr
        exact wallWeight_zero_of_le ψ hm (he ▸ hr.1.le)
      rw [← integral_add_adjacent_intervals (hk.intervalIntegrable 0 u)
        (hk.intervalIntegrable u s), hz, add_zero]
  have hdom : ∀ r ∈ uIcc (0 : ℝ) u, r < S := by
    intro r hr
    rw [uIcc_of_le hu0] at hr
    exact hr.2.trans_lt huS
  have hc : ContinuousOn (deriv (deriv D.wall)) (uIcc (0 : ℝ) u) := by
    intro r hr
    exact (wall2_contDiffAt h (hdom r hr)).continuousAt.continuousWithinAt
  have hl : (∫ r in (0 : ℝ)..u, deriv (deriv D.wall) r) = deriv D.wall u := by
    have hAt (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) u) :
        HasDerivAt (deriv D.wall) (deriv (deriv D.wall) r) r :=
      ((wall1_contDiffAt h (hdom r hr)).differentiableAt (by simp)).hasDerivAt
    have hz := (wall_zero_near h (by have := h.sigma; positivity :
      (0 : ℝ) < D.σ^2/2)).deriv_eq
    rw [integral_eq_sub_of_hasDerivAt hAt hc.intervalIntegrable, hz, deriv_const, sub_zero]
  have hle (r : ℝ) (hr : r < S) : k r ≤ deriv (deriv D.wall) r := by
    unfold k wallWeight
    rw [ite_eq_left hr]
    exact mul_le_of_le_one_right (wall2_nonneg h hr)
      (sub_le_self _ (ψ.bounds _).1)
  dsimp only
  rw [hd, hd2]
  refine ⟨integral_nonneg hs (fun r _ => wallWeight_nonneg h ψ m r), ?_,
    wallWeight_nonneg h ψ m s, ?_⟩
  · rw [hIntegral, ← hl]
    exact integral_mono_on hu0 (hk.intervalIntegrable _ _) hc.intervalIntegrable
      (fun r hr => hle r (hdom r (by rwa [uIcc_of_le hu0])))
  · by_cases hs' : s ≤ S-1/(m : ℝ)
    · rw [min_eq_left hs'] at huS ⊢
      exact hle s huS
    · rw [show k s = 0 from wallWeight_zero_of_le ψ hm (le_of_not_ge hs')]
      exact wall2_nonneg h huS

open ConditionalInterpolation in
/-- The first two derivatives of every sufficiently large wall approximation are
controlled by polynomial powers of its own value. -/
theorem wall_derivs_value_bound {D : Tests} (ht : D.Valid) (ψ : PassProfile 1 2) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ m ≥ N₀, ∀ s : ℝ, 0 ≤ s →
        |deriv (wallApprox D ψ m) s| ≤ C*(1+wallApprox D ψ m s)^2 ∧
        |deriv (deriv (wallApprox D ψ m)) s| ≤ C*(1+wallApprox D ψ m s)^3 := by
  obtain ⟨N₀, hN₀, K, hK, hk⟩ := wall_clipped_pole ht ψ
  obtain ⟨P, hP, hp⟩ := wall_deriv_pole_bound ht
  refine ⟨N₀, hN₀, P*K^3, one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hK),
    fun m hm s hs => ?_⟩
  dsimp only at hk
  obtain ⟨hu0, huS, hku⟩ := hk m hm s hs
  obtain ⟨h0, h1, h2, h3⟩ := wall_derivs_clip ht ψ (hN₀.trans hm) hs hu0 huS
  obtain ⟨hp1, hp2⟩ := hp _ hu0 huS
  have h1ns : 0 ≤ 1+(2*D.σ^2-min s (2*D.σ^2-1/(m : ℝ)))⁻¹ :=
    add_nonneg zero_le_one (inv_nonneg.mpr (sub_nonneg.mpr huS.le))
  rw [abs_of_nonneg h0, abs_of_nonneg h2]
  refine ⟨h1.trans (hp1.trans ?_), h3.trans (hp2.trans ?_)⟩
  · calc
      _ ≤ P*(K*(1+wallApprox D ψ m s))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1ns hku _) (by linarith)
      _ = P*K^2*(1+wallApprox D ψ m s)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by norm_num)) (by linarith))
        (sq_nonneg _)
  · calc
      _ ≤ P*(K*(1+wallApprox D ψ m s))^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1ns hku _) (by linarith)
      _ = _ := by ring

open ConditionalInterpolation in
private theorem pen_derivs_bound {D : Tests} (ht : D.Valid)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) :
    ContDiff ℝ (⊤ : ℕ∞) (penExtension D χ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv (penExtension D χ) s| ≤ C ∧
        |deriv (deriv (penExtension D χ)) s| ≤ C := by
  obtain ⟨η, c, S, hp, he⟩ := penalty_hump ht χ
  have hpen : penExtension D χ = ramp η := funext he
  rw [hpen]
  have hc : HasCompactSupport η := HasCompactSupport.intro
    (isCompact_Icc (a := c) (b := S)) fun s hs => by
      rcases lt_or_ge s c with hl | hl
      · exact hp.low s hl
      · exact hp.high s (lt_of_not_ge fun hu => hs ⟨hl, hu⟩)
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hp.smooth.continuous
  refine ⟨ramp_smooth hp.smooth, max (slope η S) A,
    (hp.slope_nonneg _).trans (le_max_left _ _), fun s => ?_⟩
  rw [deriv_ramp hp.smooth.continuous, deriv_slope hp.smooth.continuous,
    abs_of_nonneg (hp.slope_nonneg s)]
  exact ⟨(hp.slope_le s).trans (le_max_left _ _), (hA s).trans (le_max_right _ _)⟩

open ConditionalWallLimit in
open ConditionalInterpolation in
/-- Profile bounds for the actual site penalty plus the wall divided by the strength. -/
theorem siteProfile_derivs {D : Tests} (ht : D.Valid)
    (pen : PassProfile (2*D.σ^2) (4*D.σ^2)) (wall : PassProfile 1 2) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ m ≥ N₀, ∀ b : ℝ, 1 ≤ b →
      let F := fun s => penExtension D pen s + wallApprox D wall m s / b
      ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ s : ℝ, 0 ≤ s →
        |deriv F s| ≤ C*(1+wallApprox D wall m s)^2 ∧
        |deriv (deriv F) s| ≤ C*(1+wallApprox D wall m s)^3 := by
  obtain ⟨hpen, P, hP, hp⟩ := pen_derivs_bound ht pen
  obtain ⟨N₀, hN₀, M, hM, hm⟩ := wall_derivs_value_bound ht wall
  refine ⟨N₀, hN₀, P+M, by linarith, fun m hm₀ b hb => ?_⟩
  have hw : ContDiff ℝ (⊤ : ℕ∞) (wallApprox D wall m) := by
    rw [funext (wallApprox_eq D wall m)]
    exact prim_contDiff (wallWeight_contDiff (wallFacts ht) wall m)
  have d1 : deriv (fun s => penExtension D pen s + wallApprox D wall m s / b) =
      (fun s => deriv (penExtension D pen) s + deriv (wallApprox D wall m) s / b) := by
    funext s
    rw [deriv_fun_add (hpen.differentiable (by simp) s)
      ((hw.differentiable (by simp) s).div_const b), deriv_div_const]
  have hd12 {f : ℝ → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) :
      Differentiable ℝ (deriv f) := by
    refine ((h.of_le (show (1 : WithTop ℕ∞)+1 ≤ ↑(⊤ : ℕ∞) by simp)).deriv').differentiable
      one_ne_zero
  have d2 (s : ℝ) : deriv (deriv (fun s => penExtension D pen s + wallApprox D wall m s / b)) s =
      deriv (deriv (penExtension D pen)) s + deriv (deriv (wallApprox D wall m)) s / b := by
    rw [d1, deriv_fun_add (hd12 hpen s) ((hd12 hw s).div_const b), deriv_div_const]
  refine ⟨hpen.add (hw.div_const b), fun s hs => ?_⟩
  rw [d2, d1]
  have hcomb (k : ℕ) {p q : ℝ} (h₁ : |p| ≤ P) (h₂ : |q| ≤ M*(1+wallApprox D wall m s)^k) :
      |p+q/b| ≤ (P+M)*(1+wallApprox D wall m s)^k := by
    have hws : 0 ≤ wallApprox D wall m s := by
      rw [wallApprox_eq_ramp]
      exact (wall_hump ht wall m).ramp_nonneg _
    have hpw : 1 ≤ (1+wallApprox D wall m s)^k :=
      one_le_pow₀ (by linarith)
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_nonneg (zero_le_one.trans hb), add_mul]
    exact add_le_add (h₁.trans (le_mul_of_one_le_right hP hpw))
      ((div_le_self (abs_nonneg _) hb).trans h₂)
  exact ⟨hcomb 2 (hp s).1 (hm m hm₀ s hs).1, hcomb 3 (hp s).2 (hm m hm₀ s hs).2⟩

end

end SigmaModel.ConditionalInverse

