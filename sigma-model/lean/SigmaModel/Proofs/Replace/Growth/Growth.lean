module

public import SigmaModel.Proofs.Replace.Growth.Radial

/-! CompactReplaceGrowth, P2:L1282–1290: radial and averaged Hessian bounds. -/

public section

open MeasureTheory Set
open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.ReplaceGrowth

noncomputable section

private theorem scale_ge_one {lam r : ℝ} (hlam : 0 ≤ lam) : 1 ≤ scale lam r := by
  unfold scale
  linarith [mul_nonneg hlam (Real.sqrt_nonneg r)]

private theorem scale_mono {lam s t : ℝ} (hlam : 0 ≤ lam) (hst : s ≤ t) :
    scale lam s ≤ scale lam t := by
  unfold scale
  gcongr

private theorem scale_quarter {lam r s : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    (hrs : r / 4 ≤ s) : scale lam r / 2 ≤ scale lam s := by
  have hs : 0 ≤ s := (by positivity : 0 ≤ r/4).trans hrs
  have h : Real.sqrt r / 2 ≤ Real.sqrt s := by
    have he := Real.sqrt_le_sqrt hrs
    rw [Real.sqrt_div hr, show Real.sqrt 4 = 2 by
      rw [← show (2:ℝ)^2 = 4 by norm_num, Real.sqrt_sq (by norm_num)]] at he
    exact he
  unfold scale
  linarith [mul_le_mul_of_nonneg_left h hlam]

theorem W_eq_scale {lam r : ℝ} (hr : 0 ≤ r) : W lam r = scale lam r * r^2 := by
  unfold W scale p
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r 2]
  rw [show (5/2:ℝ) = 1/2 + (↑(2:ℕ):ℝ) by norm_num, Real.rpow_add' hr]
  · ring
  · norm_num

private theorem radial_integrand_bounds (d : Tests) (hd : d.Valid) {c s : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) :
    min c 1 / 5 * scale (lambda d) (Real.sqrt (2*s)) ≤ radialCoeff d c s ∧
    radialCoeff d c s ≤ max c 1 * scale (lambda d) (Real.sqrt (2*s)) := by
  have h := radialCoeff_bounds d hd hc (Real.sqrt_nonneg (2*s))
  rw [Real.sq_sqrt (by positivity), show 2*s/2 = s by ring] at h
  exact h

private theorem Xi_bounds (d : Tests) (hd : d.Valid) {c : ℝ} (hc : 0 < c)
    (v : Amb 3) :
    min c 1 / 40 * W (lambda d) ‖v‖ ≤ Xi d c v ∧
    Xi d c v ≤ max c 1 * W (lambda d) ‖v‖ := by
  let r := ‖v‖
  let k := min c 1 / 5
  let K := max c 1
  have hk : 0 ≤ k := div_nonneg (le_min hc.le zero_le_one) (by norm_num)
  have hK : 0 ≤ K := zero_le_one.trans (le_max_right _ _)
  have hl := lambda_nonneg d hd
  have hs : Continuous (radialCoeff d c) := (radialCoeff_smooth d c).continuous
  have hr : 0 ≤ r := norm_nonneg _
  rw [Xi_integral, W_eq_scale hr]
  change min c 1 / 40 * (scale (lambda d) r * r^2) ≤
      (∫ s in (0:ℝ)..r^2/2, radialCoeff d c s) ∧
    (∫ s in (0:ℝ)..r^2/2, radialCoeff d c s) ≤ K*(scale (lambda d) r*r^2)
  have hup : (∫ s in (0:ℝ)..r^2/2, radialCoeff d c s) ≤
      ∫ _ in (0:ℝ)..r^2/2, K*scale (lambda d) r := by
    apply intervalIntegral.integral_mono_on (by positivity) (hs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro s h
    have hsr : Real.sqrt (2*s) ≤ r := (Real.sqrt_le_left hr).2 (by linarith [h.2])
    exact (radial_integrand_bounds d hd hc h.1).2.trans
      (mul_le_mul_of_nonneg_left (scale_mono hl hsr) hK)
  have hlo : (∫ _ in r^2/4..r^2/2, k * (scale (lambda d) r / 2)) ≤
      ∫ s in r^2/4..r^2/2, radialCoeff d c s := by
    apply intervalIntegral.integral_mono_on (by nlinarith [sq_nonneg r])
      (continuous_const.intervalIntegrable _ _) (hs.intervalIntegrable _ _)
    intro s h
    have hs0 : 0 ≤ s := (by positivity : 0 ≤ r^2/4).trans h.1
    have hsr : r/4 ≤ Real.sqrt (2*s) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).2
      nlinarith [h.1, sq_nonneg r]
    exact (mul_le_mul_of_nonneg_left (scale_quarter hl hr hsr) hk).trans
      (radial_integrand_bounds d hd hc hs0).1
  have hn : 0 ≤ ∫ s in (0:ℝ)..r^2/4, radialCoeff d c s := by
    apply intervalIntegral.integral_nonneg (by positivity)
    intro s h
    exact (mul_nonneg hk (zero_le_one.trans (scale_ge_one hl))).trans
      (radial_integrand_bounds d hd hc h.1).1
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hs.intervalIntegrable (μ := volume) 0 (r^2/4)) (hs.intervalIntegrable (r^2/4) (r^2/2))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hup
  simp only [sub_zero] at hup
  refine ⟨?_, ?_⟩
  · dsimp [k] at hlo
    linarith only [hlo, hadd, hn]
  · have hh : 0 ≤ K * (scale (lambda d) r * r^2) :=
      mul_nonneg hK (mul_nonneg (zero_le_one.trans (scale_ge_one hl)) (sq_nonneg r))
    linarith only [hup, hh]

private theorem hessian_bounds (d : Tests) (hd : d.Valid) {c : ℝ} (hc : 0 < c)
    (v h : Amb 3) :
    min c 1 / 5 * scale (lambda d) ‖v‖ * ‖h‖^2 ≤
      inner ℝ h (fderiv ℝ (gradient (Xi d c)) v h) ∧
    ‖fderiv ℝ (gradient (Xi d c)) v h‖ ≤ (2*max c 1+1) * scale (lambda d) ‖v‖ * ‖h‖ := by
  let s := ‖v‖^2/2
  let b := radialCoeff d c s
  let db := deriv (radialCoeff d c) s
  let A := scale (lambda d) ‖v‖
  let K := max c 1
  have hA : 1 ≤ A := scale_ge_one (lambda_nonneg d hd)
  have hb := radialCoeff_bounds d hd hc (norm_nonneg v)
  change min c 1 / 5 * A ≤ b ∧ b ≤ K*A at hb
  obtain ⟨hdb, hdb'⟩ := radialCoeff_deriv_bounds d hd c hc (s := s) (by positivity)
  change 0 ≤ db at hdb
  change s*db ≤ (b+1)/4 at hdb'
  have hb0 : 0 ≤ b := (mul_nonneg (div_nonneg (le_min hc.le zero_le_one) (by norm_num))
    (zero_le_one.trans hA)).trans hb.1
  rw [Xi_hessian_apply]
  change min c 1 / 5 * A * ‖h‖^2 ≤ inner ℝ h (b • h + (db * inner ℝ v h) • v) ∧
    ‖b • h + (db * inner ℝ v h) • v‖ ≤ (2*K+1)*A*‖h‖
  constructor
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm h v]
    nlinarith [mul_le_mul_of_nonneg_right hb.1 (sq_nonneg ‖h‖),
      mul_nonneg hdb (sq_nonneg (inner ℝ h v))]
  · have hterm : db * ‖v‖^2 ≤ (b+1)/2 := by
      dsimp [s] at hdb'
      linarith
    have habs := abs_real_inner_le_norm v h
    calc
      _ ≤ ‖b • h‖ + ‖(db * inner ℝ v h) • v‖ := norm_add_le _ _
      _ = b * ‖h‖ + db * |inner ℝ v h| * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hb0, abs_of_nonneg hdb]
      _ ≤ b * ‖h‖ + db * (‖v‖ * ‖h‖) * ‖v‖ := by gcongr
      _ = (b + db * ‖v‖^2)*‖h‖ := by ring
      _ ≤ (2*K+1)*A*‖h‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        nlinarith only [hterm, hb.2, hA, show 0 ≤ K*A by
          exact mul_nonneg (zero_le_one.trans (le_max_right _ _)) (zero_le_one.trans hA)]

private theorem integral_lower_subinterval {f : ℝ → ℝ} (hf : Continuous f)
    {a b L : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hn : ∀ t ∈ Icc 0 1, 0 ≤ f t) (hL : ∀ t ∈ Icc a b, L ≤ f t) :
    (b-a)*L ≤ ∫ t in (0:ℝ)..1, f t := by
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 a) (hf.intervalIntegrable a b)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 b) (hf.intervalIntegrable b 1)
  have h₃ : 0 ≤ ∫ t in (0:ℝ)..a, f t :=
    intervalIntegral.integral_nonneg ha (fun t ht => hn t ⟨ht.1, ht.2.trans (hab.trans hb)⟩)
  have h₄ : 0 ≤ ∫ t in b..1, f t :=
    intervalIntegral.integral_nonneg hb (fun t ht => hn t ⟨ha.trans (hab.trans ht.1), ht.2⟩)
  have h₅ := intervalIntegral.integral_mono_on hab
    ((continuous_const (y := L)).intervalIntegrable _ _)
    (hf.intervalIntegrable (μ := volume) a b) hL
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₅
  linarith

private theorem segment_norm_upper (v w : Amb 3) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖(1-t) • v + t • w‖ ≤ ‖v‖ + ‖w‖ := by
  calc
    _ ≤ ‖(1-t) • v‖ + ‖t • w‖ := norm_add_le _ _
    _ = (1-t)*‖v‖ + t*‖w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.norm_of_nonneg ht.1]
    _ ≤ _ := by nlinarith only [mul_nonneg ht.1 (norm_nonneg v),
      mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg w)]

private theorem segment_norm_lower_left (v w : Amb 3) (hv : ‖w‖ ≤ ‖v‖)
    {t : ℝ} (ht : t ∈ Icc 0 (1/4)) :
    (‖v‖ + ‖w‖)/4 ≤ ‖(1-t) • v + t • w‖ := by
  have h := norm_sub_le ((1-t) • v + t • w) (t • w)
  rw [add_sub_cancel_right, norm_smul, norm_smul,
    Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1] at h
  nlinarith only [h, hv,
    mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ ‖v‖ + ‖w‖ by positivity)]

private theorem segment_norm_lower_right (v w : Amb 3) (hw : ‖v‖ ≤ ‖w‖)
    {t : ℝ} (ht : t ∈ Icc (3/4) 1) :
    (‖v‖ + ‖w‖)/4 ≤ ‖(1-t) • v + t • w‖ := by
  have h := segment_norm_lower_left w v hw (t := 1-t) ⟨by linarith [ht.2],
    by linarith [ht.1]⟩
  rwa [sub_sub_cancel, add_comm ‖w‖, add_comm (t • w)] at h

private theorem averaged_hessian (d : Tests) (hd : d.Valid) {c : ℝ} (hc : 0 < c)
    (v w h : Amb 3) :
    let A := scale (lambda d) (‖v‖ + ‖w‖)
    let T := ∫ t in (0 : ℝ)..1, fderiv ℝ (gradient (Xi d c)) ((1-t) • v + t • w) h
    min c 1 / 40 * A * ‖h‖^2 ≤ inner ℝ h T ∧
    ‖T‖ ≤ (2*max c 1+1)*A*‖h‖ := by
  let A := scale (lambda d) (‖v‖+‖w‖)
  let F := fun t : ℝ => fderiv ℝ (gradient (Xi d c)) ((1-t) • v + t • w) h
  let k := min c 1 / 5
  let K := 2*max c 1+1
  have hk : 0 ≤ k := div_nonneg (le_min hc.le zero_le_one) (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; linarith [le_max_right c 1]
  have hl := lambda_nonneg d hd
  have hF : Continuous F := by
    simp only [F, Xi_hessian_apply]
    have hd' : Continuous (deriv (radialCoeff d c)) :=
      (radialCoeff_smooth d c).continuous_deriv (by simp)
    have hc' := (radialCoeff_smooth d c).continuous
    have hz : Continuous (fun t : ℝ => (1-t) • v + t • w) := by fun_prop
    have hs : Continuous (fun t : ℝ => ‖(1-t) • v + t • w‖^2/2) := by
      exact (hz.norm.pow 2).div_const 2
    exact ((hc'.comp hs).smul continuous_const).add
      (((hd'.comp hs).mul (hz.inner continuous_const)).smul hz)
  have hp : Continuous (fun t => inner ℝ h (F t)) := continuous_const.inner hF
  have hpos (t : ℝ) : 0 ≤ inner ℝ h (F t) :=
    (mul_nonneg (mul_nonneg hk (zero_le_one.trans (scale_ge_one hl)))
      (sq_nonneg ‖h‖)).trans (hessian_bounds d hd hc _ _).1
  have hlow (t : ℝ) (ht : (‖v‖+‖w‖)/4 ≤ ‖(1-t) • v+t • w‖) :
      k*(A/2)*‖h‖^2 ≤ inner ℝ h (F t) := by
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (scale_quarter hl (by positivity) ht) hk)
      (sq_nonneg ‖h‖)).trans (hessian_bounds d hd hc _ _).1
  have hi : (1/4:ℝ)*(k*(A/2)*‖h‖^2) ≤ ∫ t in (0:ℝ)..1, inner ℝ h (F t) := by
    by_cases hv : ‖w‖ ≤ ‖v‖
    · have hh := integral_lower_subinterval hp (a := 0) (b := 1/4)
        (by norm_num) (by norm_num) (by norm_num) (fun t _ => hpos t)
        (fun t ht => hlow t (segment_norm_lower_left v w hv ht))
      simpa only [sub_zero] using hh
    · have hh := integral_lower_subinterval hp (a := 3/4) (b := 1)
        (by norm_num) (by norm_num) (by norm_num) (fun t _ => hpos t)
        (fun t ht => hlow t (segment_norm_lower_right v w (by linarith) ht))
      rwa [show (1:ℝ)-3/4 = 1/4 by norm_num] at hh
  change min c 1 / 40 * A * ‖h‖^2 ≤ inner ℝ h (∫ t in (0:ℝ)..1, F t) ∧
    ‖∫ t in (0:ℝ)..1, F t‖ ≤ K*A*‖h‖
  have he := (innerSL ℝ h).intervalIntegral_comp_comm (hF.intervalIntegrable (μ := volume) 0 1)
  simp only [innerSL_apply_apply] at he
  rw [← he]
  constructor
  · dsimp [k] at hi
    linarith only [hi]
  · apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
    calc
      _ ≤ ∫ _ in (0:ℝ)..1, K*A*‖h‖ := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (hF.norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        intro t ht
        exact (hessian_bounds d hd hc _ _).2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (scale_mono hl (segment_norm_upper v w ht)) hK)
          (norm_nonneg h))
      _ = _ := by simp

end

end SigmaModel.ReplaceGrowth

namespace SigmaModel

open ReplaceGrowth

theorem CompactReplaceGrowth.proof : CompactReplaceGrowth.Stmt := by
  intro c hc
  refine ⟨min c 1 / 40, 2*max c 1+1, div_pos (lt_min hc zero_lt_one) (by norm_num),
    by linarith [le_max_right c 1], ?_⟩
  intro d hd
  refine ⟨(Xi_smooth d c).of_le (by simp), ?_, averaged_hessian d hd hc⟩
  intro v
  obtain ⟨hl, hu⟩ := Xi_bounds d hd hc v
  refine ⟨hl, hu.trans ?_⟩
  apply mul_le_mul_of_nonneg_right (by linarith [le_max_right c 1])
  rw [W_eq_scale (norm_nonneg v)]
  exact mul_nonneg (zero_le_one.trans (scale_ge_one (lambda_nonneg d hd))) (sq_nonneg _)

end SigmaModel
