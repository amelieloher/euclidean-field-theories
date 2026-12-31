module

public import KPZ.Statements.Sec06.Analysis
import KPZ.Proofs.Sec05.Grid.Heat

/-! Comparison of the periodised heat ratio with its central lift. -/

open scoped ENNReal

namespace KPZ

private noncomputable def liftVector (m : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 fun i => (m i : ℝ)

private noncomputable def ratioLatticeEquiv (l : ℝ≥0∞) (hl : l.toReal ≠ 0) :
    (Fin 2 → ℤ) ≃ lattice l :=
  Equiv.ofInjective (fun m => l.toReal • liftVector m) (by
    intro m n h
    funext i
    have hi := congrArg (fun z : Plane => z i) h
    change l.toReal * (m i : ℝ) = l.toReal * (n i : ℝ) at hi
    exact_mod_cast mul_left_cancel₀ hl hi)

private theorem norm_lift_ge_one {m : Fin 2 → ℤ} (hm : m ≠ 0) :
    1 ≤ ‖liftVector m‖ := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  have hi' : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact hi'.trans (PiLp.norm_apply_le (liftVector m) i)

private theorem heat_ratio_decay {L s : ℝ} (hL : 1 ≤ L) (hs : 1 ≤ s) (hs₂ : s ≤ 2)
    {x : Plane} (hx : ‖x‖ ≤ L / 4) {m : Fin 2 → ℤ} (hm : m ≠ 0) :
    heatKernel s (x - L • liftVector m) ≤
      heatKernel s x * (Real.exp (-L ^ 2 / 16) *
        Real.exp (-‖liftVector m‖ ^ 2 / 16)) := by
  let b := ‖liftVector m‖
  have hb : 1 ≤ b := norm_lift_ge_one hm
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hs₀ : 0 < 2 * s := by linarith
  have hLb : L ≤ L * b := by nlinarith only [mul_nonneg hL₀ (sub_nonneg.mpr hb)]
  have ht := norm_sub_le (x - L • liftVector m) x
  rw [show x - L • liftVector m - x = -(L • liftVector m) by abel,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL₀] at ht
  change L * b ≤ ‖x - L • liftVector m‖ + ‖x‖ at ht
  have hr : 0 ≤ L * b - ‖x‖ := by linarith
  have hsq := pow_le_pow_left₀ hr (show L * b - ‖x‖ ≤ ‖x - L • liftVector m‖ by linarith) 2
  have hcross := mul_le_mul_of_nonneg_left (show 2 * ‖x‖ ≤ L * b / 2 by linarith)
    (show 0 ≤ L * b by positivity)
  have hd : (L * b) ^ 2 / 2 ≤ ‖x - L • liftVector m‖ ^ 2 - ‖x‖ ^ 2 := by
    nlinarith only [hsq, hcross]
  have hL₂ : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hb₂ : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have hh : L ^ 2 + b ^ 2 ≤ 2 * (L * b) ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hb₂),
      mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hL₂)]
  have ha : (L ^ 2 / 16 + b ^ 2 / 16) * (2 * s) ≤ (L * b) ^ 2 / 2 := by
    calc
      _ ≤ (L ^ 2 / 16 + b ^ 2 / 16) * 4 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by linarith
  unfold heatKernel
  simp only [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  change -‖x - L • liftVector m‖ ^ 2 / (2 * s) ≤
    -‖x‖ ^ 2 / (2 * s) + (-L ^ 2 / 16 + -b ^ 2 / 16)
  apply (div_le_iff₀ hs₀).mpr
  rw [add_mul, div_mul_cancel₀ _ hs₀.ne']
  nlinarith only [ha, hd]

public theorem periodisedHeatRatio_partComparison : PeriodisedHeatRatio.partComparison.Stmt := by
  let w (m : Fin 2 → ℤ) := Real.exp (-‖liftVector m‖ ^ 2 / 16)
  have hw : Summable w := by
    let e := ratioLatticeEquiv 1 (by simp)
    have h := (e.summable_iff.mpr (grid_summable_heat (l := 1) (by simp) (B := 8)
      (by norm_num) 0)).mul_left (2 * Real.pi * 8)
    convert h using 1
    ext m
    have he : (e m : Plane) = liftVector m := by
      change (1 : ℝ≥0∞).toReal • liftVector m = _
      simp
    change w m = 2 * Real.pi * 8 * heatKernel 8 (0 - (e m : Plane))
    rw [he, zero_sub, heatKernel, norm_neg]
    norm_num [w]
    field_simp [Real.pi_ne_zero]
  let W := ∑' m, w m
  have hW : 0 ≤ W := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨1 / 16, 2 * W + 1, by norm_num, by linarith, ?_⟩
  intro l hl hlt s hs U hU f _ hf
  have hL : 1 ≤ l.toReal := by
    simpa using ENNReal.toReal_mono hlt.ne hl
  have hL₀ : 0 < l.toReal := zero_lt_one.trans_le hL
  have hs₀ : 0 < s := zero_lt_one.trans_le hs.1
  let e := ratioLatticeEquiv l hL₀.ne'
  dsimp only
  constructor
  · intro x
    let p (m : Fin 2 → ℤ) := heatKernel s (x - e m)
    have hp : Summable p :=
      (e.summable_iff (f := fun y : lattice l => heatKernel s (x - y))).mpr
        (grid_summable_heat hL₀ hs₀ x)
    have hn (m) : 0 < p m := by unfold p heatKernel; positivity
    have hd : 0 < ∑' m, p m := (hn 0).trans_le (hp.le_tsum 0 fun m _ => (hn m).le)
    let g (m : Fin 2 → ℤ) := p m * f (x - e m)
    have hg_le (m) : |g m| ≤ U * p m := by
      rw [show g m = p m * f (x - e m) by rfl, abs_mul, abs_of_pos (hn m), mul_comm]
      exact mul_le_mul_of_nonneg_right (hf _) (hn m).le
    have hg : Summable fun m => |g m| :=
      (hp.mul_left U).of_nonneg_of_le (fun _ => abs_nonneg _) hg_le
    simp only [periodize, ← e.tsum_eq]
    change |(∑' m, g m) / (∑' m, p m)| ≤ U
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, ← tsum_mul_left]
    exact (by simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := g) (by simpa only [Real.norm_eq_abs] using hg) :
      |∑' m, g m| ≤ ∑' m, |g m|).trans (hg.tsum_le_tsum hg_le (hp.mul_left _))
  · intro x hx
    let p (m : Fin 2 → ℤ) := heatKernel s (x - e m)
    have hp : Summable p :=
      (e.summable_iff (f := fun y : lattice l => heatKernel s (x - y))).mpr
        (grid_summable_heat hL₀ hs₀ x)
    have hn (m) : 0 < p m := by unfold p heatKernel; positivity
    have he : (e 0 : Plane) = 0 := by
      change l.toReal • liftVector 0 = _
      rw [show liftVector 0 = 0 by ext i; change ((0 : ℤ) : ℝ) = 0; exact Int.cast_zero, smul_zero]
    have hp₀ : p 0 = heatKernel s x := by simp [p, he]
    have hpd : p 0 ≤ ∑' m, p m := hp.le_tsum 0 fun m _ => (hn m).le
    have hd : 0 < ∑' m, p m := (hn 0).trans_le hpd
    let g (m : Fin 2 → ℤ) := p m * f (x - e m)
    have hg_le (m) : |g m| ≤ U * p m := by
      rw [show g m = p m * f (x - e m) by rfl, abs_mul, abs_of_pos (hn m), mul_comm]
      exact mul_le_mul_of_nonneg_right (hf _) (hn m).le
    have hg : Summable g := summable_norm_iff.mp (by
      simp only [Real.norm_eq_abs]
      exact (hp.mul_left U).of_nonneg_of_le (fun _ => abs_nonneg _) hg_le)
    let a (m : Fin 2 → ℤ) := g m - p m * f x
    let E := Real.exp (-l.toReal ^ 2 / 16)
    let K := 2 * U * (∑' m, p m) * E
    have ha (m) : |a m| ≤ K * w m := by
      by_cases hm : m = 0
      · subst m
        simp only [a, g, he, sub_zero, sub_self, abs_zero]
        positivity
      have hdiff : |f (x - e m) - f x| ≤ 2 * U :=
        (abs_sub _ _).trans (by linarith only [hf (x - e m), hf x])
      have hdecay : p m ≤ p 0 * (E * w m) := by
        rw [hp₀]
        exact heat_ratio_decay hL hs.1 hs.2 hx hm
      calc
        _ = p m * |f (x - e m) - f x| := by
          simp only [a, g, ← mul_sub, abs_mul, abs_of_pos (hn m)]
        _ ≤ p m * (2 * U) := mul_le_mul_of_nonneg_left hdiff (hn m).le
        _ ≤ _ := by
          dsimp only [K]
          calc
            p m * (2 * U) ≤ (p 0 * (E * w m)) * (2 * U) :=
              mul_le_mul_of_nonneg_right hdecay (by positivity)
            _ ≤ ((∑' m, p m) * (E * w m)) * (2 * U) := by
              gcongr
            _ = _ := by ring
    have habs : Summable (fun m => |a m|) :=
      (hw.mul_left K).of_nonneg_of_le (fun _ => abs_nonneg _) ha
    have ht : |∑' m, a m| ≤ K * W := by
      rw [← tsum_mul_left]
      exact (by simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := a) (by simpa only [Real.norm_eq_abs] using habs) :
        |∑' m, a m| ≤ ∑' m, |a m|).trans (habs.tsum_le_tsum ha (hw.mul_left K))
    have hsum : (∑' m, a m) = (∑' m, g m) - (∑' m, p m) * f x := by
      rw [show a = (fun m => g m - p m * f x) by rfl, hg.tsum_sub (hp.mul_right _),
        tsum_mul_right]
    simp only [periodize, ← e.tsum_eq]
    rw [show -(1 / 16 : ℝ) * l.toReal ^ 2 = -l.toReal ^ 2 / 16 by ring]
    change |(∑' m, g m) / (∑' m, p m) - f x| ≤ (2 * W + 1) * U * E
    rw [div_sub' hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd, ← hsum]
    refine ht.trans ?_
    dsimp only [K]
    have hE : 0 ≤ E := (Real.exp_pos _).le
    nlinarith only [mul_nonneg (mul_nonneg hU hE) hd.le]

end KPZ
