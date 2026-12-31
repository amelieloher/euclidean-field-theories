module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import SigmaModel.Defs.Stiff.Potential

/-!
The block means of the fine spins do not vanish. `GradCompactLift.Stmt` (the target of this
part, Paper 2) does not assume this; it follows from the continuity of the regularized
potential, since the normalized direction of a mean jumps at a simple zero.
-/

public section

namespace SigmaModel.GradCompactLift

open Set Filter Metric SigmaModel.Stiff SigmaModel.Compact
open scoped Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem norm_cutCoord_le {d : ℕ} (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ)
    (z : Amb d) : ‖cutCoord χ τ z‖ ≤ τ / 16 := by
  unfold cutCoord
  rw [norm_smul, Real.norm_of_nonneg (χ.bounds _).1]
  rcases le_total (1 / 16) (‖z‖ / τ) with h | h
  · rw [χ.zero _ h, zero_mul]
    positivity
  · have h1 : ‖z‖ ≤ τ / 16 := by
      have := (div_le_iff₀ hτ).mp h
      linarith
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.bounds _).2).trans h1

/-- A tangent direction which changes the cut coordinate at first order. -/
private theorem exists_direction {d : ℕ} (hd : 2 ≤ d) (χ : PassProfile (1/32) (1/16))
    (τ : ℝ) {a : Amb d} (ha : a ≠ 0 → cutCoord χ τ a ≠ 0) :
    ∃ w e : Amb d, e ≠ 0 ∧ inner ℝ (cutCoord χ τ a) e = 0 ∧
      HasDerivAt (fun t : ℝ => cutCoord χ τ (a + t • w)) e 0 := by
  -- a nonzero vector orthogonal to `a`
  obtain ⟨w, hw, haw⟩ : ∃ w : Amb d, w ≠ 0 ∧ inner ℝ a w = 0 := by
    have h1 : (Submodule.span ℝ {a})ᗮ ≠ ⊥ := by
      intro h
      have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {a})
      rw [h, finrank_bot, add_zero, finrank_euclideanSpace_fin] at h2
      have h3 := finrank_span_le_card (R := ℝ) ({a} : Set (Amb d))
      rw [toFinset_singleton, Finset.card_singleton] at h3
      omega
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp h1
    exact ⟨w, hw0, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw⟩
  set h0 : ℝ := χ.f (‖a‖ / τ) with hh0
  -- the radial factor has derivative zero along the line
  have hr : HasDerivAt (fun t : ℝ => χ.f (‖a + t • w‖ / τ)) 0 0 := by
    by_cases ha0 : a = 0
    · have h1 : (fun t : ℝ => χ.f (‖a + t • w‖ / τ)) =ᶠ[𝓝 0] fun _ => 1 := by
        have h2 : Tendsto (fun t : ℝ => ‖a + t • w‖ / τ) (𝓝 0) (𝓝 0) := by
          have h3 : Continuous fun t : ℝ => ‖a + t • w‖ / τ := by fun_prop
          have h4 := h3.tendsto 0
          simpa [ha0] using h4
        filter_upwards [h2.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))]
          with t ht using χ.one _ (le_of_lt ht)
      exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq h1
    · have h1 : HasDerivAt (fun t : ℝ => a + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
      have h2 : DifferentiableAt ℝ (fun v : Amb d => χ.f (‖v‖ / τ)) a := by
        have h3 : DifferentiableAt ℝ (fun v : Amb d => ‖v‖ / τ) a := by
          have h4 : DifferentiableAt ℝ (fun v : Amb d => ‖v‖) a :=
            (contDiffAt_norm ℝ (n := 1) ha0).differentiableAt one_ne_zero
          simpa only [div_eq_mul_inv] using h4.mul_const τ⁻¹
        exact ((χ.smooth.differentiable (by simp)) _).comp a h3
      have h4 : HasDerivAt (fun t : ℝ => χ.f (‖a + t • w‖ / τ))
          (fderiv ℝ (fun v : Amb d => χ.f (‖v‖ / τ)) a w) 0 := by
        have h5 := h2.hasFDerivAt
        rw [show a = a + (0 : ℝ) • w by simp] at h5
        have h6 := h5.comp_hasDerivAt (0 : ℝ) h1
        simpa [Function.comp_def] using h6
      -- the function of `t` is even
      have heven (t : ℝ) : χ.f (‖a + (-t) • w‖ / τ) = χ.f (‖a + t • w‖ / τ) := by
        have h5 : ‖a + (-t) • w‖ = ‖a + t • w‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_add_sq_real,
            inner_smul_right, inner_smul_right, haw, norm_smul, norm_smul, norm_neg]
          ring
        rw [h5]
      have h6 : HasDerivAt (fun t : ℝ => χ.f (‖a + (-t) • w‖ / τ))
          (-(fderiv ℝ (fun v : Amb d => χ.f (‖v‖ / τ)) a w)) 0 := by
        have h7 := h4
        rw [show (0 : ℝ) = -0 by simp] at h7
        have h8 := h7.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        simpa [Function.comp_def] using h8
      simp only [heven] at h6
      have h9 := h4.unique h6
      have h10 : fderiv ℝ (fun v : Amb d => χ.f (‖v‖ / τ)) a w = 0 := by linarith
      rwa [h10] at h4
  have hne : h0 ≠ 0 := by
    by_cases ha0 : a = 0
    · rw [hh0, ha0, norm_zero, zero_div, χ.one 0 (by norm_num)]
      exact one_ne_zero
    · intro h
      exact ha ha0 (by rw [cutCoord, ← hh0, h, zero_smul])
  refine ⟨w, h0 • w, smul_ne_zero hne hw, ?_, ?_⟩
  · unfold cutCoord
    rw [inner_smul_left, inner_smul_right, haw]
    simp
  · have h1 : HasDerivAt (fun t : ℝ => a + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
    have h2 := hr.smul h1
    simp only [zero_smul, add_zero, ← hh0] at h2
    exact h2

private theorem hasDerivAt_spin {d : ℕ} {T : Amb (d + 1)} {e : Amb d →ₗᵢ[ℝ] Amb (d + 1)}
    {c : ℝ → Amb d} {c' : Amb d} (hc : HasDerivAt c c' 0) (h0 : ‖c 0‖ < 1)
    (ho : inner ℝ (c 0) c' = 0) :
    HasDerivAt (fun t => spinAt T e (c t)) (e c') 0 := by
  have h1 : 1 - ‖c 0‖ ^ 2 ≠ 0 := by
    have : ‖c 0‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (c 0)]
    linarith
  have h2 := ((hc.norm_sq.const_sub 1).sqrt h1).smul_const T
  rw [ho, mul_zero, neg_zero, zero_div, zero_smul] at h2
  have h3 := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have h4 := h2.add h3
  rwa [zero_add] at h4

/-- The normalized difference quotient has opposite one-sided limits. -/
private theorem hat_jump {n : ℕ} {p : ℝ → Amb n} {p' v : Amb n} (hp : HasDerivAt p p' 0)
    (hp' : p' ≠ 0) (hv : ‖v‖ = 1) {F : ℝ → ℝ} (hF : ContinuousAt F 0)
    (hFt : ∀ t ≠ 0, F t = ‖v - hat (p t - p 0)‖ ^ 2 / 2)
    (hF0 : F 0 = ‖v‖ ^ 2 / 2) : False := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hp
  have hn : ‖p'‖ ≠ 0 := norm_ne_zero_iff.mpr hp'
  have hhat : ContinuousAt (fun u : Amb n => hat u) p' := by
    unfold hat
    exact (continuous_norm.continuousAt.inv₀ hn).smul continuousAt_id
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), p t - p 0 ≠ 0 := by
    filter_upwards [hslope.eventually_ne hp'] with t ht h
    apply ht
    rw [slope_def_module, h, smul_zero]
  have hunit : ‖hat p'‖ = 1 := by
    unfold hat
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have side (s : ℝ) (hs : s ^ 2 = 1) (l : Filter ℝ) (hl : l ≤ 𝓝[≠] (0 : ℝ)) [l.NeBot]
      (hsign : ∀ᶠ t in l, 0 < s * t) : F 0 = 1 - s * inner ℝ v (hat p') := by
    have h1 : Tendsto F l (𝓝 (F 0)) :=
      hF.tendsto.mono_left (hl.trans nhdsWithin_le_nhds)
    have h2 : Tendsto (fun t => 1 - s * inner ℝ v (hat (slope p 0 t))) l
        (𝓝 (1 - s * inner ℝ v (hat p'))) := by
      have h3 := (hhat.tendsto.comp (hslope.mono_left hl))
      exact ((tendsto_const_nhds.inner h3).const_mul s).const_sub 1
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hsign, hl hne, hl self_mem_nhdsWithin] with t ht htne ht0
    have ht0' : t ≠ 0 := ht0
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    -- the direction of the increment
    have h4 : hat (p t - p 0) = s • hat (slope p 0 t) := by
      have h5 : p t - p 0 = t • slope p 0 t := by
        rw [slope_def_module, sub_zero, smul_inv_smul₀ ht0']
      have h6 : |t| = s * t := by
        have h7 : |s| = 1 := by
          have := congrArg Real.sqrt hs
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
        rw [← abs_of_pos ht, abs_mul, h7, one_mul]
      unfold hat
      rw [h5, norm_smul, Real.norm_eq_abs, h6, smul_smul, smul_smul]
      congr 1
      have h8 : ‖slope p 0 t‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        intro h
        apply htne
        rw [h5, h, smul_zero]
      field_simp
      linear_combination -hs
    have h9 : ‖hat (p t - p 0)‖ = 1 := by
      unfold hat
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr htne)]
    rw [hFt t ht0', norm_sub_sq_real, hv, h9, h4, inner_smul_right]
    ring
  have h1 := side 1 (by norm_num) (𝓝[>] (0 : ℝ)) (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [one_mul]
      exact ht)
  have h2 := side (-1) (by norm_num) (𝓝[<] (0 : ℝ)) (nhdsWithin_mono _ fun t ht => ne_of_lt ht)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : t < 0 := ht
      linarith)
  rw [hF0, hv] at h1 h2
  linarith

/-- The block means of the fine spins never vanish if the noise energy is continuous. -/
theorem blockMean_ne_zero {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {d : ℕ} (hd : 2 ≤ d) (χ : PassProfile (1/32) (1/16)) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ < 1) (Q : Y → X → ℝ) (hQ0 : ∀ y x, 0 ≤ Q y x)
    (hQd : ∀ y y' x, Q y x ≠ 0 → Q y' x ≠ 0 → y = y')
    (T : X → Amb (d + 1)) (E : Frame d X) (hF : Stiff.IsFrame T E)
    (v : Y → Amb (d + 1)) (hv : ∀ y, ‖v y‖ = 1)
    (hcont : Continuous fun z : X × Fin d → ℝ => ∑ y, ‖v y - hat (∑ x, Q y x •
      spinAt (T x) (E x) (cutCoord χ τ (WithLp.toLp 2 fun a => z (x, a))))‖ ^ 2 / 2)
    (z : X × Fin d → ℝ) (y0 : Y) (x0 : X) (hx0 : Q y0 x0 ≠ 0) :
    ∑ x, Q y0 x • spinAt (T x) (E x)
      (cutCoord χ τ (WithLp.toLp 2 fun a => z (x, a))) ≠ 0 := by
  intro hzero
  classical
  set site : (X × Fin d → ℝ) → X → Amb d := fun z x => WithLp.toLp 2 fun a => z (x, a)
    with hsite
  -- a preimage which is zero where the cut coordinate is zero
  set a : X → Amb d := fun x => if cutCoord χ τ (site z x) = 0 then 0 else site z x with ha
  have hcut (x : X) : cutCoord χ τ (a x) = cutCoord χ τ (site z x) := by
    simp only [ha]
    split_ifs with h
    · rw [h]
      simp [cutCoord]
    · rfl
  have ha0 : a x0 ≠ 0 → cutCoord χ τ (a x0) ≠ 0 := by
    intro h
    rw [hcut]
    intro h'
    exact h (by simp [ha, h'])
  obtain ⟨w, e, he, horth, hder⟩ := exists_direction hd χ τ ha0
  obtain ⟨frame, hframe⟩ := (hF x0).2.1
  set p : ℝ → Amb (d + 1) := fun t => spinAt (T x0) (E x0) (cutCoord χ τ (a x0 + t • w))
    with hp
  have hpder : HasDerivAt p (frame e) 0 := by
    have h1 : ‖cutCoord χ τ (a x0 + (0 : ℝ) • w)‖ < 1 :=
      (norm_cutCoord_le χ hτ _).trans_lt (by linarith)
    have h2 := hasDerivAt_spin (T := T x0) (e := frame) hder h1
      (by simpa using horth)
    rw [hp, hframe]
    exact h2
  -- the line of coordinates
  set line : ℝ → X × Fin d → ℝ := fun t q =>
    if q.1 = x0 then (a x0 + t • w) q.2 else a q.1 q.2 with hline
  have hlinec : Continuous line := by
    refine continuous_pi fun q => ?_
    simp only [hline]
    split_ifs
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fun_prop
    · exact continuous_const
  have hs0 (t : ℝ) : site (line t) x0 = a x0 + t • w := by
    ext i
    simp [hsite, hline]
  have hs1 (t : ℝ) (x : X) (hx : x ≠ x0) : site (line t) x = a x := by
    ext i
    simp [hsite, hline, hx]
  set spins : ℝ → X → Amb (d + 1) := fun t x =>
    spinAt (T x) (E x) (cutCoord χ τ (site (line t) x)) with hspins
  set mean : ℝ → Y → Amb (d + 1) := fun t y => ∑ x, Q y x • spins t x with hmean
  have hsp (t : ℝ) (x : X) (hx : x ≠ x0) :
      spins t x = spinAt (T x) (E x) (cutCoord χ τ (site z x)) := by
    simp only [hspins, hs1 t x hx, hcut]
  have hsp0 (t : ℝ) : spins t x0 = p t := by
    simp only [hspins, hs0, hp]
  have hp0 : p 0 = spinAt (T x0) (E x0) (cutCoord χ τ (site z x0)) := by
    simp only [hp, zero_smul, add_zero, hcut]
  have hdiff (t : ℝ) (y : Y) : mean t y =
      (∑ x, Q y x • spinAt (T x) (E x) (cutCoord χ τ (site z x))) + Q y x0 • (p t - p 0) := by
    have h1 : mean t y - ∑ x, Q y x • spinAt (T x) (E x) (cutCoord χ τ (site z x)) =
        Q y x0 • (p t - p 0) := by
      simp only [hmean, ← Finset.sum_sub_distrib, ← smul_sub]
      rw [Finset.sum_eq_single x0]
      · rw [hsp0, hp0]
      · intro x _ hx
        rw [hsp t x hx, sub_self, smul_zero]
      · exact fun h => absurd (Finset.mem_univ x0) h
    rw [← h1]
    abel
  have hm0 (t : ℝ) : mean t y0 = Q y0 x0 • (p t - p 0) := by
    rw [hdiff, hzero, zero_add]
  have hmo (t : ℝ) (y : Y) (hy : y ≠ y0) :
      mean t y = ∑ x, Q y x • spinAt (T x) (E x) (cutCoord χ τ (site z x)) := by
    have h1 : Q y x0 = 0 := by
      by_contra h
      exact hy (hQd y y0 x0 h hx0)
    rw [hdiff, h1, zero_smul, add_zero]
  set N : ℝ → ℝ := fun t => ∑ y, ‖v y - hat (mean t y)‖ ^ 2 / 2 with hN
  have hNc : Continuous N := hcont.comp hlinec
  set rest : ℝ := ∑ y ∈ Finset.univ.erase y0,
    ‖v y - hat (∑ x, Q y x • spinAt (T x) (E x) (cutCoord χ τ (site z x)))‖ ^ 2 / 2 with hrest
  have hsplit (t : ℝ) : N t - rest = ‖v y0 - hat (mean t y0)‖ ^ 2 / 2 := by
    have h1 : ∑ y ∈ Finset.univ.erase y0, ‖v y - hat (mean t y)‖ ^ 2 / 2 = rest :=
      Finset.sum_congr rfl fun y hy => by rw [hmo t y (Finset.ne_of_mem_erase hy)]
    simp only [hN]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y0), h1]
    ring
  have hQpos : 0 < Q y0 x0 := lt_of_le_of_ne (hQ0 _ _) (Ne.symm hx0)
  refine hat_jump (p := p) (p' := frame e) (v := v y0) hpder ?_ (hv y0)
    (F := fun t => N t - rest) (hNc.continuousAt.sub continuousAt_const) (fun t _ => ?_) ?_
  · intro h
    apply he
    have h1 := frame.norm_map e
    rw [h, norm_zero] at h1
    exact norm_eq_zero.mp h1.symm
  · rw [hsplit, hm0]
    have h1 : hat (Q y0 x0 • (p t - p 0)) = hat (p t - p 0) := by
      unfold hat
      rw [norm_smul, Real.norm_of_nonneg hQpos.le, smul_smul, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ hQpos.ne', mul_one]
    rw [h1]
  · rw [hsplit, hm0, sub_self, smul_zero]
    simp [hat]

end SigmaModel.GradCompactLift
