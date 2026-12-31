module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.Kernel.BridgeGeometry
public import KPZ.Proofs.Sec05.Kernel.CouplingIntegrals
public import KPZ.Proofs.Sec05.Kernel.Moving

/-!
# Time integral for one moving pair

For the initial half of the bridge, the moving-pair estimate applies until the
width reaches the separation. Beyond that time the leading coefficient integrates to
the logarithm of the endpoint factor in Step 3 of the proof of Proposition 5.6.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace KPZ.Kernel

private theorem factor_sqrt_max {η : Mollifier} {d v ρ : ℝ}
    (hd : 0 < d) (hρ : 0 ≤ ρ) :
    gammaFactor η d v (Real.sqrt (max (d ^ 2) (ρ ^ 2))) = gammaFactor η d v ρ := by
  rcases le_total d ρ with h | h
  · rw [max_eq_right (pow_le_pow_left₀ hd.le h 2), Real.sqrt_sq hρ]
  · rw [max_eq_left (pow_le_pow_left₀ hρ h 2), Real.sqrt_sq hd.le, gammaFactor, gammaFactor,
      max_self, max_eq_right h]

private theorem width_bounds_firstHalf {T s : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (hs : 0 < s)
    (hsT : s ≤ T / 2) :
    0 < width T s ∧ width T s ≤ 1 / 2 ∧ width T s ^ 2 ≤ s := by
  have hh : s < T := hsT.trans_lt (by linarith only [hT])
  exact ⟨width_pos hs hh, width_le_half hT hT₁, width_sq_le hT hs.le hh.le⟩

private theorem width_sq_lt {T s : ℝ} (hs : 0 < s) (hT : 0 < T) (hsT : s ≤ T) :
    width T s ^ 2 < s := by
  rw [width_sq hT hs.le hsT]
  apply (div_lt_iff₀ hT).2
  nlinarith only [sq_pos_of_pos hs]

private theorem leading_integrable {u A T : ℝ} (hu : 0 < u) (hA : 0 < A) (hAT : A ≤ T)
    (hT₁ : T ≤ 1) :
    IntegrableOn (fun s => runningCoupling u s / (4 * Real.pi * s)) (Ioc A T) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hAT]
  have hsub : uIcc A T ⊆ Ioc 0 1 := by
    rw [uIcc_of_le hAT]
    exact fun _ h => ⟨hA.trans_le h.1, h.2.trans hT₁⟩
  apply ContinuousOn.intervalIntegrable
  exact ((continuousOn_runningCoupling hu).mono hsub).div
    (continuous_const.mul continuous_id).continuousOn
    (fun s hs => mul_ne_zero (by positivity) (hsub hs).1.ne')

/-- The nonnegative envelope of the leading term for one pair on the initial half. -/
public theorem exists_pair_envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : Mollifier} {u₀ d v T : ℝ} {l : ℝ≥0∞},
      1 ≤ l.toReal → WeakCoupling η u₀ d v → d ^ 2 ≤ T → T ≤ 1 →
      (∀ r ∈ Icc d 1, WeakCoupling η u₀ (d / r) v ∧
        referenceCoupling η (d / r) v * gammaFactor η d v r = referenceCoupling η d v) →
      ∀ z a : Plane, ∃ E : ℝ → ℝ, IntegrableOn E (Ioc 0 (T / 2)) ∧
        (∀ s ∈ Ioc 0 (T / 2), 0 ≤ E s) ∧
        (∀ s ∈ Ioc 0 (T / 2), d ≤ width T s →
          referenceCoupling η (d / width T s) v / (2 * Real.pi) *
            periodicGaussSum l (width T s) (z + s • a) / (2 * width T s ^ 2) ≤ E s) ∧
        (∫ s in Ioc 0 (T / 2), E s) ≤ C * referenceCoupling η d v +
          Real.log (gammaFactor η d v (min (torusNorm l z) (Real.sqrt T)) /
            gammaFactor η d v (Real.sqrt T)) := by
  obtain ⟨C₀, hC₀, hG⟩ := periodicGaussSum_bound
  obtain ⟨C₁, hC₁, hM⟩ := moving_integral_le
  let B := 1 / (2 * Real.pi) + C₀ / (4 * Real.pi)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨C₁ / (2 * Real.pi) + B, by positivity, ?_⟩
  intro η u₀ d v T l hl hw hdT hT₁ hscale z a
  let u := referenceCoupling η d v
  let ρ := min (torusNorm l z) (Real.sqrt T)
  let A := max (d ^ 2) (ρ ^ 2)
  let b := min (T / 2) (ρ ^ 2)
  let M := (Ioc 0 b).indicator (movingWeight l (width T) z a)
  let N := (Ioc A (T / 2)).indicator (fun s => runningCoupling u s / (4 * Real.pi * s))
  let I := Ioc (0 : ℝ) (T / 2)
  have hu : 0 < u := hw.coupling_pos
  have hT : 0 < T := (sq_pos_of_pos hw.d_pos).trans_le hdT
  have hT₂ : T / 2 ≤ T := by linarith only [hT]
  have hb₀ : 0 ≤ b := le_min (by positivity) (sq_nonneg _)
  have hb₁ : b ≤ T / 2 := min_le_left _ _
  have hb₂ : b ≤ ρ ^ 2 := min_le_right _ _
  have hρ₀ : 0 ≤ ρ := le_min Metric.infDist_nonneg (Real.sqrt_nonneg _)
  have hρT : ρ ^ 2 ≤ T :=
    (pow_le_pow_left₀ hρ₀ (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hT.le)
  have hAT : A ≤ T := max_le hdT hρT
  have hA₀ : 0 < A := (sq_pos_of_pos hw.d_pos).trans_le (le_max_left _ _)
  have hm : Measurable (width T) := (continuous_width T).measurable
  obtain ⟨hMi, hMb⟩ := hM hl hm z a hb₀ (hb₁.trans (by linarith only [hT₁])) hb₂ hρ₀
    (min_le_left _ _) (fun s hs => width_bounds_firstHalf hT hT₁ hs.1 (hs.2.trans hb₁))
  have hMii : Integrable M := (integrable_indicator_iff measurableSet_Ioc).2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb₀).1 hMi)
  have hNi := leading_integrable hu hA₀ hAT hT₁
  have hNii : Integrable N := (integrable_indicator_iff measurableSet_Ioc).2 (hNi.mono_set (Ioc_subset_Ioc_right hT₂))
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let E (s : ℝ) := u / (2 * Real.pi) * M s + N s + B * u / T
  have hNn (s : ℝ) : 0 ≤ N s := by
    by_cases h : s ∈ Ioc A (T / 2)
    · dsimp only [N]
      rw [indicator_of_mem h]
      have hs := hA₀.trans h.1
      have hs₁ := h.2.trans (hT₂.trans hT₁)
      exact div_nonneg (runningCoupling_pos hu hs hs₁).le (by positivity)
    · dsimp only [N]
      rw [indicator_of_notMem h]
  have hMn (s : ℝ) : 0 ≤ M s := by
    by_cases h : s ∈ Ioc 0 b
    · dsimp only [M]
      rw [indicator_of_mem h]
      exact div_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) h.1.le
    · dsimp only [M]
      rw [indicator_of_notMem h]
  refine ⟨E, (hMii.integrableOn.const_mul _ |>.add hNii.integrableOn).add (integrable_const _),
    fun s _ => add_nonneg (add_nonneg
      (mul_nonneg (by positivity) (hMn s)) (hNn s)) (by positivity), ?_, ?_⟩
  · intro s hs hds
    let r := width T s
    let ur := referenceCoupling η (d / r) v
    let G := periodicGaussSum l r (z + s • a)
    obtain ⟨hr, hr₁, hr₂⟩ := width_bounds_firstHalf hT hT₁ hs.1 hs.2
    have hsT : s < T := hs.2.trans_lt (by linarith only [hT])
    have hs₁ : s ≤ 1 := hsT.le.trans hT₁
    have hrs : s / 2 ≤ r ^ 2 := half_le_width_sq hT hs.1.le hs.2
    obtain ⟨hwr, hur⟩ := hscale r ⟨hds, hr₁.trans (by norm_num)⟩
    have hurle : ur ≤ u := by
      have hΓ := one_le_gammaFactor hw (hr₁.trans (by norm_num))
      change referenceCoupling η (d / r) v ≤ referenceCoupling η d v
      exact (le_mul_of_one_le_right hwr.coupling_pos.le hΓ).trans_eq hur
    have hg := hG hl hr (hr₁.trans (by norm_num)) (z + s • a)
    have hden : 0 < 2 * r ^ 2 := by positivity
    have hnon : 0 ≤ ur / (2 * Real.pi) := div_nonneg hwr.coupling_pos.le (by positivity)
    have htden : 0 < T - s := sub_pos.mpr hsT
    have hbase : ur / (2 * Real.pi) * G / (2 * r ^ 2) ≤ E s := by
      by_cases hsep : s ≤ ρ ^ 2
      · have hbmem : s ∈ Ioc 0 b := ⟨hs.1, le_min hs.2 hsep⟩
        have hMs : M s = G / s := indicator_of_mem hbmem _
        calc
          _ ≤ ur / (2 * Real.pi) * G / s :=
            div_le_div_of_nonneg_left (mul_nonneg hnon hg.1) hs.1 (by linarith only [hrs])
          _ ≤ u / (2 * Real.pi) * M s := by
            rw [hMs, mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hurle (by positivity))
              (div_nonneg hg.1 hs.1.le)
          _ ≤ E s := by dsimp only [E]; linarith only [hNn s, div_nonneg (mul_nonneg hB hu.le) hT.le]
      · have hds' : d ^ 2 < s :=
          (pow_le_pow_left₀ hw.d_pos.le hds 2).trans_lt (width_sq_lt hs.1 hT hsT.le)
        have hAs : A < s := max_lt hds' (lt_of_not_ge hsep)
        have hNs : N s = runningCoupling u s / (4 * Real.pi * s) :=
          indicator_of_mem (show s ∈ Ioc A (T / 2) from ⟨hAs, hs.2⟩) _
        have hrS : r ≤ Real.sqrt s := Real.le_sqrt_of_sq_le hr₂
        have hur' := coupling_width_le hw hds hrS hs₁ hur
        have hC : ur / (2 * Real.pi) * (1 + C₀ * r ^ 2) / (2 * r ^ 2) =
            ur / (4 * Real.pi * s) + ur / (4 * Real.pi * (T - s)) + C₀ * ur / (4 * Real.pi) := by
          have hd := inv_two_width_sq hs.1 hsT
          change 1 / (2 * r ^ 2) = _ at hd
          calc
            _ = ur / (2 * Real.pi) * (1 / (2 * r ^ 2)) + C₀ * ur / (4 * Real.pi) := by
              have hr' : r ≠ 0 := hr.ne'
              field_simp [Real.pi_ne_zero, hr']
              ring
            _ = _ := by
              rw [hd]
              field_simp [Real.pi_ne_zero, hs.1.ne', htden.ne']
              ring
        have hrest₁ : ur / (4 * Real.pi * (T - s)) ≤ (1 / (2 * Real.pi)) * u / T := by
          have he : T / 2 ≤ T - s := by linarith only [hs.2]
          calc
            _ ≤ u / (4 * Real.pi * (T / 2)) := by
              exact div_le_div₀ hu.le hurle (by positivity)
                (mul_le_mul_of_nonneg_left he (by positivity))
            _ = _ := by ring
        have hrest₂ : C₀ * ur / (4 * Real.pi) ≤ (C₀ / (4 * Real.pi)) * u / T := by
          calc
            _ ≤ C₀ * u / (4 * Real.pi) := by gcongr
            _ ≤ _ := by
              rw [div_mul_eq_mul_div]
              exact le_div_self (by positivity) hT hT₁
        calc
          _ ≤ ur / (2 * Real.pi) * (1 + C₀ * r ^ 2) / (2 * r ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg.2 hnon) hden.le
          _ = _ := hC
          _ ≤ N s + B * u / T := by
            rw [hNs]
            have hlead : ur / (4 * Real.pi * s) ≤ runningCoupling u s / (4 * Real.pi * s) :=
              div_le_div_of_nonneg_right hur' (mul_nonneg (by positivity) hs.1.le)
            dsimp only [B]
            rw [add_mul, add_div, ← add_assoc]
            exact add_le_add (add_le_add hlead hrest₁) hrest₂
          _ ≤ E s := by
            have hh := mul_nonneg (div_nonneg hu.le (by positivity : 0 ≤ 2 * Real.pi)) (hMn s)
            dsimp only [E]
            linarith only [hh]
    exact hbase
  · have hmI : I ∩ Ioc 0 b = Ioc 0 b := inter_eq_right.mpr (Ioc_subset_Ioc_right hb₁)
    have hnI : I ∩ Ioc A (T / 2) = Ioc A (T / 2) :=
      inter_eq_right.mpr (Ioc_subset_Ioc_left hA₀.le)
    have hMval : (∫ s in I, M s) ≤ C₁ := by
      dsimp only [M]
      rw [setIntegral_indicator measurableSet_Ioc, hmI,
        ← intervalIntegral.integral_of_le hb₀]
      exact hMb
    have hNval : (∫ s in I, N s) ≤
        Real.log (gammaFactor η d v ρ / gammaFactor η d v (Real.sqrt T)) := by
      dsimp only [N]
      rw [setIntegral_indicator measurableSet_Ioc, hnI]
      have hnon : 0 ≤ᵐ[volume.restrict (Ioc A T)] (fun s => runningCoupling u s / (4 * Real.pi * s)) :=
        (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
          div_nonneg (runningCoupling_pos hu (hA₀.trans hs.1) (hs.2.trans hT₁)).le
            (mul_nonneg (by positivity) (hA₀.trans hs.1).le)
      apply (setIntegral_mono_set hNi hnon (Ioc_subset_Ioc_right hT₂).eventuallySubset).trans_eq
      rw [← intervalIntegral.integral_of_le hAT, runningCoupling_factor_integral hw (le_max_left _ _)
        hAT hT₁, factor_sqrt_max hw.d_pos hρ₀]
    have hconst : (∫ _s in I, B * u / T) = B * u / 2 := by
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, show volume I =
        ENNReal.ofReal (T / 2) by dsimp only [I]; rw [Real.volume_Ioc, sub_zero], ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul]
      field_simp [hT.ne']
    have hform : E =
        (fun s : ℝ => u / (2 * Real.pi) * M s) + N + (fun _ : ℝ => B * u / T) := rfl
    change (∫ s in I, E s) ≤ (C₁ / (2 * Real.pi) + B) * u + _
    have hm' : IntegrableOn (fun s => u / (2 * Real.pi) * M s) I :=
      hMii.integrableOn.const_mul _
    have hn' : IntegrableOn N I := hNii.integrableOn
    have hc' : IntegrableOn (fun _ : ℝ => B * u / T) I := integrable_const _
    simp only [hform, Pi.add_apply]
    have he₁ := integral_add (hm'.add hn') hc'
    have he₂ := integral_add hm' hn'
    simp only [Pi.add_apply] at he₁
    rw [he₁, he₂, integral_const_mul, hconst]
    have hh := mul_le_mul_of_nonneg_left hMval (show 0 ≤ u / (2 * Real.pi) by positivity)
    change _ ≤ (C₁ / (2 * Real.pi) + B) * u +
      Real.log (gammaFactor η d v ρ / gammaFactor η d v (Real.sqrt T))
    calc
      _ ≤ u / (2 * Real.pi) * C₁ +
          Real.log (gammaFactor η d v ρ / gammaFactor η d v (Real.sqrt T)) + B * u / 2 :=
        add_le_add_left (add_le_add hh hNval) _
      _ ≤ _ := by
        have hn := mul_nonneg hB hu.le
        rw [show (C₁ / (2 * Real.pi) + B) * u =
          u / (2 * Real.pi) * C₁ + B * u by ring]
        linarith only [hn]

end KPZ.Kernel
