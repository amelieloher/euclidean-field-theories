module

public import Phi44.Proofs.S7b.Calc.Parameter
import Phi44.Proofs.Foundations.Fnd.Cumul.Family
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Differentiation and Taylor expansion along the closed interpolation interval

At paper lines 1888–1892, the unnormalised integrands can be dominated by a sum
of endpoint densities times a fixed function of exponential growth.
-/

open Filter MeasureTheory Set Topology Finset

namespace Phi44.Proofs

variable {X : Type} [Fintype X]

private abbrev unitInterval : Set ℝ := Icc 0 1

private noncomputable abbrev affinePotential (W V : (X → ℝ) → ℝ) (s : ℝ) (x : X → ℝ) :=
  W x + s * V x

omit [Fintype X] in
private theorem endpoint_dominates (W V : (X → ℝ) → ℝ) {s : ℝ}
    (hs : s ∈ unitInterval) (x : X → ℝ) :
    Real.exp (-affinePotential W V s x) ≤
      Real.exp (-affinePotential W V 0 x) + Real.exp (-affinePotential W V 1 x) := by
  rcases le_total 0 (V x) with hx | hx
  · apply le_trans (Real.exp_le_exp.mpr _) (le_add_of_nonneg_right (Real.exp_nonneg _))
    simpa only [affinePotential, zero_mul, add_zero, neg_le_neg_iff, le_add_iff_nonneg_right] using
      mul_nonneg hs.1 hx
  · apply le_trans (Real.exp_le_exp.mpr _) (le_add_of_nonneg_left (Real.exp_nonneg _))
    simpa only [affinePotential, one_mul, neg_le_neg_iff, add_le_add_iff_left] using
      mul_le_mul_of_nonpos_right hs.2 hx

private theorem weighted_integrable {W : (X → ℝ) → ℝ} (hd : HasGibbsDensity W)
    (hm : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) (gibbsLaw W))
    {F : (X → ℝ) → ℝ} (hF : HasExpGrowth F) :
    Integrable (fun x => Real.exp (-W x) * F x) := by
  simpa only [gibbsLaw, smul_eq_mul] using
    (integrable_tilted_iff hd.1 F).mp (calcExpGrowth_integrable hm hF)

private theorem abs_growth {V : (X → ℝ) → ℝ} (hV : HasExpGrowth V) :
    HasExpGrowth (fun x => |V x|) := by
  obtain ⟨hc, C, a, h⟩ := hV
  exact ⟨hc.abs, C, a, fun x => by simpa only [abs_abs] using h x⟩

private theorem one_add_abs_growth {V : (X → ℝ) → ℝ} (hV : HasExpGrowth V) :
    HasExpGrowth (fun x => 1 + |V x|) := by
  obtain ⟨hc, C, a, h⟩ := hV
  have hC : 0 ≤ C := by simpa only [norm_zero, mul_zero, Real.exp_zero, mul_one] using
    (abs_nonneg (V 0)).trans (h 0)
  refine ⟨continuous_const.add hc.abs, 1 + C, max a 0, fun x => ?_⟩
  rw [abs_of_nonneg (by positivity), add_mul, one_mul]
  exact add_le_add (Real.one_le_exp (mul_nonneg (le_max_right ..) (norm_nonneg _)))
    ((h x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))) hC))

private theorem affine_cumulant_deriv {W V : (X → ℝ) → ℝ} (hW : Continuous W)
    (hV : HasExpGrowth V)
    (hd : ∀ s ∈ unitInterval, HasGibbsDensity (affinePotential W V s))
    (hm : ∀ s ∈ unitInterval, ∀ a : ℝ,
      Integrable (fun x => Real.exp (a * ‖x‖)) (gibbsLaw (affinePotential W V s)))
    {l : ℕ} (hl : 1 ≤ l) (F : Fin l → (X → ℝ) → ℝ) (hF : ∀ i, HasExpGrowth (F i))
    {t : ℝ} (ht : t ∈ unitInterval) :
    HasDerivWithinAt (fun s => jointCumulant (gibbsLaw (affinePotential W V s)) F)
      (-jointCumulant (gibbsLaw (affinePotential W V t)) (Fin.cons V F : Fin (l + 1) → _))
      unitInterval t := by
  let Φ := affinePotential W V
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hM : ∃ ε > (0 : ℝ), ∀ Q : Finset (Fin l), ∃ G : (X → ℝ) → ℝ, Integrable G ∧
      ∀ s ∈ unitInterval, |s - t| < ε → ∀ x,
        Real.exp (-Φ s x) * (1 + |V x|) * ∏ i ∈ Q, |F i x| ≤ G x := by
    refine ⟨1, zero_lt_one, fun Q => ?_⟩
    let P (x : X → ℝ) := (1 + |V x|) * ∏ i ∈ Q, |F i x|
    have hp : HasExpGrowth P := calcExpGrowth_mul (one_add_abs_growth hV)
      (calcExpGrowth_prod _ (fun i => abs_growth (hF i)) Q)
    refine ⟨fun x => Real.exp (-Φ 0 x) * P x + Real.exp (-Φ 1 x) * P x,
      (weighted_integrable (hd 0 h0) (hm 0 h0) hp).add
        (weighted_integrable (hd 1 h1) (hm 1 h1) hp), ?_⟩
    intro s hs _ x
    change Real.exp (-Φ s x) * (1 + |V x|) * (∏ i ∈ Q, |F i x|) ≤
      Real.exp (-Φ 0 x) * P x + Real.exp (-Φ 1 x) * P x
    rw [mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (endpoint_dominates W V hs x)
      (mul_nonneg (by positivity) (prod_nonneg fun _ _ => abs_nonneg _))
  exact (jointCumulantHasDerivWithinAtFamily (X → ℝ) volume l Φ (fun _ => V) F
    unitInterval t hl (NeZero.ne _) (convex_Icc 0 1) ht
    (fun s => (hW.add (continuous_const.mul hV.1)).measurable)
    (fun _ => hV.1.measurable) (fun i => (hF i).1.measurable)
    (fun x s _ => ((hasDerivAt_id s).mul_const (V x) |>.const_add (W x) |>.congr_deriv
      (one_mul _)).hasDerivWithinAt) hM).2.2.2

private theorem affine_log_deriv {W V : (X → ℝ) → ℝ} (hV : HasExpGrowth V)
    (hd : ∀ s ∈ unitInterval, HasGibbsDensity (affinePotential W V s))
    (hm : ∀ s ∈ unitInterval, ∀ a : ℝ,
      Integrable (fun x => Real.exp (a * ‖x‖)) (gibbsLaw (affinePotential W V s)))
    {t : ℝ} (ht : t ∈ unitInterval) :
    HasDerivWithinAt (fun s => -Real.log (∫ x, Real.exp (-affinePotential W V s x)))
      (∫ x, V x ∂gibbsLaw (affinePotential W V t)) unitInterval t := by
  let Φ := affinePotential W V
  let f (s : ℝ) (x : X → ℝ) := Real.exp (-Φ s x)
  let f' (s : ℝ) (x : X → ℝ) := f s x * (-V x)
  let Z (s : ℝ) := ∫ x, f s x
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  let M (x : X → ℝ) := f 0 x * |V x| + f 1 x * |V x|
  have hM : Integrable M := (weighted_integrable (hd 0 h0) (hm 0 h0) (abs_growth hV)).add
    (weighted_integrable (hd 1 h1) (hm 1 h1) (abs_growth hV))
  have hf (s : ℝ) (x : X → ℝ) : HasDerivAt (fun u => f u x) (f' s x) s := by
    have h := (hasDerivAt_id s).mul_const (V x) |>.const_add (W x) |>.congr_deriv (one_mul _)
    simpa only [f', f, Φ, affinePotential, id_eq, Pi.neg_apply, mul_comm] using h.neg.exp
  have hb (s : ℝ) (hs : s ∈ unitInterval) (x : X → ℝ) : ‖f' s x‖ ≤ M x := by
    simp only [f', norm_mul, norm_neg, Real.norm_eq_abs, f, abs_of_nonneg (Real.exp_nonneg _), M, ← add_mul]
    exact mul_le_mul_of_nonneg_right (endpoint_dominates W V hs x) (abs_nonneg _)
  have hZ : HasDerivWithinAt Z (∫ x, f' t x) unitInterval t := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hnear : ∀ᶠ s in 𝓝[unitInterval \ {t}] t, s ∈ unitInterval \ {t} := self_mem_nhdsWithin
    have hq := tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (F := fun s x => slope (fun r => f r x) t s) (f := f' t) M
      (l := 𝓝[unitInterval \ {t}] t) ?_ ?_ hM ?_
    · apply hq.congr'
      filter_upwards [hnear] with s hs
      have hsi : Integrable (f s) := (hd s hs.1).1
      have hti : Integrable (f t) := (hd t ht).1
      simp only [Z, slope_def_field, integral_div, integral_sub hsi hti]
    · filter_upwards [hnear] with s hs
      simp only [slope_def_field, div_eq_inv_mul]
      exact (((hd s hs.1).1.sub (hd t ht).1).const_mul (s - t)⁻¹).aestronglyMeasurable
    · filter_upwards [hnear] with s hs
      refine Eventually.of_forall fun x => ?_
      have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ => (hf r x).hasDerivWithinAt) (fun r hr => hb r hr x) (convex_Icc 0 1) ht hs.1
      rw [slope_def_field, norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs.2))).2 hl
    · exact Eventually.of_forall fun x => hasDerivWithinAt_iff_tendsto_slope.mp (hf t x).hasDerivWithinAt
  have hlog := (hZ.log (hd t ht).2.ne').neg
  convert hlog using 1
  rw [gibbsLaw, integral_tilted]
  simp only [f', f, Φ, Z, mul_neg, integral_neg, smul_eq_mul, div_eq_mul_inv, neg_mul, neg_neg]
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

private theorem interval_deriv_integral {f f' : ℝ → ℝ}
    (h : ∀ s ∈ unitInterval, HasDerivWithinAt f (f' s) unitInterval s)
    (hi : IntervalIntegrable f' volume 0 1) :
    ∫ s in (0 : ℝ)..1, f' s = f 1 - f 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
  · exact fun s hs => (h s hs).continuousWithinAt
  · intro s hs
    exact ((h s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  · exact hi

private theorem interval_deriv_ibp {p p' f f' : ℝ → ℝ}
    (hp : ∀ s : ℝ, HasDerivAt p (p' s) s)
    (hf : ∀ s ∈ unitInterval, HasDerivWithinAt f (f' s) unitInterval s)
    (hip : IntervalIntegrable p' volume 0 1) (hif : IntervalIntegrable f' volume 0 1) :
    ∫ s in (0 : ℝ)..1, p s * f' s = p 1 * f 1 - p 0 * f 0 - ∫ s in (0 : ℝ)..1, p' s * f s := by
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
  · exact fun s _ => (hp s).hasDerivWithinAt
  · simpa only [uIcc_of_le (zero_le_one' ℝ)] using hf
  · exact hip
  · exact hif

private theorem weight_one (s : ℝ) : HasDerivAt (fun x : ℝ => 1 - x) (-1) s :=
  (hasDerivAt_id s).const_sub 1

private theorem weight_two (s : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x)^2 / 2) (-(1 - s)) s := by
  convert ((weight_one s).pow 2).div_const 2 using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private theorem interval_second {f a b : ℝ → ℝ}
    (ha : ∀ s ∈ unitInterval, HasDerivWithinAt f (a s) unitInterval s)
    (hb : ∀ s ∈ unitInterval, HasDerivWithinAt a (b s) unitInterval s)
    (haI : IntervalIntegrable a volume 0 1) (hbI : IntervalIntegrable b volume 0 1) :
    f 1 = f 0 + a 0 + ∫ s in (0 : ℝ)..1, (1 - s) * b s := by
  have h := interval_deriv_ibp weight_one hb
    (intervalIntegrable_const (c := (-1 : ℝ))) hbI
  simp only [sub_self, zero_mul, sub_zero, one_mul, zero_sub, neg_one_mul, intervalIntegral.integral_neg] at h
  linarith only [h, interval_deriv_integral ha haI]

private theorem interval_third {f a b c : ℝ → ℝ}
    (ha : ∀ s ∈ unitInterval, HasDerivWithinAt f (a s) unitInterval s)
    (hb : ∀ s ∈ unitInterval, HasDerivWithinAt a (b s) unitInterval s)
    (hc : ∀ s ∈ unitInterval, HasDerivWithinAt b (c s) unitInterval s)
    (haI : IntervalIntegrable a volume 0 1) (hbI : IntervalIntegrable b volume 0 1)
    (hcI : IntervalIntegrable c volume 0 1) :
    f 1 = f 0 + a 0 + b 0 / 2 + ∫ s in (0 : ℝ)..1, (1 - s)^2 / 2 * c s := by
  have hp : IntervalIntegrable (fun s : ℝ => -(1 - s)) volume 0 1 :=
    (continuous_const.sub continuous_id).neg.intervalIntegrable _ _
  have h := interval_deriv_ibp weight_two hc hp hcI
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_mul, sub_zero, one_pow,
    zero_sub, neg_mul, intervalIntegral.integral_neg] at h
  linarith only [h, interval_second ha hb haI hbI]

private theorem moments_of_growth {μ : Measure (X → ℝ)} (hm : ∀ a : ℝ,
    Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    {l : ℕ} (F : Fin l → (X → ℝ) → ℝ) (hF : ∀ i, HasExpGrowth (F i)) :
    HasJointMoments μ F :=
  fun Q => calcExpGrowth_integrable hm (calcExpGrowth_prod F hF Q)

private theorem pair_growth {F V : (X → ℝ) → ℝ} (hF : HasExpGrowth F)
    (hV : HasExpGrowth V) (i : Fin 2) : HasExpGrowth (![F, V] i) := by
  fin_cases i
  · exact hF
  · exact hV

private theorem triple_growth {F V : (X → ℝ) → ℝ} (hF : HasExpGrowth F)
    (hV : HasExpGrowth V) (i : Fin 3) : HasExpGrowth (![F, V, V] i) := by
  fin_cases i
  · exact hF
  · exact hV
  · exact hV

omit [Fintype X] in
private theorem swap_pair {μ : Measure (X → ℝ)}
    {F V : (X → ℝ) → ℝ} :
    jointCumulant μ (Fin.cons V (fun _ : Fin 1 => F) : Fin 2 → (X → ℝ) → ℝ) = jointCumulant μ ![F, V] := by
  have he : (Fin.cons V (fun _ : Fin 1 => F) : Fin 2 → (X → ℝ) → ℝ) = ![V, F] := by
    funext i
    fin_cases i <;> rfl
  rw [he, jointCumulant_fin_two μ ![V, F], jointCumulant_fin_two μ ![F, V]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_comm]

omit [Fintype X] in
private theorem swap_triple {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ]
    {F V : (X → ℝ) → ℝ} (h : HasJointMoments μ ![F, V, V]) :
    jointCumulant μ (Fin.cons V ![F, V]) = jointCumulant μ ![F, V, V] := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  let G : Fin 3 → (X → ℝ) → ℝ := Fin.cons V ![F, V]
  have he : (fun i => (![F, V, V] : Fin 3 → _) (e i)) = G := by
    funext i
    fin_cases i
    · simp [e, G]
    · simp [e, G]
    · have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      change (![F, V, V] : Fin 3 → _) (e 2) = G 2
      rw [show e 2 = 2 from Equiv.swap_apply_of_ne_of_ne h20 h21]
      rfl
  change jointCumulant μ G = _
  rw [← he]
  exact jointCumulantReindex _ _ _ μ ![F, V, V] e inferInstance h

/-- The weighted Taylor formula and the cumulant identities for an affine family on `[0,1]`. -/
public theorem interp_parameter {W V : (X → ℝ) → ℝ} (hW : Continuous W) (hV : HasExpGrowth V)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasGibbsDensity (fun x => W x + s * V x))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a : ℝ,
      Integrable (fun x => Real.exp (a * ‖x‖)) (gibbsLaw fun x => W x + s * V x)) :
    let μ := fun s : ℝ => gibbsLaw fun x => W x + s * V x
    let L := fun s : ℝ => -Real.log (∫ x, Real.exp (-(W x + s * V x)))
    (∀ s ∈ Icc (0 : ℝ) 1, HasJointMoments (μ s) ![V, V, V]) ∧
    IntervalIntegrable (fun s => jointCumulant (μ s) ![V, V, V]) volume 0 1 ∧
    L 1 = L 0 + (∫ x, V x ∂μ 0) - 1 / 2 * jointCumulant (μ 0) ![V, V] +
      (∫ s in (0 : ℝ)..1, (1 - s)^2 / 2 * jointCumulant (μ s) ![V, V, V]) ∧
    ∀ F : (X → ℝ) → ℝ, HasExpGrowth F →
      (∀ s ∈ Icc (0 : ℝ) 1, HasJointMoments (μ s) ![F, V, V] ∧
        HasDerivWithinAt (fun t => ∫ x, F x ∂μ t) (-jointCumulant (μ s) ![F, V]) (Icc 0 1) s ∧
        HasDerivWithinAt (fun t => jointCumulant (μ t) ![F, V]) (-jointCumulant (μ s) ![F, V, V]) (Icc 0 1) s) ∧
      IntervalIntegrable (fun s => jointCumulant (μ s) ![F, V]) volume 0 1 ∧
      (∫ x, F x ∂μ 1) = (∫ x, F x ∂μ 0) - ∫ s in (0 : ℝ)..1, jointCumulant (μ s) ![F, V] ∧
      IntervalIntegrable (fun s => jointCumulant (μ s) ![F, V, V]) volume 0 1 ∧
      (∫ x, F x ∂μ 1) = (∫ x, F x ∂μ 0) - jointCumulant (μ 0) ![F, V] +
        ∫ s in (0 : ℝ)..1, (1 - s) * jointCumulant (μ s) ![F, V, V] := by
  dsimp only
  let μ (s : ℝ) := gibbsLaw fun x => W x + s * V x
  let L (s : ℝ) := -Real.log (∫ x, Real.exp (-affinePotential W V s x))
  have hmain (F : (X → ℝ) → ℝ) (hF : HasExpGrowth F) :
      let a := fun s => ∫ x, F x ∂μ s
      let b := fun s => jointCumulant (μ s) ![F, V]
      let c := fun s => jointCumulant (μ s) ![F, V, V]
      (∀ s ∈ unitInterval, HasJointMoments (μ s) ![F, V, V] ∧
        HasDerivWithinAt a (-b s) unitInterval s ∧ HasDerivWithinAt b (-c s) unitInterval s) ∧
      IntervalIntegrable a volume 0 1 ∧ IntervalIntegrable b volume 0 1 ∧
      IntervalIntegrable c volume 0 1 := by
    dsimp only
    have hjet (s : ℝ) (hs : s ∈ unitInterval) :
        HasJointMoments (μ s) ![F, V, V] ∧
        HasDerivWithinAt (fun t => ∫ x, F x ∂μ t) (-jointCumulant (μ s) ![F, V]) unitInterval s ∧
        HasDerivWithinAt (fun t => jointCumulant (μ t) ![F, V]) (-jointCumulant (μ s) ![F, V, V]) unitInterval s := by
      have : IsProbabilityMeasure (μ s) := (hd s hs).isProbabilityMeasure
      have hM := moments_of_growth (hm s hs) (![F, V, V] : Fin 3 → _) (triple_growth hF hV)
      refine ⟨hM, ?_, ?_⟩
      · have h := affine_cumulant_deriv hW hV hd hm le_rfl (fun _ : Fin 1 => F) (fun _ => hF) hs
        simpa only [μ, swap_pair, jointCumulant_fin_one] using h
      · have h := affine_cumulant_deriv hW hV hd hm (by decide : 1 ≤ 2) ![F, V] (pair_growth hF hV) hs
        change HasDerivWithinAt (fun t => jointCumulant (μ t) ![F, V])
          (-jointCumulant (μ s) (Fin.cons V ![F, V] : Fin 3 → (X → ℝ) → ℝ)) unitInterval s at h
        rwa [swap_triple hM] at h
    refine ⟨hjet, ?_, ?_, ?_⟩
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (zero_le_one' ℝ)]
      exact fun s hs => (hjet s hs).2.1.continuousWithinAt
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (zero_le_one' ℝ)]
      exact fun s hs => (hjet s hs).2.2.continuousWithinAt
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (zero_le_one' ℝ)]
      intro s hs
      exact (affine_cumulant_deriv hW hV hd hm (by decide : 1 ≤ 3) ![F, V, V]
        (triple_growth hF hV) hs).continuousWithinAt
  obtain ⟨hVjet, hVa, hVb, hVc⟩ := hmain V hV
  refine ⟨fun s hs => (hVjet s hs).1, hVc, ?_, ?_⟩
  · have h := interval_third (f := L) (fun _ hs => affine_log_deriv hV hd hm hs)
      (fun s hs => (hVjet s hs).2.1) (fun s hs => (hVjet s hs).2.2.neg.congr_deriv (neg_neg _))
      hVa hVb.neg hVc
    change L 1 = L 0 + (∫ x, V x ∂μ 0) - 1 / 2 * jointCumulant (μ 0) ![V, V] +
      (∫ s in (0 : ℝ)..1, (1 - s)^2 / 2 * jointCumulant (μ s) ![V, V, V])
    linarith only [h]
  · intro F hF
    obtain ⟨hjet, _, hb, hc⟩ := hmain F hF
    refine ⟨hjet, hb, ?_, hc, ?_⟩
    · have h := interval_deriv_integral (fun s hs => (hjet s hs).2.1) hb.neg
      rw [intervalIntegral.integral_neg] at h
      change (∫ x, F x ∂μ 1) = (∫ x, F x ∂μ 0) - ∫ s in (0 : ℝ)..1, jointCumulant (μ s) ![F, V]
      linarith only [h]
    · have h := interval_second (fun s hs => (hjet s hs).2.1)
        (fun s hs => (hjet s hs).2.2.neg.congr_deriv (neg_neg _)) hb.neg hc
      simpa only [sub_eq_add_neg, μ] using h

end Phi44.Proofs
