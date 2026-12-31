module

public import Phi44Eps.Statements.Foundations.P1b.Dynamics
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Kernels.Subordination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The class of Theorem F at one site and at every site

The target is `interactionClassAtOrigin` (`paper/phi44eps.tex`, lines 364, 5664–5671), for every `0 ≤ ε < 1`. It needs `|A(x,y)| ≤ C |A(0,y)|` for all `y`, with a constant that may depend
on `x` and `ε`. The bounds (e.ferro.kernels) are proved for `ε ≤ 1/5` only, so this is a direct comparison of the time integrals of the heat kernel in (e.subordination). For `z ≠ 0` and
`z' = z + w` the semigroup gives `p_t(z) ≤ C p_{t+1}(z')` for `t ≥ 1`. For `t ≤ 1` the heat equation gives `p_t(z) ≤ t ∑ p_s(z ± e_k)` with some `s ≤ t`, and `p_s(z ± e_k) ≤ C p_2(z')`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs

namespace DynWeight

open Kernels

/-! ### Comparison of the heat kernel at two sites -/

private theorem heat_mul_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z w : Site) : heatKernel s z * heatKernel t w ≤ heatKernel (s + t) (z + w) := by
  have h := le_hasSum (hasSum_heatKernel_mul (s := s) ht (z + w)) z fun y _ => mul_nonneg (heatKernel_nonneg hs y) (heatKernel_nonneg ht _)
  rwa [add_sub_cancel_left] at h

/-- `p_s(z) ≤ K p_T(z+w)` for `0 ≤ s ≤ T - 1`, uniformly in `z`. -/
private theorem exists_heat_le_shift (w : Site) (T : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 ≤ s → s + 1 ≤ T → ∀ z : Site,
    heatKernel s z ≤ K * heatKernel T (z + w) := by
  rcases lt_or_ge T 1 with hT | hT
  · exact ⟨0, le_rfl, fun s hs hsT => absurd hsT (by linarith)⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) (continuous_heatKernel w).continuousOn
  have hm : 0 < heatKernel a w := heatKernel_pos (by linarith [ha.1]) w
  refine ⟨(heatKernel a w)⁻¹, by positivity, fun s hs hsT z => ?_⟩
  have h1 : heatKernel a w ≤ heatKernel (T - s) w := hmin ⟨by linarith, by linarith⟩
  have h2 := heat_mul_le hs (show 0 ≤ T - s by linarith) z w
  rw [add_sub_cancel] at h2
  rw [← div_eq_inv_mul, le_div_iff₀ hm]
  exact (mul_le_mul_of_nonneg_left h1 (heatKernel_nonneg hs z)).trans h2

/-- The times before one: `p_t(z) ≤ K t p_2(z+w)` for `z ≠ 0`. -/
private theorem exists_heat_head_le (w : Site) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : Site, z ≠ 0 →
    heatKernel t z ≤ K * heatKernel 2 (z + w) * t := by
  choose K hK0 hK using fun e : Site => exists_heat_le_shift (w - e) 2
  refine ⟨∑ k : Fin 3, (K (Pi.single k 1) + K (-Pi.single k 1)), Finset.sum_nonneg fun k _ => add_nonneg (hK0 _) (hK0 _), fun t ht ht1 z hz => ?_⟩
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun r => heatKernel r z) _ ht (continuous_heatKernel z).continuousOn fun r _ => hasDerivAt_heatKernel r z
  rw [heatKernel_zero, ite_eq_right hz, sub_zero, sub_zero, eq_div_iff ht.ne'] at he
  rw [← he]
  refine mul_le_mul_of_nonneg_right ?_ ht.le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := hK (Pi.single k 1) s hs.1.le (by linarith [hs.2]) (z + Pi.single k 1)
  have h2 := hK (-Pi.single k 1) s hs.1.le (by linarith [hs.2]) (z - Pi.single k 1)
  rw [show z + Pi.single k 1 + (w - Pi.single k 1) = z + w by abel] at h1
  rw [show z - Pi.single k 1 + (w - -Pi.single k 1) = z + w by abel] at h2
  linarith [heatKernel_nonneg hs.1.le z]

/-! ### Comparison of the time integrals -/

private theorem subordConst_pos {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) : 0 < subordConst ε :=
  div_pos (by rw [alphaExp]; linarith) (Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith))

private noncomputable def timeIntegral (β : ℝ) (z : Site) : ℝ := ∫ t in Ioi (0 : ℝ), heatKernel t z * t ^ (-1 - β)

private theorem timeIntegral_spec {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {z : Site} (hz : z ≠ 0) :
    IntegrableOn (fun t => heatKernel t z * t ^ (-1 - alphaExp ε / 2)) (Ioi 0) ∧
      -kineticKernel ε z = subordConst ε * timeIntegral (alphaExp ε / 2) z := by
  obtain ⟨hi, he⟩ := kineticSubordination ε hε hε1 z
  simp only [hz, ite_false, zero_sub, neg_mul] at hi he
  refine ⟨by simpa only [Pi.neg_def, neg_neg] using hi.neg, ?_⟩
  rw [he, integral_neg, mul_neg, neg_neg, timeIntegral]

private theorem integrand_nonneg {β t : ℝ} (ht : 0 < t) (z : Site) : 0 ≤ heatKernel t z * t ^ (-1 - β) :=
  mul_nonneg (heatKernel_nonneg ht.le z) (Real.rpow_nonneg ht.le _)

private theorem timeIntegral_pos {β : ℝ} {z : Site} (hi : IntegrableOn (fun t => heatKernel t z * t ^ (-1 - β)) (Ioi 0)) : 0 < timeIntegral β z := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => integrand_nonneg ht z)) hi).2 ?_
  have h : Ioi (0 : ℝ) ⊆ Function.support (fun t => heatKernel t z * t ^ (-1 - β)) ∩ Ioi 0 := fun t (ht : 0 < t) =>
    ⟨(mul_pos (heatKernel_pos ht z) (Real.rpow_pos_of_pos ht _)).ne', ht⟩
  refine lt_of_lt_of_le ?_ (measure_mono h)
  simp

/-- `p_2(z')` is at most a multiple of the time integral at `z'`. -/
private theorem exists_heat_two_le {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Site,
    IntegrableOn (fun t => heatKernel t z * t ^ (-1 - β)) (Ioi 0) → heatKernel 2 z ≤ K * timeIntegral β z := by
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) (continuous_heatKernel 0).continuousOn
  have hm : 0 < heatKernel a 0 := by
    rcases ha.1.eq_or_lt with h | h
    · rw [← h, heatKernel_zero]; simp
    · exact heatKernel_pos h 0
  refine ⟨9 * (heatKernel a 0)⁻¹, by positivity, fun z hi => ?_⟩
  have hsub : Ioc (2 : ℝ) 3 ⊆ Ioi 0 := fun t ht => two_pos.trans ht.1
  have h1 : ∫ t in Ioc (2 : ℝ) 3, heatKernel t z * t ^ (-1 - β) ≤ timeIntegral β z :=
    setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => integrand_nonneg ht z)) hsub.eventuallyLE
  have h2 : ∫ _ in Ioc (2 : ℝ) 3, heatKernel 2 z * heatKernel a 0 * (1 / 9) ≤ ∫ t in Ioc (2 : ℝ) 3, heatKernel t z * t ^ (-1 - β) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub) measurableSet_Ioc fun t ht => ?_
    have h3 : heatKernel a 0 ≤ heatKernel (t - 2) 0 := hmin ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h4 := heat_mul_le zero_le_two (show 0 ≤ t - 2 by linarith [ht.1]) z 0
    rw [add_sub_cancel, add_zero] at h4
    have h5 : (1 / 9 : ℝ) ≤ t ^ (-1 - β) := by
      have h6 : (3 : ℝ) ^ (-2 : ℝ) ≤ 3 ^ (-1 - β) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h7 : (3 : ℝ) ^ (-1 - β) ≤ t ^ (-1 - β) := Real.rpow_le_rpow_of_nonpos (hsub ht) ht.2 (by linarith)
      refine le_trans (le_of_eq ?_) (h6.trans h7)
      rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h8 := (mul_le_mul_of_nonneg_left h3 (heatKernel_nonneg zero_le_two z)).trans h4
    exact mul_le_mul h8 h5 (by norm_num) (heatKernel_nonneg (hsub ht).le z)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul] at h2
  rw [mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ hm]
  linarith

/-- **The comparison** of the time integrals at `z` and `z + w`. -/
private theorem exists_timeIntegral_le {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (w : Site) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Site, z ≠ 0 →
    IntegrableOn (fun t => heatKernel t z * t ^ (-1 - β)) (Ioi 0) → IntegrableOn (fun t => heatKernel t (z + w) * t ^ (-1 - β)) (Ioi 0) →
      timeIntegral β z ≤ K * timeIntegral β (z + w) := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_heat_head_le w
  obtain ⟨K₂, hK₂, h2⟩ := exists_heat_two_le hβ hβ1
  have hm : 0 < heatKernel 1 w := heatKernel_pos one_pos w
  have hI : IntervalIntegrable (fun t : ℝ => t ^ (-β)) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hI
  set I : ℝ := ∫ t in Ioc (0 : ℝ) 1, t ^ (-β)
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun t ht => Real.rpow_nonneg ht.1.le _
  refine ⟨K₁ * K₂ * I + 4 * (heatKernel 1 w)⁻¹, by positivity, fun z hz hi hi' => ?_⟩
  have hJ : 0 ≤ timeIntegral β (z + w) := setIntegral_nonneg measurableSet_Ioi fun t ht => integrand_nonneg ht _
  have hhead : ∫ t in Ioc (0 : ℝ) 1, heatKernel t z * t ^ (-1 - β) ≤ K₁ * K₂ * I * timeIntegral β (z + w) := by
    refine (setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) (hI.const_mul (K₁ * heatKernel 2 (z + w))) measurableSet_Ioc fun t ht => ?_).trans ?_
    · refine (mul_le_mul_of_nonneg_right (h1 t ht.1 ht.2 z hz) (Real.rpow_nonneg ht.1.le _)).trans (le_of_eq ?_)
      rw [mul_assoc, show -β = 1 + (-1 - β) by ring, Real.rpow_add ht.1, Real.rpow_one]
    · rw [integral_const_mul]
      calc K₁ * heatKernel 2 (z + w) * I ≤ K₁ * (K₂ * timeIntegral β (z + w)) * I := by gcongr; exact h2 _ hi'
        _ = _ := by ring
  have hshift : IntegrableOn (fun t => heatKernel (t + 1) (z + w) * (t + 1) ^ (-1 - β)) (Ioi 1) ∧
      ∫ t in Ioi (1 : ℝ), heatKernel (t + 1) (z + w) * (t + 1) ^ (-1 - β) ≤ timeIntegral β (z + w) := by
    have hp := measurePreserving_add_right (volume : Measure ℝ) 1
    have he := (Homeomorph.addRight (1 : ℝ)).measurableEmbedding
    have hpre : (fun t : ℝ => t + 1) ⁻¹' Ioi 2 = Ioi 1 := by
      ext t
      simp only [mem_preimage, mem_Ioi]
      constructor <;> intro h <;> linarith
    have hsub : Ioi (2 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_two
    constructor
    · have h := (hp.integrableOn_comp_preimage he (s := Ioi 2) (f := fun t => heatKernel t (z + w) * t ^ (-1 - β))).2 (hi'.mono_set hsub)
      rwa [hpre] at h
    · have h := hp.setIntegral_preimage_emb he (fun t => heatKernel t (z + w) * t ^ (-1 - β)) (Ioi 2)
      rw [hpre] at h
      rw [h]
      exact setIntegral_mono_set hi' ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => integrand_nonneg ht _)) hsub.eventuallyLE
  have htail : ∫ t in Ioi (1 : ℝ), heatKernel t z * t ^ (-1 - β) ≤ 4 * (heatKernel 1 w)⁻¹ * timeIntegral β (z + w) := by
    refine (setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi zero_le_one)) (hshift.1.const_mul (4 * (heatKernel 1 w)⁻¹)) measurableSet_Ioi
      fun t (ht : 1 < t) => ?_).trans ?_
    · have ht0 : 0 < t := one_pos.trans ht
      have h3 : heatKernel t z ≤ (heatKernel 1 w)⁻¹ * heatKernel (t + 1) (z + w) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hm]
        exact heat_mul_le ht0.le zero_le_one z w
      have h4 : t ^ (-1 - β) ≤ 4 * (t + 1) ^ (-1 - β) := by
        have h5 : (2 * t) ^ (-1 - β) ≤ (t + 1) ^ (-1 - β) := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
        rw [Real.mul_rpow zero_le_two ht0.le] at h5
        have h6 : (2 : ℝ) ^ (-2 : ℝ) ≤ 2 ^ (-1 - β) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        rw [Real.rpow_neg zero_le_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num] at h6
        have h7 := mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg ht0.le (-1 - β))
        linarith
      calc heatKernel t z * t ^ (-1 - β) ≤ (heatKernel 1 w)⁻¹ * heatKernel (t + 1) (z + w) * (4 * (t + 1) ^ (-1 - β)) :=
            mul_le_mul h3 h4 (Real.rpow_nonneg ht0.le _) (mul_nonneg (by positivity) (heatKernel_nonneg (by linarith) _))
        _ = _ := by ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hshift.2 (by positivity)
  rw [timeIntegral, ← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one)), add_mul]
  exact add_le_add hhead htail

/-! ### Comparison of the interactions -/

/-- `A(0) > 0`, from (e.subordination) and `p_t(0) < 1`. -/
private theorem kineticKernel_zero_pos {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) : 0 < kineticKernel ε 0 := by
  obtain ⟨hi, he⟩ := kineticSubordination ε hε hε1 0
  simp only [ite_true] at hi he
  rw [he]
  refine mul_pos (subordConst_pos hε hε1) ?_
  have hlt (t : ℝ) (ht : 0 < t) : heatKernel t 0 < 1 := by
    have h := sum_le_hasSum {0, Pi.single 0 1} (fun y _ => heatKernel_nonneg ht.le y) (hasSum_heatKernel ht.le)
    have hne : (0 : Site) ≠ Pi.single 0 1 := (Pi.single_ne_zero_iff.2 one_ne_zero).symm
    rw [Finset.sum_pair hne] at h
    linarith [heatKernel_pos ht (Pi.single 0 1)]
  have hpos (t : ℝ) (ht : 0 < t) : 0 < (1 - heatKernel t 0) * t ^ (-1 - alphaExp ε / 2) :=
    mul_pos (sub_pos.2 (hlt t ht)) (Real.rpow_pos_of_pos ht _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => (hpos t ht).le)) hi).2 ?_
  have h : Ioi (0 : ℝ) ⊆ Function.support (fun t => (1 - heatKernel t 0) * t ^ (-1 - alphaExp ε / 2)) ∩ Ioi 0 := fun t ht => ⟨(hpos t ht).ne', ht⟩
  refine lt_of_lt_of_le ?_ (measure_mono h)
  simp

private theorem kineticKernel_ne_zero {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (z : Site) : kineticKernel ε z ≠ 0 := by
  by_cases hz : z = 0
  · rw [hz]
    exact (kineticKernel_zero_pos hε hε1).ne'
  · obtain ⟨hi, he⟩ := timeIntegral_spec hε hε1 hz
    have h := mul_pos (subordConst_pos hε hε1) (timeIntegral_pos hi)
    rw [← he] at h
    exact (neg_pos.1 h).ne

/-- `|A(x,y)| ≤ C |A(0,y)|` for all `y`, with a constant that depends on `x` and `ε`. -/
private theorem exists_abs_interaction_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (x : Site) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Site, |latticeInteraction ε x y| ≤ K * |latticeInteraction ε 0 y| := by
  obtain ⟨K, hK, h⟩ := exists_timeIntegral_le (β := alphaExp ε / 2) (by rw [alphaExp]; linarith) (by rw [alphaExp]; linarith) (-x)
  let q (y : Site) : ℝ := |latticeInteraction ε x y| / |latticeInteraction ε 0 y|
  have hq (y : Site) : 0 ≤ q y := by positivity
  have hne (y : Site) : 0 < |latticeInteraction ε 0 y| := abs_pos.2 (kineticKernel_ne_zero hε hε1 _)
  refine ⟨K + q x + q 0, add_nonneg (add_nonneg hK (hq x)) (hq 0), fun y => ?_⟩
  rw [← div_le_iff₀ (hne y)]
  change q y ≤ _
  by_cases hyx : y = x
  · rw [hyx]; linarith [hq 0]
  by_cases hy0 : y = 0
  · rw [hy0]; linarith [hq x]
  have hz : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyx)
  have hz' : 0 - y ≠ 0 := by rwa [zero_sub, neg_ne_zero]
  obtain ⟨hi, he⟩ := timeIntegral_spec hε hε1 hz
  obtain ⟨hi', he'⟩ := timeIntegral_spec hε hε1 hz'
  have hw : x - y + -x = 0 - y := by abel
  have h1 := h (x - y) hz hi (by rwa [hw])
  rw [hw] at h1
  have hc := subordConst_pos hε hε1
  have h2 : q y ≤ K := by
    refine (div_le_iff₀ (hne y)).2 ?_
    rw [latticeInteraction, latticeInteraction, ← abs_neg, he, ← abs_neg (kineticKernel ε (0 - y)), he',
      abs_of_pos (mul_pos hc (timeIntegral_pos hi)), abs_of_pos (mul_pos hc (timeIntegral_pos hi'))]
    calc _ ≤ subordConst ε * (K * timeIntegral (alphaExp ε / 2) (0 - y)) := mul_le_mul_of_nonneg_left h1 hc.le
      _ = _ := by ring
  linarith [hq x, hq 0]

end DynWeight

open DynWeight

/-- **The class at the origin** (`Phi44Eps.InteractionClassAtOrigin.Stmt`, lines 364, 5664–5671). -/
theorem interactionClassAtOrigin : Phi44Eps.InteractionClassAtOrigin.Stmt := by
  intro ε hε hε1 u _ h x T
  obtain ⟨K, hK, hle⟩ := exists_abs_interaction_le hε hε1 x
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := K)) (h T))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  dsimp only
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hK, abs_mul, abs_mul, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hle y) (abs_nonneg _))

end Phi44Eps.Proofs
