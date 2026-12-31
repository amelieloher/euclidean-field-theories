module

public import Phi44Eps.Proofs.Foundations.ItoMean.Error
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# The formula for means, for a continuous process

The conclusion of `ItoMean.Stmt` for the data `ItoData`: the function `E G(t,Z_t) - ∫₀ᵗ E I_u du` is continuous and has the right derivative zero, so it is constant.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Phi44Eps.Proofs.MeanIto.ItoData

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {S : ℝ → Matrix X X ℝ} {M Z β : ℝ → Ω → X → ℝ} {G Gt : ℝ → (X → ℝ) → ℝ} {G₁ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ}
  {G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ} {C : ℝ} {p : ℕ}

private theorem hess_continuousOn (D : ItoData P T S M Z β G Gt G₁ G₂ C p) (x y : X) : ContinuousOn (fun s => hess P Z G₂ s x y) (Icc 0 T) :=
  have h := D.entry (Pi.single x 1) (Pi.single y 1) (norm_single_le x) (norm_single_le y)
  (mean_continuousOn h.1 h.2 D.measZ D.momZ D.contZ).2

omit [DecidableEq X] in
private theorem pairing_integrable (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {s u : ℝ} (hs : s ∈ Icc 0 T) (hu : u ∈ Icc 0 T) :
    Integrable (fun ω => G₁ s (Z s ω) (β u ω)) P := by
  have mβ : Measurable (β u) := D.measβ.comp measurable_prodMk_left
  have hc : Continuous fun q : (X → ℝ) × (X → ℝ) => G₁ s q.1 q.2 := ((slice_continuous D.cont₁ hs).comp continuous_fst).clm_apply continuous_snd
  have m1 : AEStronglyMeasurable (fun ω => G₁ s (Z s ω) (β u ω)) P := (hc.measurable.comp ((D.measZ s).prodMk mβ)).aestronglyMeasurable
  have b1 : BddMoments P (Icc 0 T) fun _ ω => ‖G₁ s (Z s ω)‖ := (bddMoments_comp D.cont₁ D.grow₁ D.measZ D.momZ).comp (f := fun _ : ℝ => s) fun _ _ => hs
  have b := b1.norm_mul_norm D.momβ (fun _ _ => ((slice_continuous D.cont₁ hs).norm.measurable.comp (D.measZ s)).aestronglyMeasurable)
    fun u _ => (D.measβ.comp measurable_prodMk_left).aestronglyMeasurable
  refine (b.integrable hu (((slice_continuous D.cont₁ hs).norm.measurable.comp (D.measZ s)).norm.mul mβ.norm).aestronglyMeasurable).mono' m1 (ae_of_all _ fun ω => ?_)
  rw [norm_norm]
  exact (G₁ s (Z s ω)).le_opNorm _

/-- The generator is integrable, and its mean is the frozen generator at the same time. -/
private theorem generator_mean (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {u : ℝ} (hu : u ∈ Icc 0 T) :
    Integrable (fun ω => Gt u (Z u ω) + G₁ u (Z u ω) (β u ω) + (∑ x, ∑ y, S u x y * G₂ u (Z u ω) (Pi.single x 1) (Pi.single y 1)) / 2) P ∧
      ∫ ω, (Gt u (Z u ω) + G₁ u (Z u ω) (β u ω) + (∑ x, ∑ y, S u x y * G₂ u (Z u ω) (Pi.single x 1) (Pi.single y 1)) / 2) ∂P = frozen P S Z β Gt G₁ G₂ u u := by
  have h0 := (mean_continuousOn D.contT D.growT D.measZ D.momZ D.contZ).1 u hu
  have h1 := D.pairing_integrable hu hu
  have hi (x y : X) : Integrable (fun ω => S u x y * G₂ u (Z u ω) (Pi.single x 1) (Pi.single y 1)) P :=
    have h := D.entry (Pi.single x 1) (Pi.single y 1) (norm_single_le x) (norm_single_le y)
    ((mean_continuousOn h.1 h.2 D.measZ D.momZ D.contZ).1 u hu).const_mul _
  have hix (x : X) : Integrable (fun ω => ∑ y, S u x y * G₂ u (Z u ω) (Pi.single x 1) (Pi.single y 1)) P := integrable_finsetSum _ fun y _ => hi x y
  have h2 : Integrable (fun ω => (∑ x, ∑ y, S u x y * G₂ u (Z u ω) (Pi.single x 1) (Pi.single y 1)) / 2) P := (integrable_finsetSum _ fun x _ => hix x).div_const 2
  have h01 : Integrable (fun ω => Gt u (Z u ω) + G₁ u (Z u ω) (β u ω)) P := h0.add h1
  refine ⟨h01.add h2, ?_⟩
  rw [integral_add h01 h2, integral_add h0 h1, integral_div, integral_finsetSum _ fun x _ => hix x]
  simp only [frozen, hess]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _

private theorem frozen_diag_integrable (D : ItoData P T S M Z β G Gt G₁ G₂ C p) : IntervalIntegrable (fun u => frozen P S Z β Gt G₁ G₂ u u) volume 0 T := by
  simp only [frozen]
  refine IntervalIntegrable.add (IntervalIntegrable.add ?_ ?_) ?_
  · exact (mean_continuousOn D.contT D.growT D.measZ D.momZ D.contZ).2.intervalIntegrable_of_Icc D.hT
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le D.hT]
    exact (D.integrable_pairing D.cont₁ D.grow₁ D.measZ D.contZ D.momZ le_rfl le_rfl).integral_prod_left
  · refine ContinuousOn.intervalIntegrable_of_Icc D.hT (ContinuousOn.div_const (continuousOn_finsetSum _ fun x _ => continuousOn_finsetSum _ fun y _ => ?_) 2)
    exact (D.contS x y).mul (D.hess_continuousOn x y)

/-- Freezing the state changes the mean of the generator little. -/
private theorem frozen_tendsto (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Tendsto (fun u => frozen P S Z β Gt G₁ G₂ s u - frozen P S Z β Gt G₁ G₂ u u) (𝓝[Icc 0 T] s) (𝓝 0) := by
  have mβ (u : ℝ) : Measurable (β u) := D.measβ.comp measurable_prodMk_left
  have t0 : Tendsto (fun u => (∫ ω, Gt s (Z s ω) ∂P) - ∫ ω, Gt u (Z u ω) ∂P) (𝓝[Icc 0 T] s) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∫ ω, Gt s (Z s ω) ∂P)).sub ((mean_continuousOn D.contT D.growT D.measZ D.momZ D.contZ).2 s hs).tendsto
  have t1 : Tendsto (fun u => (∫ ω, G₁ s (Z s ω) (β u ω) ∂P) - ∫ ω, G₁ u (Z u ω) (β u ω) ∂P) (𝓝[Icc 0 T] s) (𝓝 0) := by
    have bW : BddMoments P (Icc 0 T) fun u ω => ‖β u ω‖ ^ 1 := D.momβ.npow 1
    obtain ⟨hρ, ht⟩ := tendsto_diff D.cont₁ D.grow₁ D.measZ D.momZ D.contZ (fun u _ => ((mβ u).norm.pow_const 1).aestronglyMeasurable) bW hs
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [self_mem_nhdsWithin] with u hu
    have i1 := D.pairing_integrable hs hu
    have i2 := D.pairing_integrable hu hu
    rw [← integral_sub i1 i2]
    have hc : Continuous fun q : (X → ℝ) × (X → ℝ) => ‖G₁ u q.1 - G₁ s q.2‖ :=
      (((slice_continuous D.cont₁ hu).comp continuous_fst).sub ((slice_continuous D.cont₁ hs).comp continuous_snd)).norm
    have mρ (v : ℝ) (hv : v ∈ Icc 0 T) : AEStronglyMeasurable (fun ω => ‖G₁ v (Z v ω) - G₁ s (Z s ω)‖) P := by
      have hc : Continuous fun q : (X → ℝ) × (X → ℝ) => ‖G₁ v q.1 - G₁ s q.2‖ :=
        (((slice_continuous D.cont₁ hv).comp continuous_fst).sub ((slice_continuous D.cont₁ hs).comp continuous_snd)).norm
      exact (hc.measurable.comp ((D.measZ v).prodMk (D.measZ s))).aestronglyMeasurable
    have i3 := (hρ.norm_mul_norm bW mρ fun u _ => ((mβ u).norm.pow_const 1).aestronglyMeasurable).integrable hu
      ((mρ u hu).norm.mul ((mβ u).norm.pow_const 1).norm.aestronglyMeasurable)
    simp only [norm_norm, Real.norm_eq_abs (‖β u _‖ ^ 1)] at i3
    refine (norm_integral_le_integral_norm _).trans (integral_mono (i1.sub i2).norm i3 fun ω => ?_)
    simp only
    rw [pow_one, abs_norm, ← sub_apply, norm_sub_rev (G₁ u (Z u ω))]
    exact ContinuousLinearMap.le_opNorm _ _
  have t2 : Tendsto (fun u => (∑ x, ∑ y, S u x y * (hess P Z G₂ s x y - hess P Z G₂ u x y)) / 2) (𝓝[Icc 0 T] s) (𝓝 0) := by
    have h : Tendsto (fun u => (∑ x, ∑ y, S u x y * (hess P Z G₂ s x y - hess P Z G₂ u x y)) / 2) (𝓝[Icc 0 T] s) (𝓝 ((∑ x, ∑ y, S s x y * (hess P Z G₂ s x y - hess P Z G₂ s x y)) / 2)) :=
      (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
        (D.contS x y s hs).tendsto.mul (tendsto_const_nhds.sub (D.hess_continuousOn x y s hs).tendsto)).div_const 2
    simpa using h
  have h := (t0.add t1).add t2
  simp only [add_zero] at h
  refine h.congr fun u => ?_
  simp only [frozen, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The right derivative of `E G(t,Z_t) - ∫₀ᵗ E I_u du` is zero. -/
private theorem right_deriv (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {s : ℝ} (hs : s ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => (∫ ω, G t (Z t ω) ∂P) - ∫ u in (0 : ℝ)..t, frozen P S Z β Gt G₁ G₂ u u) 0 (Ici s) s := by
  have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 (D.frozen_tendsto hs') (ε / 2) hε2)
  filter_upwards [Ioc_mem_nhdsGT hs.2, Metric.tendsto_nhds.1 (D.error_small hs.1 hs.2) (ε / 2) hε2, Ioo_mem_nhdsGT (show s < s + δ by linarith)] with t ht herr htδ
  have hst : 0 < t - s := sub_pos.2 ht.1
  have hd := D.frozen_diag_integrable
  have hsub (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : IntervalIntegrable (fun u => frozen P S Z β Gt G₁ G₂ u u) volume a b :=
    hd.mono_set (by rw [uIcc_of_le D.hT]; exact uIcc_subset_Icc ha hb)
  have ht' : t ∈ Icc 0 T := ⟨hs.1.trans ht.1.le, ht.2⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 D.hT
  have hfr : IntervalIntegrable (fun u => frozen P S Z β Gt G₁ G₂ s u) volume s t := by
    obtain ⟨f1, f2⟩ := D.frozen_integrable hs.1 ht.1.le ht.2
    exact (intervalIntegrable_const.add f1).add f2
  have hE := D.error_mean hs.1 ht.1 ht.2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hsub 0 s h0 hs') (hsub s t hs' ht')
  have hdiff := intervalIntegral.integral_sub hfr (hsub s t hs' ht')
  have hI : ‖∫ u in s..t, (frozen P S Z β Gt G₁ G₂ s u - frozen P S Z β Gt G₁ G₂ u u)‖ ≤ ε / 2 * |t - s| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [uIoc_of_le ht.1.le] at hu
    have h := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hu.1)]; linarith [hu.2, htδ.2], hs.1.trans hu.1.le, hu.2.trans ht.2⟩
    simp only [mem_ofPred_eq, dist_zero_right] at h
    exact h.le
  have hA : |∫ ω, err M Z β G Gt G₁ G₂ s t ω ∂P| ≤ ε / 2 * (t - s) := by
    rw [Real.dist_eq, sub_zero] at herr
    have h1 := (le_abs_self _).trans herr.le
    rw [div_le_iff₀ hst] at h1
    have h2 := norm_integral_le_integral_norm (μ := P) (err M Z β G Gt G₁ G₂ s t)
    simp only [Real.norm_eq_abs] at h2
    exact h2.trans h1
  rw [smul_zero, sub_zero, Real.norm_of_nonneg hst.le]
  rw [abs_of_pos hst] at hI
  have hid : ((∫ ω, G t (Z t ω) ∂P) - ∫ u in (0 : ℝ)..t, frozen P S Z β Gt G₁ G₂ u u) - ((∫ ω, G s (Z s ω) ∂P) - ∫ u in (0 : ℝ)..s, frozen P S Z β Gt G₁ G₂ u u) =
      (∫ ω, err M Z β G Gt G₁ G₂ s t ω ∂P) + ∫ u in s..t, (frozen P S Z β Gt G₁ G₂ s u - frozen P S Z β Gt G₁ G₂ u u) := by
    rw [hE, hdiff, ← hsplit]
    ring
  rw [hid]
  refine (norm_add_le _ _).trans ((add_le_add hA hI).trans_eq ?_)
  ring

/-- **The formula for means** for a continuous process. -/
public theorem formula (D : ItoData P T S M Z β G Gt G₁ G₂ C p) :
    let I : ℝ → Ω → ℝ := fun t ω => Gt t (Z t ω) + G₁ t (Z t ω) (β t ω) + (∑ x, ∑ y, S t x y * G₂ t (Z t ω) (Pi.single x 1) (Pi.single y 1)) / 2
    (∀ t ∈ Icc 0 T, Integrable (fun ω => G t (Z t ω)) P) ∧ (∀ t ∈ Icc 0 T, Integrable (I t) P) ∧ IntervalIntegrable (fun t => ∫ ω, I t ω ∂P) volume 0 T ∧
      ∫ ω, G T (Z T ω) ∂P = (∫ ω, G 0 (Z 0 ω) ∂P) + ∫ t in (0 : ℝ)..T, ∫ ω, I t ω ∂P := by
  intro I
  obtain ⟨C', hC', hgr⟩ := growth_of_deriv D.hT D.hC D.derivT D.deriv₁ D.growT D.grow₁
  obtain ⟨hGi, hGc⟩ := mean_continuousOn (continuousOn_of_deriv D.hC D.derivT D.deriv₁ D.grow₁) hgr D.measZ D.momZ D.contZ
  have hd := D.frozen_diag_integrable
  have hI (t : ℝ) (ht : t ∈ Icc 0 T) : ∫ ω, I t ω ∂P = frozen P S Z β Gt G₁ G₂ t t := (D.generator_mean ht).2
  have hcongr : ∫ t in (0 : ℝ)..T, ∫ ω, I t ω ∂P = ∫ t in (0 : ℝ)..T, frozen P S Z β Gt G₁ G₂ t t :=
    intervalIntegral.integral_congr fun t ht => hI t (by rwa [uIcc_of_le D.hT] at ht)
  refine ⟨hGi, fun t ht => (D.generator_mean ht).1, hd.congr fun t ht => (hI t ?_).symm, ?_⟩
  · rw [uIoc_of_le D.hT] at ht
    exact ⟨ht.1.le, ht.2⟩
  have hprim : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, frozen P S Z β Gt G₁ G₂ u u) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hd left_mem_uIcc
    rwa [uIcc_of_le D.hT] at h
  have h : (∫ ω, G T (Z T ω) ∂P) - ∫ u in (0 : ℝ)..T, frozen P S Z β Gt G₁ G₂ u u = (∫ ω, G 0 (Z 0 ω) ∂P) - ∫ u in (0 : ℝ)..0, frozen P S Z β Gt G₁ G₂ u u :=
    constant_of_has_deriv_right_zero (hGc.sub hprim) (fun s hs => D.right_deriv hs) T (right_mem_Icc.2 D.hT)
  rw [intervalIntegral.integral_same, sub_zero] at h
  rw [hcongr, ← h]
  ring

end Phi44Eps.Proofs.MeanIto.ItoData
