module

public import SigmaModel.Defs.Grad.Cost
public import SigmaModel.Proofs.Grad.ProjectionDirect.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# GradProjectionDirect: one direction, and the measurability of the dual norm
P2:L3570–3575. The first lemma is the Cauchy–Schwarz and Young step for one tangent
direction: the velocity term is paired in the joint law, the score term is a
remainder. The second gives a measurable version of the dual norm of a derivative.
-/

public section

namespace SigmaModel.GradProjectionDirect

open MeasureTheory ProbabilityTheory Filter Compact Grad
open scoped ENNReal Topology

noncomputable section

/-- The estimate of one direction: `W` is the derivative of the test along the undone
velocity, `D` the derivative of the history average, and their difference is the score. -/
theorem direction_estimate {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (ν : Measure Ω) [IsFiniteMeasure ν] (κr : Kernel Ω Γ) [IsSFiniteKernel κr]
    (W : Ω × Γ → ℂ) (hW : AEStronglyMeasurable W (ν ⊗ₘ κr))
    (M : Ω × Γ → ℝ) (hM : Integrable M (ν ⊗ₘ κr)) (hM0 : ∀ᵐ p ∂(ν ⊗ₘ κr), 0 ≤ M p)
    (Hr Hi : Ω × Γ → ℝ≥0∞) (hHr : Measurable Hr) (hHi : Measurable Hi)
    (hHrf : ∫⁻ p, Hr p ∂(ν ⊗ₘ κr) ≠ ∞) (hHif : ∫⁻ p, Hi p ∂(ν ⊗ₘ κr) ≠ ∞)
    (hr : ∀ᵐ p ∂(ν ⊗ₘ κr), (W p).re ^ 2 ≤ (Hr p).toReal * M p)
    (hi : ∀ᵐ p ∂(ν ⊗ₘ κr), (W p).im ^ 2 ≤ (Hi p).toReal * M p)
    (D : Ω → ℂ) (hD : Integrable D ν)
    (Cu Rs : Ω → ℝ) (hCu : Integrable Cu ν) (hRs : Integrable Rs ν)
    (hCu0 : ∀ z, 0 ≤ Cu z) (hRs0 : ∀ z, 0 ≤ Rs z) {κ : ℝ} (hκ : 0 < κ)
    (hS : ∀ᵐ z ∂ν, ∀ t : ℝ, 0 < t →
      ‖D z - ∫ γ, W (z, γ) ∂κr z‖ ≤ κ * ((t * Cu z + Rs z / t) / 2))
    {ε m cu rs : ℝ} (hε : 0 < ε) (hm : ∫ p, M p ∂(ν ⊗ₘ κr) ≤ m)
    (hcu : ∫ z, Cu z ∂ν ≤ cu) (hrs : ∫ z, Rs z ∂ν ≤ rs) :
    (∫ z, (D z).re ∂ν) ^ 2 ≤ (1 + ε) * (m * (∫⁻ p, Hr p ∂(ν ⊗ₘ κr)).toReal) +
        (1 + 1 / ε) * (κ ^ 2 * (cu * rs)) ∧
    (∫ z, (D z).im ∂ν) ^ 2 ≤ (1 + ε) * (m * (∫⁻ p, Hi p ∂(ν ⊗ₘ κr)).toReal) +
        (1 + 1 / ε) * (κ ^ 2 * (cu * rs)) := by
  set μ := ν ⊗ₘ κr with hμ
  have hm0 : 0 ≤ ∫ p, M p ∂μ := integral_nonneg_of_ae hM0
  have hcu0 : 0 ≤ ∫ z, Cu z ∂ν := integral_nonneg hCu0
  have hrs0 : 0 ≤ ∫ z, Rs z ∂ν := integral_nonneg hRs0
  -- the velocity term
  have half (T : Ω × Γ → ℝ) (hT : AEStronglyMeasurable T μ) (H : Ω × Γ → ℝ≥0∞)
      (hH : Measurable H) (hHf : ∫⁻ p, H p ∂μ ≠ ∞)
      (hTH : ∀ᵐ p ∂μ, T p ^ 2 ≤ (H p).toReal * M p) :
      Integrable T μ ∧ (∫ p, T p ∂μ) ^ 2 ≤ m * (∫⁻ p, H p ∂μ).toReal := by
    have hHi' : Integrable (fun p => (H p).toReal) μ :=
      integrable_toReal_of_lintegral_ne_top hH.aemeasurable hHf
    have hHint : ∫ p, (H p).toReal ∂μ = (∫⁻ p, H p ∂μ).toReal :=
      integral_toReal hH.aemeasurable (ae_lt_top hH hHf)
    have hpt (t : ℝ) (ht : 0 < t) : ∀ᵐ p ∂μ, |T p| ≤ (t * M p + (H p).toReal / t) / 2 := by
      filter_upwards [hTH, hM0] with p hp h0
      exact abs_le_young h0 ENNReal.toReal_nonneg ht hp
    have hb (t : ℝ) : Integrable (fun p => (t * M p + (H p).toReal / t) / 2) μ :=
      ((hM.const_mul t).add (hHi'.div_const t)).div_const 2
    have hTi : Integrable T μ := (hb 1).mono' hT (hpt 1 one_pos)
    refine ⟨hTi, ?_⟩
    have h : (∫ p, T p ∂μ) ^ 2 ≤ (∫ p, M p ∂μ) * (∫⁻ p, H p ∂μ).toReal := by
      refine sq_le_mul_of_forall hm0 ENNReal.toReal_nonneg fun t ht => ?_
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hb t)
        ((hpt t ht).mono fun p hp => by rwa [Real.norm_eq_abs])).trans_eq ?_
      rw [integral_div, integral_add (hM.const_mul t) (hHi'.div_const t), integral_const_mul,
        integral_div, hHint]
    exact h.trans (mul_le_mul_of_nonneg_right hm ENNReal.toReal_nonneg)
  obtain ⟨hre, hre2⟩ := half (fun p => (W p).re)
    (Complex.continuous_re.comp_aestronglyMeasurable hW) Hr hHr hHrf hr
  obtain ⟨him, him2⟩ := half (fun p => (W p).im)
    (Complex.continuous_im.comp_aestronglyMeasurable hW) Hi hHi hHif hi
  have hWi : Integrable W μ := by
    have h : Integrable (fun p => ((W p).re : ℂ) + ((W p).im : ℂ) * Complex.I) μ :=
      hre.ofReal.add (him.ofReal.mul_const _)
    exact h.congr (.of_forall fun p => Complex.re_add_im _)
  -- the score term
  have hI : Integrable (fun z => ∫ γ, W (z, γ) ∂κr z) ν := hWi.integral_compProd
  set s : ℂ := ∫ z, (D z - ∫ γ, W (z, γ) ∂κr z) ∂ν with hs
  have hsplit : ∫ z, D z ∂ν = (∫ p, W p ∂μ) + s := by
    rw [hs, integral_sub hD hI, hμ, Measure.integral_compProd hWi]
    ring
  have hs2 : ‖s‖ ^ 2 ≤ κ ^ 2 * (cu * rs) := by
    have h : (‖s‖ / κ) ^ 2 ≤ (∫ z, Cu z ∂ν) * ∫ z, Rs z ∂ν := by
      refine sq_le_mul_of_forall hcu0 hrs0 fun t ht => ?_
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hκ.le), div_le_iff₀ hκ, mul_comm _ κ]
      have hb : Integrable (fun z => κ * ((t * Cu z + Rs z / t) / 2)) ν :=
        (((hCu.const_mul t).add (hRs.div_const t)).div_const 2).const_mul κ
      refine (norm_integral_le_of_norm_le hb (hS.mono fun z hz => hz t ht)).trans_eq ?_
      rw [integral_const_mul, integral_div, integral_add (hCu.const_mul t) (hRs.div_const t),
        integral_const_mul, integral_div]
    rw [div_pow, div_le_iff₀ (pow_pos hκ 2)] at h
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hcu hrs hrs0 (hcu0.trans hcu)) (sq_nonneg _)
  -- assembly
  have comp (L : ℂ →L[ℝ] ℝ) (hL : ∀ x, |L x| ≤ ‖x‖) (d : ℝ)
      (ha : (∫ p, L (W p) ∂μ) ^ 2 ≤ m * d) :
      (∫ z, L (D z) ∂ν) ^ 2 ≤ (1 + ε) * (m * d) + (1 + 1 / ε) * (κ ^ 2 * (cu * rs)) := by
    have he : ∫ z, L (D z) ∂ν = (∫ p, L (W p) ∂μ) + L s := by
      rw [L.integral_comp_comm hD, L.integral_comp_comm hWi, hsplit, map_add]
    have hLs : (L s) ^ 2 ≤ κ ^ 2 * (cu * rs) := by
      refine le_trans ?_ hs2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hL s) 2
    rw [he]
    refine (add_sq_le_young _ _ hε).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left ha (by positivity)
    · exact mul_le_mul_of_nonneg_left hLs (by positivity)
  exact ⟨comp Complex.reCLM (fun x => Complex.abs_re_le_norm x) _ hre2,
    comp Complex.imCLM (fun x => Complex.abs_im_le_norm x) _ him2⟩

/-! ### A measurable version of the dual norm -/

section Continuity

variable {R n : ℕ} [NeZero R] {P : Type*} [TopologicalSpace P]
  {q : P → Config (Site R R) n} {v : P → Site R R → Amb n}

omit [NeZero R] in
private theorem continuous_spin (hq : Continuous q) (x : Site R R) :
    Continuous (fun p => (q p x : Amb n)) :=
  continuous_subtype_val.comp ((continuous_apply x).comp hq)

omit [NeZero R] in
private theorem continuous_spinProj (hq : Continuous q) (x : Site R R) {u : P → Amb n}
    (hu : Continuous u) : Continuous (fun p => Bg.spinProj (q p x : Amb n) (u p)) := by
  have hx := continuous_spin hq x
  unfold Bg.spinProj
  fun_prop

private theorem continuous_pairForm (W : Matrix (Site R R) (Site R R) ℝ) (hq : Continuous q)
    (hv : Continuous v) : Continuous (fun p => pairForm W (q p) (v p)) := by
  unfold pairForm
  refine (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul ?_).div_const 2
  have hx : Continuous (fun p => v p x) := (continuous_apply x).comp hv
  have hs : Continuous (fun p => (q p y : Amb n) - (q p x : Amb n)) :=
    (continuous_spin hq y).sub (continuous_spin hq x)
  unfold area
  exact ((hx.norm.pow 2).mul (hs.norm.pow 2)).sub ((hx.inner hs).pow 2)

private theorem continuous_edgeForm (hq : Continuous q) (hv : Continuous v) :
    Continuous (fun p => edgeForm (q p) (v p)) := by
  unfold edgeForm projectedEdge
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
  split
  · exact (continuous_spinProj hq x (u := fun p => v p y - v p x)
      (((continuous_apply y).comp hv).sub ((continuous_apply x).comp hv))).norm.pow 2
  · exact continuous_const

private theorem continuous_edgeVariation (hq : Continuous q) (x : Site R R) :
    Continuous (fun p => edgeVariation (Bg.ambientConfig (q p)) x) := by
  unfold edgeVariation
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun y _ => ?_)
  split
  · exact ((continuous_spin hq y).sub (continuous_spin hq x)).norm.pow 2
  · exact continuous_const

private theorem continuous_chordForm (hq : Continuous q) (hv : Continuous v) :
    Continuous (fun p => chordForm (q p) (v p)) := by
  unfold chordForm
  refine continuous_finsetSum _ fun x _ => Continuous.mul ?_
    (((continuous_apply x).comp hv).norm.pow 2)
  exact (continuous_edgeVariation hq x).rpow_const
    (fun _ => Or.inr (by unfold Compact.p; norm_num))

private theorem continuous_metric (K : ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (hq : Continuous q) (hv : Continuous v) :
    Continuous (fun p => metric K W (q p) (v p)) := by
  unfold metric
  refine (((continuous_finsetSum _ fun x _ => continuous_const.mul
    (((continuous_apply x).comp hv).norm.pow 2)).add (continuous_pairForm W hq hv)).add
    (continuous_const.mul (continuous_edgeForm hq hv))).add (continuous_chordForm hq hv)

end Continuity

/-- On a set of base points where the metric is uniformly positive, the dual norm of a
derivative has a measurable version. -/
theorem exists_measurable_dual {R n : ℕ} [NeZero R] (K : ℝ)
    (W : Matrix (Site R R) (Site R R) ℝ) (S : Set (Config (Site R R) n))
    (hco : ∀ q ∈ S, ∀ v, Tangent q v → countSq v / 2 ≤ metric K W q v)
    (f : Config (Site R R) n → ℝ) :
    ∃ H : Config (Site R R) n → ℝ≥0∞, Measurable H ∧
      ∀ q ∈ S, H q = ENNReal.ofReal (dualSq q (metric K W q) (derivative f q).toLinearMap) := by
  classical
  let e := TopologicalSpace.denseSeq (Site R R → Amb n)
  let proj : Config (Site R R) n → (Site R R → Amb n) → (Site R R → Amb n) :=
    fun q v x => Bg.spinProj (q x : Amb n) (v x)
  let ratio : Config (Site R R) n → (Site R R → Amb n) → ℝ :=
    fun q v => derivative f q (proj q v) ^ 2 / metric K W q (proj q v)
  have htan (q : Config (Site R R) n) (v : Site R R → Amb n) : Tangent q (proj q v) := by
    intro x
    have h : ‖(q x : Amb n)‖ = 1 := by simp
    simp [proj, Bg.spinProj, inner_sub_right, real_inner_smul_right, h]
  refine ⟨fun q => ⨆ k, ENNReal.ofReal (ratio q (e k)), ?_, fun q hq => ?_⟩
  · refine .iSup fun k => Measurable.ennreal_ofReal ?_
    have hp : Continuous (fun q : Config (Site R R) n => proj q (e k)) :=
      continuous_pi fun x => continuous_spinProj continuous_id x continuous_const
    have hc : Continuous (fun q : Config (Site R R) n => Bg.ambientConfig q) :=
      continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
    have hd : Measurable (fun q : Config (Site R R) n => derivative f q) :=
      (measurable_fderiv ℝ (normalizedExtension f)).comp hc.measurable
    have hnum : Measurable (fun q => derivative f q (proj q (e k))) := by
      have happ : Continuous (fun p : ((Site R R → Amb n) →L[ℝ] ℝ) × (Site R R → Amb n) =>
          p.1 p.2) := isBoundedBilinearMap_apply.continuous
      exact happ.measurable.comp (hd.prodMk hp.measurable)
    exact (hnum.pow_const 2).div (continuous_metric K W continuous_id hp).measurable
  · set ξ := (derivative f q).toLinearMap with hξ
    have hD0 : 0 ≤ dualSq q (metric K W q) ξ :=
      Real.sSup_nonneg (by
        rintro a ⟨v, -, -, rfl⟩
        positivity)
    have hM0 (v : Site R R → Amb n) (hv : Tangent q v) : 0 ≤ metric K W q v :=
      le_trans (div_nonneg (countSq_nonneg v) two_pos.le) (hco q hq v hv)
    have hle : (⨆ k, ENNReal.ofReal (ratio q (e k))) ≤
        ENNReal.ofReal (dualSq q (metric K W q) ξ) := by
      refine iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
      have h := sq_le_dualSq_mul K W q (hco q hq) ξ (proj q (e k)) (htan q _)
      exact div_le_of_le_mul₀ (hM0 _ (htan q _)) hD0 h
    have htop : (⨆ k, ENNReal.ofReal (ratio q (e k))) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    refine le_antisymm hle (ENNReal.ofReal_le_of_le_toReal ?_)
    refine dualSq_le K W q ξ _ fun v hv h1 => ?_
    refine (ENNReal.ofReal_le_iff_le_toReal htop).1 ?_
    rcases (hM0 v hv).eq_or_lt with h0 | h0
    · have hc : countSq v = 0 := by
        have := hco q hq v hv
        have := countSq_nonneg v
        linarith
      have hv0 : v = 0 := by
        funext x
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hc x
          (Finset.mem_univ x)
        simpa using pow_eq_zero_iff two_ne_zero |>.1 this
      simp [hv0]
    have hpv : proj q v = v := by
      funext x
      simp [proj, Bg.spinProj, hv x]
    have hrv : ξ v ^ 2 ≤ ratio q v := by
      simp only [ratio, hpv]
      change ξ v ^ 2 ≤ ξ v ^ 2 / metric K W q v
      rw [le_div_iff₀ h0]
      exact mul_le_of_le_one_right (sq_nonneg _) h1
    refine (ENNReal.ofReal_le_ofReal hrv).trans ?_
    have hpc : Continuous (proj q) :=
      continuous_pi fun x => continuous_spinProj (q := fun _ : Site R R → Amb n => q)
        continuous_const x (continuous_apply x)
    have hcont : ContinuousAt (fun w => ENNReal.ofReal (ratio q w)) v := by
      refine ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.div ?_ ?_ ?_)
      · exact (((derivative f q).continuous.comp hpc).pow 2).continuousAt
      · exact (continuous_metric K W continuous_const hpc).continuousAt
      · rw [hpv]
        exact h0.ne'
    have hcl : v ∈ closure (Set.range e) := by
      rw [(TopologicalSpace.denseRange_denseSeq _).closure_range]
      exact Set.mem_univ _
    have : (𝓝[Set.range e] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    refine le_of_tendsto (hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.range e))) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    obtain ⟨k, rfl⟩ := hw
    exact le_iSup (fun k => ENNReal.ofReal (ratio q (e k))) k

end

end SigmaModel.GradProjectionDirect
