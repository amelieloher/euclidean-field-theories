module

public import Phi44Eps.Proofs.Foundations.ItoMean.Observable
public import Phi44Eps.Proofs.Foundations.ItoMean.Taylor
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One step of the formula for means

The main step of `ItoMean.Stmt`. The data are collected in `ItoData`: a continuous process `Z` with `Z_t = Z_s + (M_t - M_s) + ∫_s^t β`, whose noise increments are independent of
the past, centred, with the covariance `½∫(S+Sᵀ)` and moments of the order of the powers of `√(t-s)`. The mean of the Taylor error over `[s,t]` is computed (`error_mean`) and
shown to be `o(t-s)` (`error_small`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Phi44Eps.Proofs.MeanIto

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

/-- The pairs of times `0 ≤ s < t ≤ T`. -/
@[expose] public def Pairs (T : ℝ) : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ T}

/-- What the proof uses about the process and the function. -/
public structure ItoData (P : Measure Ω) (T : ℝ) (S : ℝ → Matrix X X ℝ) (M Z β : ℝ → Ω → X → ℝ) (G Gt : ℝ → (X → ℝ) → ℝ) (G₁ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ)
    (G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ) (C : ℝ) (p : ℕ) : Prop where
  hT : 0 ≤ T
  contS : ∀ x y, ContinuousOn (fun t => S t x y) (Icc 0 T)
  measM : ∀ t ∈ Icc 0 T, Measurable (M t)
  contM : ∀ ω, ContinuousOn (fun t => M t ω) (Icc 0 T)
  measZ : ∀ t, Measurable (Z t)
  contZ : ∀ ω, Continuous fun t => Z t ω
  measβ : Measurable (Function.uncurry β)
  intβ : ∀ᵐ ω ∂P, IntervalIntegrable (fun u => β u ω) volume 0 T
  path : ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, Z t ω = Z s ω + ((M t ω - M s ω) + ∫ u in s..t, β u ω)
  indep : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → IndepFun (fun ω => M t ω - M s ω) (Z s) P
  mean : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ x, ∫ ω, (M t ω - M s ω) x ∂P = 0
  cov : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ x y,
    ∫ ω, (M t ω - M s ω) x * (M t ω - M s ω) y ∂P = ((∫ u in s..t, S u x y) + ∫ u in s..t, S u y x) / 2
  momM : BddMoments P (Pairs T) fun q ω => (√(q.2 - q.1))⁻¹ • (M q.2 ω - M q.1 ω)
  momZ : BddMoments P (Icc 0 T) Z
  momβ : BddMoments P (Icc 0 T) β
  hC : 0 ≤ C
  derivT : ∀ t ∈ Icc 0 T, ∀ z, HasDerivWithinAt (fun s => G s z) (Gt t z) (Icc 0 T) t
  deriv₁ : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (G t) (G₁ t z) z
  deriv₂ : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (G₁ t) (G₂ t z) z
  contT : ContinuousOn (Function.uncurry Gt) (Icc 0 T ×ˢ univ)
  cont₁ : ContinuousOn (Function.uncurry G₁) (Icc 0 T ×ˢ univ)
  cont₂ : ContinuousOn (Function.uncurry G₂) (Icc 0 T ×ˢ univ)
  growT : ∀ t ∈ Icc 0 T, ∀ z, ‖Gt t z‖ ≤ C * (1 + ‖z‖) ^ p
  grow₁ : ∀ t ∈ Icc 0 T, ∀ z, ‖G₁ t z‖ ≤ C * (1 + ‖z‖) ^ p
  grow₂ : ∀ t ∈ Icc 0 T, ∀ z, ‖G₂ t z‖ ≤ C * (1 + ‖z‖) ^ p

namespace ItoData

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {S : ℝ → Matrix X X ℝ} {M Z β : ℝ → Ω → X → ℝ} {G Gt : ℝ → (X → ℝ) → ℝ} {G₁ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ}
  {G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ} {C : ℝ} {p : ℕ}

omit [DecidableEq X] [IsProbabilityMeasure P] in
/-- The entries of the second derivative are continuous and of polynomial growth. -/
public theorem entry (D : ItoData P T S M Z β G Gt G₁ G₂ C p) (v w : X → ℝ) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ContinuousOn (Function.uncurry fun t z => G₂ t z v w) (Icc 0 T ×ˢ univ) ∧ ∀ t ∈ Icc 0 T, ∀ z, ‖G₂ t z v w‖ ≤ C * (1 + ‖z‖) ^ p := by
  refine ⟨(D.cont₂.clm_apply continuousOn_const).clm_apply continuousOn_const, fun t ht z => ?_⟩
  refine ((G₂ t z v).le_opNorm w).trans (le_trans ?_ (D.grow₂ t ht z))
  calc
    _ ≤ ‖G₂ t z‖ * ‖v‖ * ‖w‖ := by gcongr; exact (G₂ t z).le_opNorm v
    _ ≤ ‖G₂ t z‖ * 1 * 1 := by gcongr
    _ = _ := by ring

omit [DecidableEq X] [IsProbabilityMeasure P] in
/-- The noise increments are measurable. -/
public theorem measG (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {q : ℝ × ℝ} (hq : q ∈ Pairs T) : Measurable fun ω => M q.2 ω - M q.1 ω :=
  (D.measM _ ⟨hq.1.trans hq.2.1.le, hq.2.2⟩).sub (D.measM _ ⟨hq.1, hq.2.1.le.trans hq.2.2⟩)

omit [DecidableEq X] [IsProbabilityMeasure P] in
/-- The noise increments have bounded moments. -/
public theorem momG (D : ItoData P T S M Z β G Gt G₁ G₂ C p) : BddMoments P (Pairs T) fun q ω => M q.2 ω - M q.1 ω := by
  refine ((D.momM.npow 1).const_mul √T).mono (fun q hq => (D.measG hq).aestronglyMeasurable) fun q hq => ae_of_all _ fun ω => ?_
  have h0 : 0 < √(q.2 - q.1) := Real.sqrt_pos.2 (sub_pos.2 hq.2.1)
  rw [pow_one, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg (by positivity), ← mul_assoc, ← div_eq_mul_inv]
  refine le_mul_of_one_le_left (norm_nonneg _) ((one_le_div h0).2 (Real.sqrt_le_sqrt ?_))
  linarith [hq.1, hq.2.2]

omit [DecidableEq X] [IsProbabilityMeasure P] in
/-- The time integrals of the drift are measurable. -/
public theorem measR (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {q : ℝ × ℝ} (hq : q ∈ Pairs T) : Measurable fun ω => ∫ u in q.1..q.2, β u ω := by
  simp only [intervalIntegral.integral_of_le hq.2.1.le]
  exact (D.measβ.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc q.1 q.2))).measurable

omit [DecidableEq X] in
/-- The time integrals of the drift have bounded moments. -/
public theorem momR (D : ItoData P T S M Z β G Gt G₁ G₂ C p) : BddMoments P (Pairs T) fun q ω => ∫ u in q.1..q.2, β u ω := by
  refine (((bddMoments_integral D.measβ D.momβ D.intβ).npow 1).const_mul T).mono (fun q hq => (D.measR hq).aestronglyMeasurable) fun q hq => ae_of_all _ fun ω => ?_
  have h0 : 0 < q.2 - q.1 := sub_pos.2 hq.2.1
  have hT := D.hT
  rw [pow_one, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg (by positivity), ← mul_assoc, ← div_eq_mul_inv]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div h0).2 (by linarith [hq.1, hq.2.2]))

omit [DecidableEq X] in
/-- The drift term is integrable in the time and the sample. -/
public theorem integrable_pairing (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {L : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ} (hL : ContinuousOn (Function.uncurry L) (Icc 0 T ×ˢ univ))
    (hgr : ∀ t ∈ Icc 0 T, ∀ z, ‖L t z‖ ≤ C * (1 + ‖z‖) ^ p) {Y : ℝ → Ω → X → ℝ} (mY : ∀ t, Measurable (Y t)) (cY : ∀ ω, Continuous fun t => Y t ω)
    (hY : BddMoments P (Icc 0 T) Y) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    Integrable (Function.uncurry fun (u : ℝ) ω => L u (Y u ω) (β u ω)) ((volume.restrict (Ioc a b)).prod P) := by
  have hsub (u : ℝ) (hu : u ∈ Ioc a b) : u ∈ Icc 0 T := ⟨ha.trans hu.1.le, hu.2.trans hb⟩
  have mjoint : Measurable (Function.uncurry Y) := measurable_uncurry_of_continuous_of_measurable cY mY
  have hL' : Continuous fun q : ℝ × (X → ℝ) => L (projIcc 0 T D.hT q.1) q.2 :=
    hL.comp_continuous (f := fun q : ℝ × (X → ℝ) => ((projIcc 0 T D.hT q.1 : ℝ), q.2))
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd) fun q => ⟨(projIcc 0 T D.hT q.1).2, mem_univ _⟩
  have mf : Measurable fun q : ℝ × Ω => L (projIcc 0 T D.hT q.1) (Y q.1 q.2) (β q.1 q.2) := by
    have hc : Continuous fun q : (ℝ × (X → ℝ)) × (X → ℝ) => L (projIcc 0 T D.hT q.1.1) q.1.2 q.2 := (hL'.comp continuous_fst).clm_apply continuous_snd
    exact hc.measurable.comp ((measurable_fst.prodMk mjoint).prodMk D.measβ)
  have hm : AEStronglyMeasurable (Function.uncurry fun (u : ℝ) ω => L u (Y u ω) (β u ω)) ((volume.restrict (Ioc a b)).prod P) := by
    refine mf.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b)))] with q hq
    simp only [Function.uncurry, projIcc_of_mem D.hT (hsub _ hq)]
  have hbd : BddMoments P (Icc 0 T) fun u ω => L u (Y u ω) (β u ω) := by
    refine ((bddMoments_comp hL hgr mY hY).norm_mul_norm D.momβ (fun u hu => ?_) fun u _ => (D.measβ.comp measurable_prodMk_left).aestronglyMeasurable).mono
      (fun u hu => ?_) fun u hu => ae_of_all _ fun ω => ?_
    · exact ((slice_continuous hL hu).norm.measurable.comp (mY u)).aestronglyMeasurable
    · have hc : Continuous fun q : (X → ℝ) × (X → ℝ) => L u q.1 q.2 := ((slice_continuous hL hu).comp continuous_fst).clm_apply continuous_snd
      exact (hc.measurable.comp ((mY u).prodMk (D.measβ.comp measurable_prodMk_left))).aestronglyMeasurable
    · simp only [norm_mul, norm_norm]
      exact (L u (Y u ω)).le_opNorm _
  obtain ⟨K, hK⟩ := hbd 1
  simp only [pow_one] at hK
  rw [integrable_prod_iff hm]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, hm.prodMk_left] with u hu hu'
    exact (integrable_norm_iff hu').1 (hK u (hsub u hu)).1
  · refine (integrable_const K).mono' hm.norm.integral_prod_right' ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
    exact (hK u (hsub u hu)).2

private theorem expand (L : (X → ℝ) →L[ℝ] ℝ) (v : X → ℝ) : L v = ∑ x, v x * L (Pi.single x 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem expand₂ (B : (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ) (v : X → ℝ) : B v v = ∑ x, ∑ y, v x * v y * B (Pi.single x 1) (Pi.single y 1) := by
  rw [expand (B v) v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := expand ((ContinuousLinearMap.apply ℝ ℝ (Pi.single y 1 : X → ℝ)).comp B) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The mean of the second derivative with respect to the entries `x`, `y`. -/
@[expose] public noncomputable def hess (P : Measure Ω) (Z : ℝ → Ω → X → ℝ) (G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ) (s : ℝ) (x y : X) : ℝ :=
  ∫ ω, G₂ s (Z s ω) (Pi.single x 1) (Pi.single y 1) ∂P

/-- The mean of the generator at the time `u`, with the state frozen at the time `s`. -/
@[expose] public noncomputable def frozen (P : Measure Ω) (S : ℝ → Matrix X X ℝ) (Z β : ℝ → Ω → X → ℝ) (Gt : ℝ → (X → ℝ) → ℝ) (G₁ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ)
    (G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ) (s u : ℝ) : ℝ :=
  (∫ ω, Gt s (Z s ω) ∂P) + (∫ ω, G₁ s (Z s ω) (β u ω) ∂P) + (∑ x, ∑ y, S u x y * hess P Z G₂ s x y) / 2

/-- The coordinate vectors have norm at most one. -/
public theorem norm_single_le (x : X) : ‖(Pi.single x 1 : X → ℝ)‖ ≤ 1 := by
  rw [Pi.norm_single, norm_one]

/-- The Taylor error over `[s,t]` along the process. -/
@[expose] public noncomputable def err (M Z β : ℝ → Ω → X → ℝ) (G Gt : ℝ → (X → ℝ) → ℝ) (G₁ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ)
    (G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ) (s t : ℝ) (ω : Ω) : ℝ :=
  taylorError G Gt G₁ G₂ s t (Z s ω) (M t ω - M s ω) (∫ u in s..t, β u ω)

/-- The frozen generator is integrable in the time. -/
public theorem frozen_integrable (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    IntervalIntegrable (fun u => ∫ ω, G₁ s (Z s ω) (β u ω) ∂P) volume s t ∧ IntervalIntegrable (fun u => (∑ x, ∑ y, S u x y * hess P Z G₂ s x y) / 2) volume s t := by
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact (D.integrable_pairing (L := fun _ => G₁ s) (((slice_continuous D.cont₁ hsT).comp continuous_snd).continuousOn) (fun _ _ => D.grow₁ s hsT) (Y := fun _ => Z s)
      (fun _ => D.measZ s) (fun _ => continuous_const) (D.momZ.comp (f := fun _ => s) fun _ _ => hsT) hs ht).integral_prod_left
  · refine ContinuousOn.intervalIntegrable_of_Icc hst (ContinuousOn.div_const (continuousOn_finsetSum _ fun x _ => continuousOn_finsetSum _ fun y _ => ?_) 2)
    exact ((D.contS x y).mono (Icc_subset_Icc hs ht)).mul continuousOn_const

/-- The mean of the Taylor error. -/
public theorem error_mean (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ∫ ω, err M Z β G Gt G₁ G₂ s t ω ∂P = (∫ ω, G t (Z t ω) ∂P) - (∫ ω, G s (Z s ω) ∂P) - ∫ u in s..t, frozen P S Z β Gt G₁ G₂ s u := by
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  have htT : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
  have hq : (s, t) ∈ Pairs T := ⟨hs, hst, ht⟩
  obtain ⟨C', hC', hgr⟩ := growth_of_deriv D.hT D.hC D.derivT D.deriv₁ D.growT D.grow₁
  have hGi := (mean_continuousOn (continuousOn_of_deriv D.hC D.derivT D.deriv₁ D.grow₁) hgr D.measZ D.momZ D.contZ).1
  have hGt := (mean_continuousOn D.contT D.growT D.measZ D.momZ D.contZ).1 s hsT
  have mg := D.measG hq
  have ind := D.indep s t hs hst.le ht
  have mgx (x : X) : Measurable fun ω => (M t ω - M s ω) x := (measurable_pi_apply x).comp mg
  have hgx (x : X) : Integrable (fun ω => (M t ω - M s ω) x) P := by
    have h : BddMoments P (Pairs T) fun q ω => (M q.2 ω - M q.1 ω) x :=
      D.momG.mono (fun q hq => ((measurable_pi_apply x).comp (D.measG hq)).aestronglyMeasurable) fun q _ => ae_of_all _ fun ω => norm_le_pi_norm (M q.2 ω - M q.1 ω) x
    exact h.integrable hq (mgx x).aestronglyMeasurable
  have hgxy (x y : X) : Integrable (fun ω => (M t ω - M s ω) x * (M t ω - M s ω) y) P := by
    suffices h : BddMoments P (Pairs T) fun q ω => (M q.2 ω - M q.1 ω) x * (M q.2 ω - M q.1 ω) y from
      h.integrable hq ((mgx x).mul (mgx y)).aestronglyMeasurable
    refine (D.momG.norm_mul_norm D.momG (fun q hq => (D.measG hq).aestronglyMeasurable) fun q hq => (D.measG hq).aestronglyMeasurable).mono
      (fun q hq => (((measurable_pi_apply x).comp (D.measG hq)).mul ((measurable_pi_apply y).comp (D.measG hq))).aestronglyMeasurable)
      fun q _ => ae_of_all _ fun ω => ?_
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖M q.2 ω - M q.1 ω‖ * ‖M q.2 ω - M q.1 ω‖)]
    exact mul_le_mul (norm_le_pi_norm _ x) (norm_le_pi_norm _ y) (norm_nonneg _) (norm_nonneg _)
  -- the linear term in the noise
  have lin : Integrable (fun ω => G₁ t (Z s ω) (M t ω - M s ω)) P ∧ ∫ ω, G₁ t (Z s ω) (M t ω - M s ω) ∂P = 0 := by
    have hc (x : X) : Continuous fun z => G₁ t z (Pi.single x 1) := (slice_continuous D.cont₁ htT).clm_apply continuous_const
    have hi (x : X) : Integrable (fun ω => G₁ t (Z s ω) (Pi.single x 1)) P := by
      have hcz : ContinuousOn (Function.uncurry fun (_ : ℝ) z => G₁ t z (Pi.single x 1)) (Icc 0 T ×ˢ univ) := ((hc x).comp continuous_snd).continuousOn
      refine (mean_continuousOn hcz (C := C) (p := p) (fun _ _ z => ?_) D.measZ D.momZ D.contZ).1 s hsT
      refine ((G₁ t z).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_single_le x)).trans (D.grow₁ t htT z))
    have ix (x : X) : IndepFun (fun ω => (M t ω - M s ω) x) (fun ω => G₁ t (Z s ω) (Pi.single x 1)) P := ind.comp (measurable_pi_apply x) (hc x).measurable
    have hii (x : X) : Integrable (fun ω => (M t ω - M s ω) x * G₁ t (Z s ω) (Pi.single x 1)) P := (ix x).integrable_mul (hgx x) (hi x)
    have e : (fun ω => G₁ t (Z s ω) (M t ω - M s ω)) = fun ω => ∑ x, (M t ω - M s ω) x * G₁ t (Z s ω) (Pi.single x 1) := funext fun ω => expand _ _
    rw [e]
    refine ⟨integrable_finsetSum _ fun x _ => hii x, ?_⟩
    rw [integral_finsetSum _ fun x _ => hii x]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [(ix x).integral_fun_mul_eq_mul_integral (hgx x).aestronglyMeasurable (hi x).aestronglyMeasurable, D.mean s t hs hst.le ht x, zero_mul]
  -- the quadratic term in the noise
  have quad : Integrable (fun ω => G₂ s (Z s ω) (M t ω - M s ω) (M t ω - M s ω)) P ∧
      ∫ ω, G₂ s (Z s ω) (M t ω - M s ω) (M t ω - M s ω) ∂P = ∑ x, ∑ y, (∫ u in s..t, S u x y) * hess P Z G₂ s x y := by
    have he (x y : X) := D.entry (Pi.single x 1) (Pi.single y 1) (norm_single_le x) (norm_single_le y)
    have hi (x y : X) : Integrable (fun ω => G₂ s (Z s ω) (Pi.single x 1) (Pi.single y 1)) P :=
      (mean_continuousOn (he x y).1 (he x y).2 D.measZ D.momZ D.contZ).1 s hsT
    have ixy (x y : X) : IndepFun (fun ω => (M t ω - M s ω) x * (M t ω - M s ω) y) (fun ω => G₂ s (Z s ω) (Pi.single x 1) (Pi.single y 1)) P :=
      ind.comp ((measurable_pi_apply x).mul (measurable_pi_apply y)) (slice_continuous (he x y).1 hsT).measurable
    have hii (x y : X) : Integrable (fun ω => (M t ω - M s ω) x * (M t ω - M s ω) y * G₂ s (Z s ω) (Pi.single x 1) (Pi.single y 1)) P :=
      (ixy x y).integrable_mul (hgxy x y) (hi x y)
    have hsym (x y : X) : hess P Z G₂ s x y = hess P Z G₂ s y x :=
      integral_congr_ae (ae_of_all _ fun ω => second_derivative_symmetric (D.deriv₁ s hsT) (D.deriv₂ s hsT (Z s ω)) _ _)
    have e : (fun ω => G₂ s (Z s ω) (M t ω - M s ω) (M t ω - M s ω)) =
        fun ω => ∑ x, ∑ y, (M t ω - M s ω) x * (M t ω - M s ω) y * G₂ s (Z s ω) (Pi.single x 1) (Pi.single y 1) := funext fun ω => expand₂ _ _
    rw [e]
    refine ⟨integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hii x y, ?_⟩
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hii x y]
    have h1 (x y : X) : ∫ ω, (M t ω - M s ω) x * (M t ω - M s ω) y * G₂ s (Z s ω) (Pi.single x 1) (Pi.single y 1) ∂P =
        (∫ u in s..t, S u x y) * hess P Z G₂ s x y / 2 + (∫ u in s..t, S u y x) * hess P Z G₂ s y x / 2 := by
      rw [(ixy x y).integral_fun_mul_eq_mul_integral (hgxy x y).aestronglyMeasurable (hi x y).aestronglyMeasurable, D.cov s t hs hst.le ht x y, hsym y x]
      simp only [hess]
      ring
    have h2 : ∑ x, ∑ y, (∫ u in s..t, S u y x) * hess P Z G₂ s y x / 2 = ∑ x, ∑ y, (∫ u in s..t, S u x y) * hess P Z G₂ s x y / 2 := Finset.sum_comm
    calc
      _ = ∑ x, ∑ y, ((∫ u in s..t, S u x y) * hess P Z G₂ s x y / 2 + (∫ u in s..t, S u y x) * hess P Z G₂ s y x / 2) :=
        Finset.sum_congr rfl fun x _ => by rw [integral_finsetSum _ fun y _ => hii x y]; exact Finset.sum_congr rfl fun y _ => h1 x y
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [h2]
        simp only [← Finset.sum_add_distrib, add_halves]
  -- the drift
  have hprod := D.integrable_pairing (L := fun _ => G₁ s) (((slice_continuous D.cont₁ hsT).comp continuous_snd).continuousOn) (fun _ _ => D.grow₁ s hsT) (Y := fun _ => Z s)
      (fun _ => D.measZ s) (fun _ => continuous_const) (D.momZ.comp (f := fun _ => s) fun _ _ => hsT) hs ht
  have drift : Integrable (fun ω => G₁ s (Z s ω) (∫ u in s..t, β u ω)) P ∧
      ∫ ω, G₁ s (Z s ω) (∫ u in s..t, β u ω) ∂P = ∫ u in s..t, ∫ ω, G₁ s (Z s ω) (β u ω) ∂P := by
    have hae : (fun ω => ∫ u in Ioc s t, G₁ s (Z s ω) (β u ω)) =ᵐ[P] fun ω => G₁ s (Z s ω) (∫ u in s..t, β u ω) := by
      filter_upwards [D.intβ] with ω hω
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le D.hT] at hω
      rw [intervalIntegral.integral_of_le hst.le]
      exact (G₁ s (Z s ω)).integral_comp_comm (hω.mono_set (Ioc_subset_Ioc hs ht))
    refine ⟨hprod.integral_prod_right.congr hae, ?_⟩
    rw [← integral_congr_ae hae, intervalIntegral.integral_of_le hst.le, integral_integral_swap hprod]
  have hfr : ∫ u in s..t, frozen P S Z β Gt G₁ G₂ s u = (t - s) * (∫ ω, Gt s (Z s ω) ∂P) + (∫ u in s..t, ∫ ω, G₁ s (Z s ω) (β u ω) ∂P) +
      (∑ x, ∑ y, (∫ u in s..t, S u x y) * hess P Z G₂ s x y) / 2 := by
    obtain ⟨f1, f2⟩ := D.frozen_integrable hs hst.le ht
    have fxy (x y : X) : IntervalIntegrable (fun u => S u x y * hess P Z G₂ s x y) volume s t :=
      (((D.contS x y).mono (Icc_subset_Icc hs ht)).mul continuousOn_const).intervalIntegrable_of_Icc hst.le
    have fx (x : X) : IntervalIntegrable (fun u => ∑ y, S u x y * hess P Z G₂ s x y) volume s t :=
      (continuousOn_finsetSum _ fun y _ => ((D.contS x y).mono (Icc_subset_Icc hs ht)).mul continuousOn_const).intervalIntegrable_of_Icc hst.le
    simp only [frozen]
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add f1) f2, intervalIntegral.integral_add intervalIntegrable_const f1, intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_div, intervalIntegral.integral_finsetSum fun x _ => fx x]
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_finsetSum fun y _ => fxy x y]
    exact Finset.sum_congr rfl fun y _ => intervalIntegral.integral_mul_const _ _
  have hE : err M Z β G Gt G₁ G₂ s t =ᵐ[P] fun ω => (G t (Z t ω) - G s (Z s ω)) - (((t - s) * Gt s (Z s ω) + G₁ s (Z s ω) (∫ u in s..t, β u ω)) +
      G₁ t (Z s ω) (M t ω - M s ω) + G₂ s (Z s ω) (M t ω - M s ω) (M t ω - M s ω) / 2) := by
    filter_upwards [D.path] with ω hω
    simp only [err, taylorError, hω s hsT t htT]
  have i1 : Integrable (fun ω => (t - s) * Gt s (Z s ω) + G₁ s (Z s ω) (∫ u in s..t, β u ω)) P := (hGt.const_mul _).add drift.1
  have i2 : Integrable (fun ω => (t - s) * Gt s (Z s ω) + G₁ s (Z s ω) (∫ u in s..t, β u ω) + G₁ t (Z s ω) (M t ω - M s ω)) P := i1.add lin.1
  have i3 : Integrable (fun ω => G t (Z t ω) - G s (Z s ω)) P := (hGi t htT).sub (hGi s hsT)
  have i4 : Integrable (fun ω => (t - s) * Gt s (Z s ω) + G₁ s (Z s ω) (∫ u in s..t, β u ω) + G₁ t (Z s ω) (M t ω - M s ω) +
      G₂ s (Z s ω) (M t ω - M s ω) (M t ω - M s ω) / 2) P := i2.add (quad.1.div_const 2)
  rw [integral_congr_ae hE, integral_sub i3 i4, integral_sub (hGi t htT) (hGi s hsT),
    integral_add i2 (quad.1.div_const 2), integral_add i1 lin.1, integral_add (hGt.const_mul _) drift.1, integral_const_mul, integral_div, lin.2, quad.2, drift.2, hfr]
  ring

end ItoData

end Phi44Eps.Proofs.MeanIto
