module

import KPZ.Proofs.Common.LimitMeasurability
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.Invariant
public import KPZ.Statements.Sec11.Units
import KPZ.Proofs.Sec11.MaxUpdate.Growth
import KPZ.Proofs.Sec11.MaxUpdate.Measurable
import KPZ.Statements.Sec11.LimitInstances
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # The invariant height law in Theorem C -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.TheoremC

private theorem measurable_limitHeightSlice (t : ℝ) :
    Measurable (fun h : LimitHeight => limitHeightSlice h t) :=
  ContinuousMap.measurable_iff_eval.2 fun x => ContinuousMap.measurable_eval (t, x)

private theorem measurable_kernelSlice (st : OrderedTimes) :
    Measurable (fun L : Landscape => kernelSlice L st) :=
  ContinuousMap.measurable_iff_eval.2 fun z => ContinuousMap.measurable_eval (st, z)

private theorem centeredMaxUpdate_eq {K : KernelSlice} {f g g' : Height}
    (hg : IsCenteredMaxUpdate K f g) (hg' : IsCenteredMaxUpdate K f g') : g = g' := by
  obtain ⟨hg0, a, ha⟩ := hg
  obtain ⟨hg0', b, hb⟩ := hg'
  have hab := KPZ.eq_of_isAttainedMax (ha 0) (hb 0)
  rw [hg0, hg0', zero_add, zero_add] at hab
  ext x
  exact add_right_cancel (hab ▸ KPZ.eq_of_isAttainedMax (ha x) (hb x))

private def HasUnitUpperBound (K : KernelSlice) : Prop :=
  ∃ C : ℝ, ∀ x y : Plane, K (x, y) ≤ C * (1 + ‖x‖ + ‖y‖) - ‖x - y‖ ^ 2 / 2

private theorem measurableSet_unitUpperBound :
    MeasurableSet {K : KernelSlice | HasUnitUpperBound K} := by
  classical
  let seq := TopologicalSpace.denseSeq (Plane × Plane)
  have hd := TopologicalSpace.denseRange_denseSeq (Plane × Plane)
  let bound := fun (m : ℕ) (z : Plane × Plane) =>
    (m : ℝ) * (1 + ‖z.1‖ + ‖z.2‖) - ‖z.1 - z.2‖ ^ 2 / 2
  have heq : {K : KernelSlice | HasUnitUpperBound K} =
      ⋃ m : ℕ, ⋂ n : ℕ, {K : KernelSlice | K (seq n) ≤ bound m (seq n)} := by
    ext K
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨⌈C⌉₊, fun n => ?_⟩
      exact (hC (seq n).1 (seq n).2).trans <|
        sub_le_sub_right (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)) _
    · rintro ⟨m, hm⟩
      refine ⟨m, fun x y => ?_⟩
      have hclosed : IsClosed {z : Plane × Plane | K z ≤ bound m z} :=
        isClosed_le K.continuous (by dsimp [bound]; fun_prop)
      have hsub : range seq ⊆ {z : Plane × Plane | K z ≤ bound m z} := by
        rintro _ ⟨n, rfl⟩
        exact hm n
      exact closure_minimal hsub hclosed (hd (x, y))
  rw [heq]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n =>
    measurableSet_le (ContinuousMap.measurable_eval (seq n)) measurable_const

private theorem isLimitInvariantLaw_of_update {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → KernelSlice) (f g : Ω → Height)
    (hK : Measurable K) (hf : Measurable f)
    (hind : IndepFun K f P) (hlaw : P.map g = P.map f)
    (hnorm : ∀ᵐ ω ∂P, f ω 0 = 0)
    (hweight : ∀ᵐ ω ∂P, weightedHeight (f ω) < ⊤)
    (hbound : ∀ᵐ ω ∂P, HasUnitUpperBound (K ω))
    (hupdate : ∀ᵐ ω ∂P, IsCenteredMaxUpdate (K ω) (f ω) (g ω)) :
    IsLimitInvariantLaw (P.map K) IsSublinear (P.map f) := by
  obtain ⟨U, hU, hUupdate⟩ := Foundations.measurableCenteredMaxUpdate
  let A := fun ω => (K ω, f ω)
  have hA : Measurable A := hK.prodMk hf
  have hAlaw : P.map A = (P.map K).prod (P.map f) :=
    hind.map_prod_eq_prod_map_map hK.aemeasurable hf.aemeasurable
  have hn : ∀ᵐ z ∂P.map f, z 0 = 0 :=
    (ae_map_iff hf.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).2 hnorm
  have hw : ∀ᵐ z : Height ∂P.map f, weightedHeight z < ⊤ :=
    (ae_map_iff hf.aemeasurable
      (measurableSet_lt KPZ.measurable_weightedHeight measurable_const)).2 hweight
  have hab : ∀ᵐ z ∂P.map A, HasUnitUpperBound z.1 ∧ weightedHeight z.2 < ⊤ := by
    apply (ae_map_iff hA.aemeasurable ?_).2 (hbound.and hweight)
    exact (measurable_fst measurableSet_unitUpperBound).inter
      (measurableSet_lt (KPZ.measurable_weightedHeight.comp measurable_snd) measurable_const)
  have heq : U ∘ A =ᵐ[P] g := by
    filter_upwards [hupdate, hweight, hbound] with ω h₁ h₂ h₃
    exact centeredMaxUpdate_eq (hUupdate (K ω) (f ω) (Foundations.heightGrowthConversions.2 _ h₂) h₃) h₁
  refine ⟨inferInstance, hn.and (hw.mono fun x hx => Foundations.heightGrowthConversions.2 x hx),
    U, hU, ?_, ?_⟩
  · rw [← hAlaw]
    exact hab.mono fun z hz => hUupdate z.1 z.2 (Foundations.heightGrowthConversions.2 _ hz.2) hz.1
  · rw [← hAlaw, Measure.map_map hU hA, Measure.map_congr heq, hlaw]

private theorem zero_slope : linearHeight (0 : Plane) = 0 := by
  ext x
  simp [linearHeight]

/-- Attraction identifies the law preserved by every integer update with the time-zero height law. -/
public theorem eq_law_of_integer_updates_from_past
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) (hmZ : Measurable Z)
    (hAttract : ∀ᵐ ω ∂P, AttractsSublinearPerturbations (Z ω).1 (Z ω).2 0)
    (ν : Measure Height) [IsProbabilityMeasure ν] (hν : ∀ᵐ f ∂ν, IsSublinear f)
    (hUpdates : ∀ (n : ℕ) (hn : (0 : ℝ) < n),
      ∃ g : Ω × Height → Height, Measurable g ∧ (P.prod ν).map g = ν ∧
        ∀ᵐ z ∂P.prod ν, IsCenteredMaxUpdate
          (kernelSlice (Z z.1).1 ⟨(-(n : ℝ), 0), neg_lt_zero.mpr hn⟩) z.2 (g z)) :
    ν = P.map (fun ω => limitHeightSlice (Z ω).2 0) := by
  have hp (n : ℕ) : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  choose g hg hlaw hval using fun n => hUpdates (n + 1) (hp n)
  let h0 := fun ω => limitHeightSlice (Z ω).2 0
  have hm0 : Measurable h0 := (measurable_limitHeightSlice 0).comp hmZ.snd
  have hfprod : ∀ᵐ z ∂P.prod ν, IsSublinear z.2 := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    simpa using hν
  have hAprod : ∀ᵐ z ∂P.prod ν, AttractsSublinearPerturbations (Z z.1).1 (Z z.1).2 0 := by
    apply ae_of_ae_map (p := fun ω => AttractsSublinearPerturbations (Z ω).1 (Z ω).2 0)
      measurable_fst.aemeasurable
    simpa using hAttract
  have hlim : ∀ᵐ z ∂P.prod ν, Tendsto (fun n => g n z) atTop (𝓝 (h0 z.1)) := by
    filter_upwards [hfprod, hAprod, ae_all_iff.2 hval] with z hf ha hvalz
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro K hK
    have hcomp : IsCompact ((fun x : Plane => ((0 : ℝ), x)) '' K) :=
      hK.image (continuous_const.prodMk continuous_id)
    obtain ⟨T₀, _, hT⟩ := ha _ hcomp z.2 (by simpa [zero_slope] using hf)
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [eventually_ge_atTop ⌈T₀⌉₊] with n hn x hx
    have hTn : T₀ ≤ ((n + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hn.trans (Nat.le_succ n)))
    obtain ⟨ht, a, hmax0, hmax⟩ := hT _ hTn
    obtain ⟨hg0, b, hb⟩ := hvalz n
    have hab := KPZ.eq_of_isAttainedMax hmax0 (hb (0 : Plane))
    change a = g n z 0 + b at hab
    rw [hg0, zero_add] at hab
    obtain ⟨h0t, hxmax⟩ := hmax (0, x) (mem_image_of_mem _ hx)
    have hxeq := KPZ.eq_of_isAttainedMax hxmax (hb x)
    change h0 z.1 x + a = g n z x + b at hxeq
    have heq : h0 z.1 x = g n z x := add_right_cancel (hab ▸ hxeq)
    simpa [heq] using hε
  have hconv := tendstoInDistribution_of_ae_tendsto (fun n => (hg n).aemeasurable)
    (hm0.comp measurable_fst).aemeasurable hlim
  have hνconst : Tendsto (β := ProbabilityMeasure Height) (fun _ : ℕ => (⟨ν, inferInstance⟩ : ProbabilityMeasure Height))
      atTop (𝓝 (⟨ν, inferInstance⟩ : ProbabilityMeasure Height)) := tendsto_const_nhds
  have hνlim := tendsto_nhds_unique hνconst
    (show Tendsto (β := ProbabilityMeasure Height) (fun _ : ℕ => (⟨ν, inferInstance⟩ : ProbabilityMeasure Height)) atTop
      (𝓝 (⟨(P.prod ν).map (h0 ∘ Prod.fst), inferInstance⟩ : ProbabilityMeasure Height)) from by
          simpa only [hlaw] using hconv.tendsto)
  have heq := congrArg (fun m : ProbabilityMeasure Height => (m : Measure Height)) hνlim
  change ν = (P.prod ν).map (h0 ∘ Prod.fst) at heq
  rw [← Measure.map_map hm0 measurable_fst, Measure.map_fst_prod, measure_univ, one_smul] at heq
  exact heq

/-- The unit update preserves the normalized time-zero height law of a strong limit. -/
public theorem invariantLaw_in_strong_limit
    (hFixed : strong_limit_exists_and_fixed_time_properties.Stmt)
    (hUnits : strong_limit_rescale_and_moments.Stmt)
    (hWindow : strong_limit_window_bounds.Stmt)
    {η : Mollifier} {Cw δ cStar G : ℝ}
    (hCw : 1 ≤ Cw) (hG : HasUniformGrowthBounds η Cw δ cStar G)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) (hz : IsStrongLimit η Cw P Z) :
    IsLimitInvariantLaw (limitUnitLaw P Z) IsSublinear
      (P.map (fun ω => limitHeightSlice (Z ω).2 0)) := by
  let st : OrderedTimes := ⟨(0, 1), zero_lt_one⟩
  let K := fun ω => kernelSlice (Z ω).1 st
  let f := fun ω => limitHeightSlice (Z ω).2 0
  let g := fun ω => limitShape (Z ω).2 1
  have hmZ : Measurable Z := hz.choose_spec.2.1
  have hmK : Measurable K := (measurable_kernelSlice st).comp hmZ.fst
  have hmf : Measurable f := (measurable_limitHeightSlice 0).comp hmZ.snd
  obtain ⟨hzero, _, hup, _, hi, htrans, _⟩ := (hFixed η Cw hCw).2 Ω P Z hz
  have hindShape : IndepFun K (fun ω => limitShape (Z ω).2 0) P := by
    refine indep_of_indep_of_le_left (hi 0) ?_
    exact le_iSup_of_le ⟨st, le_rfl, zero_le_one⟩ le_rfl
  have hshape : (fun ω => limitShape (Z ω).2 0) =ᵐ[P] f := by
    filter_upwards [hzero] with ω hω
    ext x
    simp [limitShape, f, hω]
  have hind := hindShape.congr EventuallyEq.rfl hshape
  have hP : P.map g = P.map f := by
    let eval := fun z : Landscape × LimitHeight => limitHeightSlice z.2 0
    have heval : Measurable eval := (measurable_limitHeightSlice 0).comp measurable_snd
    have heq := congrArg (Measure.map eval) (htrans 1 0)
    have hmshift : Measurable (fun ω => translateLimit 1 0 (Z ω)) :=
      (KPZ.measurable_translateLimit 1 0).comp hmZ
    rw [Measure.map_map heval hmshift, Measure.map_map heval hmZ] at heq
    convert heq using 2
    · ext ω x
      simp [g, eval, limitShape, limitHeightSlice, translateLimit]
    · rfl
  have hstep : ∀ᵐ ω ∂P, IsCenteredMaxUpdate (K ω) (f ω) (g ω) := by
    filter_upwards [hup 0 1 zero_lt_one] with ω hω
    refine ⟨by simp [g, limitShape, limitHeightSlice], (Z ω).2 (1, 0), fun x => ?_⟩
    have hgx : g ω x + (Z ω).2 (1, 0) = (Z ω).2 (1, x) := by
      simp [g, limitShape, limitHeightSlice]
    rw [hgx]
    exact hω x
  obtain ⟨Cu, cu, Cm, _, _, hU⟩ := hUnits η Cw δ cStar G hCw hG
  have hw : ∀ᵐ ω ∂P, weightedHeight (f ω) < ⊤ := by
    have hb := (hU Ω P Z hz).2.2.2.2.2 1 le_rfl
    simp only [ENNReal.rpow_one] at hb
    exact ae_lt_top (KPZ.measurable_weightedHeight.comp hmf) (hb.trans_lt ENNReal.ofReal_lt_top).ne
  let α := δ / (2 + 2 * cStar)
  have hα : 0 < α := div_pos hG.1 (by linarith [hG.1, hG.2.1])
  have hα₁ : α ≤ 1 := (div_le_iff₀ (by linarith [hG.1, hG.2.1])).2
    (by linarith [hG.1, hG.2.1])
  obtain ⟨C, c, _, _, hW⟩ := hWindow η Cw δ cStar G α hCw hG hα le_rfl
  obtain ⟨U, _, hU₀, _, hbounds⟩ := hW Ω P Z hz (Icc 0 1) ordConnected_Icc
    (fun s hs t ht => by linarith [hs.1, ht.2])
  have hb : ∀ᵐ ω ∂P, HasUnitUpperBound (K ω) := by
    filter_upwards [hbounds] with ω hω
    refine ⟨U ω, fun x y => ?_⟩
    have hxy := hω.1 0 1 zero_lt_one ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ x y
    have hpow : (1 + ‖x‖ + ‖y‖) ^ α ≤ 1 + ‖x‖ + ‖y‖ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x, norm_nonneg y] : 1 ≤ 1 + ‖x‖ + ‖y‖) hα₁
    simp only [sub_zero, Real.one_rpow, mul_one] at hxy
    have hle := (le_abs_self _).trans
      (hxy.trans (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans (hU₀ ω))))
    change landscapeValue (Z ω).1 0 1 zero_lt_one x y ≤ _
    unfold landscapeGain at hle
    linarith
  exact isLimitInvariantLaw_of_update P K f g hmK hmf hind hP hzero hw hb hstep

end KPZ.TheoremC
