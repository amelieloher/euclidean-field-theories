module

import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Common.LimitMeasurability
public import KPZ.Statements.Sec11.Attraction
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.TheoremC
public import KPZ.Statements.Sec11.Units
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Sec11.MaxUpdate
import KPZ.Proofs.Foundations.PathEvents.Projection
import KPZ.Statements.Sec11.LimitInstances
import Mathlib.Topology.Maps.Proper.Basic

/-! # Attraction and invariant laws at every slope

Corollary 11.17.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace KPZ

private theorem measurable_limitHeightSlice (t : ℝ) :
    Measurable (fun h : LimitHeight => limitHeightSlice h t) :=
  ContinuousMap.measurable_iff_eval.2 fun x => ContinuousMap.measurable_eval (t, x)

private theorem measurable_kernelSlice (st : OrderedTimes) :
    Measurable (fun L : Landscape => kernelSlice L st) :=
  ContinuousMap.measurable_iff_eval.2 fun z => ContinuousMap.measurable_eval (st, z)

private theorem eq_law_of_integer_updates_from_past
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) (hmZ : Measurable Z)
    (e : Plane) (hAttract : ∀ᵐ ω ∂P, AttractsSublinearPerturbations (Z ω).1 (Z ω).2 e)
    (ν : Measure Height) [IsProbabilityMeasure ν] (hν : ∀ᵐ f ∂ν, IsSublinear (f - linearHeight e))
    (hUpdates : ∀ (n : ℕ) (hn : (0 : ℝ) < n),
      ∃ g : Ω × Height → Height, Measurable g ∧ (P.prod ν).map g = ν ∧
        ∀ᵐ z ∂P.prod ν, IsCenteredMaxUpdate
          (kernelSlice (Z z.1).1 ⟨(-(n : ℝ), 0), neg_lt_zero.mpr hn⟩) z.2 (g z)) :
    ν = P.map (fun ω => limitHeightSlice (Z ω).2 0) := by
  have hp (n : ℕ) : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  choose g hg hlaw hval using fun n => hUpdates (n + 1) (hp n)
  let h0 := fun ω => limitHeightSlice (Z ω).2 0
  have hm0 : Measurable h0 := (measurable_limitHeightSlice 0).comp hmZ.snd
  have hfprod : ∀ᵐ z ∂P.prod ν, IsSublinear (z.2 - linearHeight e) := by
    apply ae_of_ae_map (p := fun f : Height => IsSublinear (f - linearHeight e)) measurable_snd.aemeasurable
    simpa using hν
  have hAprod : ∀ᵐ z ∂P.prod ν, AttractsSublinearPerturbations (Z z.1).1 (Z z.1).2 e := by
    apply ae_of_ae_map (p := fun ω => AttractsSublinearPerturbations (Z ω).1 (Z ω).2 e)
      measurable_fst.aemeasurable
    simpa using hAttract
  have hlim : ∀ᵐ z ∂P.prod ν, Tendsto (fun n => g n z) atTop (𝓝 (h0 z.1)) := by
    filter_upwards [hfprod, hAprod, ae_all_iff.2 hval] with z hf ha hvalz
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro K hK
    have hcomp : IsCompact ((fun x : Plane => ((0 : ℝ), x)) '' K) :=
      hK.image (continuous_const.prodMk continuous_id)
    obtain ⟨T₀, _, hT⟩ := ha _ hcomp z.2 hf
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

private theorem shear_value (e : Plane) (L : Landscape) {s t : ℝ} (hst : s < t)
    (x y : Plane) :
    landscapeValue (shearLandscape e L) s t hst (x + s • e) (y + t • e) =
      landscapeValue L s t hst x y - ⟪e, y - x⟫_ℝ - (‖e‖ ^ 2 / 2) * (t - s) := by
  simp only [landscapeValue, shearLandscape, ContinuousMap.add_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, add_sub_cancel_right]
  rw [show y + t • e - (x + s • e) = (y - x) + (t - s) • e by
    rw [sub_smul]; abel]
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

private theorem slope_value (e : Plane) (h : LimitHeight) (t : ℝ) (x : Plane) :
    slopeHeight e h (t, x) = h (t, x + t • e) + ⟪e, x⟫_ℝ + (‖e‖ ^ 2 / 2) * t := by
  simp only [slopeHeight, ContinuousMap.add_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  ring

private theorem attained_translate {F G : Plane → ℝ} {a c : ℝ} (b : Plane)
    (h : IsAttainedMax F a) (heq : ∀ x, G x = F (x + b) + c) :
    IsAttainedMax G (a + c) := by
  obtain ⟨le, y, hy⟩ := h
  refine ⟨fun x => ?_, y - b, ?_⟩
  · rw [heq]
    exact add_le_add_left (le _) _
  · rw [heq, sub_add_cancel, hy]

private theorem slope_update (e : Plane) (L : Landscape) (h : LimitHeight)
    {s t : ℝ} (hst : s < t)
    (hu : HasHeightUpdateAt (shearLandscape e L) h s t hst) :
    HasHeightUpdateAt L (slopeHeight e h) s t hst := by
  intro y
  rw [slope_value]
  rw [add_assoc]
  refine attained_translate (s • e) (hu (y + t • e)) ?_
  intro x
  simp only [slope_value, shear_value, inner_sub_right]
  ring

private theorem strongLimit_of_law {η : Mollifier} {Cw : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z W : Ω → Landscape × LimitHeight} (hz : IsStrongLimit η Cw P Z)
    (hw : Measurable W) (hlaw : P.map W = P.map Z) : IsStrongLimit η Cw P W := by
  obtain ⟨S, hS, hm, hc⟩ := hz
  refine ⟨S, hS, hw, fun k m ts hs => ?_⟩
  let eval := fun z : Landscape × LimitHeight =>
    ((fun i => kernelSlice z.1 (ts i)), fun j => limitHeightSlice z.2 (hs j))
  have he : Measurable eval := (measurable_pi_iff.2 fun i =>
    (measurable_kernelSlice (ts i)).comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun j => (measurable_limitHeightSlice (hs j)).comp measurable_snd)
  have heq : P.map (eval ∘ W) = P.map (eval ∘ Z) := by
    rw [← Measure.map_map he hw, hlaw, Measure.map_map he hm]
  let d := hc k m ts hs
  refine ⟨d.forall_aemeasurable, (he.comp hw).aemeasurable, ?_⟩
  have hprob : (⟨P.map (eval ∘ W), inferInstance⟩ :
      ProbabilityMeasure ((Fin k → KernelSlice) × (Fin m → Height))) =
      ⟨P.map (eval ∘ Z), inferInstance⟩ := Subtype.ext heq
  change Tendsto (β := ProbabilityMeasure ((Fin k → KernelSlice) × (Fin m → Height))) _ atTop (𝓝 (⟨P.map (eval ∘ W), inferInstance⟩ : ProbabilityMeasure ((Fin k → KernelSlice) × (Fin m → Height))))
  rw [hprob]
  exact d.tendsto

private def movingProfile (g : Height) (e : Plane) (T : ℝ) : Height :=
  g.comp ⟨fun z => z + T • e, by fun_prop⟩ -
    ContinuousMap.const Plane (g (T • e))

private theorem movingProfile_growth (g : Height) (hg : IsSublinear g) (e : Plane) :
    Tendsto (fun T => initialGrowth (movingProfile g e T) T) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => (not_lt_zero ha).elim, fun a ha => ?_⟩
  obtain ⟨b, hb, hba⟩ : ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal b ≤ a := by
    by_cases h : a = ⊤
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · exact ⟨a.toReal, ENNReal.toReal_pos ha.ne' h, (ENNReal.ofReal_toReal h).le⟩
  let ε := b / (2 * (1 + 2 * ‖e‖))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεb : ε * (1 + 2 * ‖e‖) = b / 2 := by
    dsimp [ε]
    field_simp
  obtain ⟨C, hC, hbound⟩ := Foundations.sublinear_affine_bound g hg ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (4 * C / b)]
    with T hT hTC
  have hsmall : 2 * C / T < b / 2 := by
    have := (div_lt_iff₀ hb).1 hTC
    exact (div_lt_iff₀ hT).2 (by linarith)
  have hs : initialGrowth (movingProfile g e T) T ≤ ENNReal.ofReal (2 * C / T + b / 2) := by
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ?_)
    have hx : ‖x + T • e‖ ≤ ‖x‖ + T * ‖e‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hT] using norm_add_le x (T • e)
    have hTe : ‖T • e‖ = T * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT]
    have hinc : |g (x + T • e) - g (T • e)| ≤ 2 * C + ε * (‖x‖ + 2 * (T * ‖e‖)) := by
      calc
        _ ≤ |g (x + T • e) - g 0| + |g (T • e) - g 0| := by rw [abs_sub_comm (g (T • e)) (g 0)]; exact abs_sub_le _ _ _
        _ ≤ _ := by
          have h₁ := hbound (x + T • e)
          have h₂ := hbound (T • e)
          rw [hTe] at h₂
          linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hx hε.le]
    have heps : ε ≤ b / 2 := by nlinarith only [hεb, mul_nonneg hε.le (norm_nonneg e)]
    simpa only [movingProfile, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.const_apply, zero_add, sub_self, sub_zero] using
      hinc.trans (show _ ≤ (2 * C / T + b / 2) * (T + ‖x‖) by
        have hCT := div_mul_cancel₀ (2 * C) hT.ne'
        nlinarith only [hCT, congrArg (· * T) hεb,
          mul_le_mul_of_nonneg_right heps (norm_nonneg x),
          mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hT.le) (norm_nonneg x),
          mul_nonneg hε.le hT.le])
  exact (hs.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hb).2 (by linarith))).trans_le hba

private theorem slope_attractsOn (e : Plane) (L : Landscape) (h : LimitHeight)
    (f : Height) (T : ℝ) (E : Set (ℝ × Plane)) (k : ℕ)
    (hE : ∀ z ∈ E, (z.1, z.2 + z.1 • e) ∈ observationBox k)
    (ha : AttractsOn (shearLandscape e L) h (observationBox k) T
      (movingProfile (f - linearHeight e) e T)) :
    AttractsOn L (slopeHeight e h) E T f := by
  obtain ⟨h0, a, ha0, ha⟩ := ha
  let g := f - linearHeight e
  let c := g (T • e) + (‖e‖ ^ 2 / 2) * T
  have heq (t : ℝ) (ht : -T < t) (x y : Plane) :
      f y + landscapeValue L (-T) t ht y x =
      movingProfile g e T (y + (-T) • e) +
        landscapeValue (shearLandscape e L) (-T) t ht (y + (-T) • e) (x + t • e) +
        (c + ⟪e, x⟫_ℝ + (‖e‖ ^ 2 / 2) * t) := by
    rw [shear_value]
    simp only [movingProfile, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.const_apply, neg_smul, neg_add_cancel_right, sub_neg_eq_add, inner_sub_right, c, g, linearHeight]
    ring
  refine ⟨h0, a + c, ?_, ?_⟩
  · apply attained_translate ((-T) • e) ha0
    intro y
    simpa only [zero_smul, add_zero, inner_zero_right, mul_zero] using heq 0 h0 0 y
  · intro z hz
    obtain ⟨ht, htmax⟩ := ha _ (hE z hz)
    refine ⟨ht, ?_⟩
    rw [show slopeHeight e h z + (a + c) =
        (h (z.1, z.2 + z.1 • e) + a) + (c + ⟪e, z.2⟫_ℝ + (‖e‖ ^ 2 / 2) * z.1) by
      change slopeHeight e h (z.1, z.2) + (a + c) = _
      rw [slope_value]
      ring]
    exact attained_translate ((-T) • e) htmax (heq z.1 ht z.2)

private theorem slope_attraction {η : Mollifier} {Cw δ cStar G : ℝ}
    (hCw : 1 ≤ Cw) (hG : HasUniformGrowthBounds η Cw δ cStar G)
    (hmoving : strong_limit_attracts_moving_heights.Stmt)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L : Ω → Landscape) (h : Ω → LimitHeight) (e : Plane)
    (hz : IsStrongLimit η Cw P (fun ω => (shearLandscape e (L ω), h ω))) :
    ∀ᵐ ω ∂P, AttractsSublinearPerturbations (L ω) (slopeHeight e (h ω)) e := by
  have hbox (k : ℕ) : ∀ᵐ ω ∂P, 1 ≤ k → ∀ g : Height, IsSublinear g →
      ∀ᶠ T in atTop, AttractsOn (shearLandscape e (L ω)) (h ω)
        (observationBox k) T (movingProfile g e T) := by
    by_cases hk : 1 ≤ k
    · obtain ⟨C, c, _, hc, hgood⟩ := hmoving η Cw δ cStar G hCw hG k hk
      obtain ⟨A, _, hA⟩ := hgood Ω P _ hz
      filter_upwards [KPZ.ae_exists_of_polynomial_compl P A hc (fun S => (hA S).2.1)] with ω hω
      obtain ⟨S, hS⟩ := hω
      exact fun _ g hg => ((hA S).2.2 ω hS).2 _ (movingProfile_growth g hg e)
    · exact .of_forall fun _ h => (hk h).elim
  filter_upwards [ae_all_iff.2 hbox] with ω hω
  intro E hE f hf
  let shift := fun z : ℝ × Plane => (z.1, z.2 + z.1 • e)
  have hc : Continuous shift := by dsimp [shift]; fun_prop
  obtain ⟨k, hk, hsub⟩ := KPZ.compact_subset_observationBox (hE.image hc)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hω k hk _ hf)
  refine ⟨max 1 T₀, zero_lt_one.trans_le (le_max_left _ _), fun T hT => ?_⟩
  exact slope_attractsOn e (L ω) (h ω) f T E k (fun z hz => hsub (mem_image_of_mem shift hz))
    (hT₀ T ((le_max_right _ _).trans hT))

/-- Countable spatial evaluations recover any already attained continuous update
and its normalization constant. -/
private theorem measurable_attained_update :
    ∃ (U : KernelSlice × Height → Height) (A : KernelSlice × Height → ℝ),
      Measurable U ∧ Measurable A ∧
      ∀ K f g a, g 0 = 0 →
        (∀ x, IsAttainedMax (fun y => f y + K (y, x)) (g x + a)) →
        U (K, f) = g ∧ A (K, f) = a := by
  let seq := TopologicalSpace.denseSeq Plane
  have hd := TopologicalSpace.denseRange_denseSeq Plane
  let ev := fun (f : Height) (n : ℕ) => f (seq n)
  have hev : Measurable ev := measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _
  have hevi : Function.Injective ev := by
    intro f g h
    apply ContinuousMap.ext
    apply congrFun (f.continuous.ext_on hd g.continuous ?_)
    rintro x ⟨n, rfl⟩
    exact congrFun h n
  let em := hev.measurableEmbedding hevi
  let supValue := fun (z : KernelSlice × Height) y =>
    (⨆ i : ℕ, (((z.2 (seq i) + z.1 (seq i, y)) : ℝ) : EReal)).toReal
  let reads := fun z n => supValue z (seq n) - supValue z 0
  have hmSup (y : Plane) : Measurable (fun z => supValue z y) := by
    apply measurable_ereal_toReal.comp
    exact Measurable.iSup fun i => measurable_coe_real_ereal.comp
      (((ContinuousMap.measurable_eval (seq i)).comp measurable_snd).add
        ((ContinuousMap.measurable_eval (seq i, y)).comp measurable_fst))
  have hmReads : Measurable reads :=
    measurable_pi_iff.2 fun _ => (hmSup _).sub (hmSup 0)
  refine ⟨em.invFun ∘ reads, (fun z => supValue z 0), em.measurable_invFun.comp hmReads,
    hmSup 0, ?_⟩
  intro K f g a hg₀ hgmax
  have hvn (y : Plane) : supValue (K, f) y = g y + a := by
    let V := fun x : Plane => ((f x + K (x, y) : ℝ) : EReal)
    have hV : Continuous V :=
      continuous_coe_real_ereal.comp
        (f.continuous.add (K.continuous.comp (continuous_id.prodMk continuous_const)))
    have hmax := hgmax y
    have h₁ : (⨆ n, V (seq n)) ≤ ((g y + a : ℝ) : EReal) :=
      iSup_le fun n => EReal.coe_le_coe_iff.2 (hmax.1 (seq n))
    obtain ⟨x, hx⟩ := hmax.2
    have hc : IsClosed {w : Plane | V w ≤ ⨆ n, V (seq n)} := isClosed_le hV continuous_const
    have hs : range seq ⊆ {w : Plane | V w ≤ ⨆ n, V (seq n)} := by
      rintro _ ⟨n, rfl⟩
      exact le_iSup (fun i => V (seq i)) n
    have hh := closure_minimal hs hc (hd x)
    change V x ≤ _ at hh
    rw [show V x = ((g y + a : ℝ) : EReal) from congrArg (fun r : ℝ => (r : EReal)) hx]
      at hh
    simpa only [supValue, V, EReal.toReal_coe] using congrArg EReal.toReal (le_antisymm h₁ hh)
  have he : reads (K, f) = ev g := by
    funext n
    change supValue (K, f) (seq n) - supValue (K, f) 0 = g (seq n)
    rw [hvn, hvn 0, hg₀, zero_add, add_sub_cancel_right]
  refine ⟨?_, by change supValue (K, f) 0 = a; rw [hvn 0, hg₀, zero_add]⟩
  change em.invFun (reads (K, f)) = g
  rw [he, em.leftInverse_invFun g]

/-- Failure at some endpoint is a projected Borel event. Attainment at a fixed
endpoint is Borel by exhaustion of the maximizer domain by compact balls. -/
private theorem ae_attained_update_map {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → KernelSlice × Height)
    (hD : Measurable D) (U : KernelSlice × Height → Height) (hU : Measurable U)
    (A : KernelSlice × Height → ℝ) (hA : Measurable A)
    (hgood : ∀ᵐ ω ∂P, U (D ω) 0 = 0 ∧ ∀ x,
      IsAttainedMax (fun y => (D ω).2 y + (D ω).1 (y, x)) (U (D ω) x + A (D ω))) :
    ∀ᵐ z ∂P.map D, IsCenteredMaxUpdate z.1 z.2 (U z) := by
  let B := (KernelSlice × Height) × (Plane × ℝ)
  let value := fun (p : B) (y : Plane) => p.1.2 y + p.1.1 (y, p.2.1)
  have hc : Continuous (fun p : B × Plane => value p.1 p.2) := by dsimp [value, B]; fun_prop
  have hupper : IsClosed {p : B | ∀ y, value p y ≤ p.2.2} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_le
      (hc.comp (continuous_id.prodMk continuous_const)) (continuous_snd.snd)
  let ball (n : ℕ) := Metric.closedBall (0 : Plane) (n : ℝ)
  have hhit (n : ℕ) : IsClosed {p : B | ∃ y ∈ ball n, value p y = p.2.2} := by
    let : CompactSpace (ball n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hclosed : IsClosed {p : B × ball n | value p.1 p.2 = p.1.2.2} :=
      isClosed_eq (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
        (continuous_fst.snd.snd)
    convert isClosedMap_fst_of_compactSpace _ hclosed using 1
    ext p
    constructor
    · rintro ⟨y, hy, hv⟩
      exact ⟨(p, ⟨y, hy⟩), hv, rfl⟩
    · rintro ⟨⟨_, y⟩, hv, rfl⟩
      exact ⟨y, y.2, hv⟩
  have hmax : MeasurableSet {p : B | IsAttainedMax (value p) p.2.2} := by
    have heq : {p : B | IsAttainedMax (value p) p.2.2} =
        {p : B | ∀ y, value p y ≤ p.2.2} ∩ ⋃ n : ℕ, {p : B | ∃ y ∈ ball n, value p y = p.2.2} := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion]
      constructor
      · rintro ⟨hu, y, hy⟩
        exact ⟨hu, ⌈‖y‖⌉₊, y, by simpa [ball, Metric.mem_closedBall] using Nat.le_ceil ‖y‖, hy⟩
      · rintro ⟨hu, _, y, _, hy⟩
        exact ⟨hu, y, hy⟩
    rw [heq]
    exact hupper.measurableSet.inter (MeasurableSet.iUnion fun n => (hhit n).measurableSet)
  let X := KernelSlice × Height
  let bad : Set (X × Plane) := {w | ¬ IsAttainedMax
    (fun y => w.1.2 y + w.1.1 (y, w.2)) (U w.1 w.2 + A w.1)}
  have hm : Measurable (fun w : X × Plane => (w.1, w.2, U w.1 w.2 + A w.1) : _ → B) :=
    measurable_fst.prodMk (measurable_snd.prodMk
      (((show Continuous (fun p : Height × Plane => p.1 p.2) by fun_prop).measurable.comp
        ((hU.comp measurable_fst).prodMk measurable_snd)).add (hA.comp measurable_fst)))
  have hb : MeasurableSet bad := hmax.compl.preimage hm
  let Q := P.map D
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  obtain ⟨J, hJ, hrep⟩ := Foundations.projectionMeasurable X Q _ le_rfl X Plane id measurable_id bad hb
  have hnull : NullMeasurableSet (Prod.fst '' bad) Q := hJ.nullMeasurableSet.congr hrep.symm
  have hQ : ∀ᵐ z ∂Q, z ∉ Prod.fst '' bad := by
    rw [ae_iff]
    simp only [not_not]
    change Q (Prod.fst '' bad) = 0
    rw [Measure.map_apply₀ hD.aemeasurable hnull]
    have hpre : ∀ᵐ ω ∂P, D ω ∉ Prod.fst '' bad := hgood.mono ?_
    · have heq : D ⁻¹' (Prod.fst '' bad) = {ω | D ω ∈ Prod.fst '' bad} := rfl
      rw [heq]
      simpa only [ae_iff, not_not] using hpre
    rintro ω ⟨_, hω⟩ ⟨⟨z, x⟩, hx, hz⟩
    change z = D ω at hz
    subst z
    exact hx (hω x)
  have hz : ∀ᵐ z ∂Q, U z 0 = 0 :=
    (ae_map_iff hD.aemeasurable
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp hU) measurable_const)).2
      (hgood.mono fun _ h => h.1)
  filter_upwards [hQ, hz] with z hq hz
  refine ⟨hz, A z, fun x => ?_⟩
  by_contra hn
  exact hq ⟨(z, x), hn, rfl⟩

private theorem slope_invariant {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : Ω → Landscape) (h : Ω → LimitHeight)
    (e : Plane) (hmL : Measurable L) (hmh : Measurable h)
    (hzero : ∀ᵐ ω ∂P, h ω (0, 0) = 0)
    (hweight : ∀ᵐ ω ∂P, weightedHeight (limitHeightSlice (h ω) 0) < ⊤)
    (hupdate : ∀ᵐ ω ∂P, HasHeightUpdateAt (L ω) (slopeHeight e (h ω)) 0 1 zero_lt_one)
    (hind : Indep (landscapeSigma (fun ω => shearLandscape e (L ω)) (Ici 0))
      (MeasurableSpace.comap (fun ω => limitShape (h ω) 0) inferInstance) P)
    (htrans : P.map (fun ω => translateLimit 1 e (shearLandscape e (L ω), h ω)) =
      P.map (fun ω => (shearLandscape e (L ω), h ω))) :
    IsLimitInvariantLaw (P.map (fun ω => kernelSlice (L ω) ⟨(0, 1), zero_lt_one⟩))
      (fun f => IsSublinear (f - linearHeight e))
      (P.map (fun ω => limitHeightSlice (slopeHeight e (h ω)) 0)) := by
  let st : OrderedTimes := ⟨(0, 1), zero_lt_one⟩
  let K := fun ω => kernelSlice (L ω) st
  let K' := fun ω => kernelSlice (shearLandscape e (L ω)) st
  let f := fun ω => limitHeightSlice (slopeHeight e (h ω)) 0
  let g := fun ω => limitShape (slopeHeight e (h ω)) 1
  let addSlope := fun v : Height => v + linearHeight e
  have hadd : Measurable addSlope := by dsimp [addSlope]; fun_prop
  have hmK : Measurable K := (measurable_kernelSlice st).comp hmL
  have hmf : Measurable f := ContinuousMap.measurable_iff_eval.2 fun x => by
    change Measurable (fun ω => slopeHeight e (h ω) (0, x))
    simp only [slope_value, zero_smul, add_zero, mul_zero]
    exact ((ContinuousMap.measurable_eval (0, x)).comp hmh).add measurable_const
  have hiK' : IndepFun K' (fun ω => limitShape (h ω) 0) P := by
    refine indep_of_indep_of_le_left hind ?_
    exact le_iSup_of_le ⟨st, le_rfl, zero_le_one⟩ le_rfl
  let undo := fun k : KernelSlice =>
    k.comp (⟨fun z => (z.1, z.2 + e), by fun_prop⟩ : C(Plane × Plane, Plane × Plane)) +
      (⟨fun z => ⟪e, z.2 - z.1⟫_ℝ + ‖e‖ ^ 2 / 2, by fun_prop⟩ : KernelSlice)
  have hundomeas : Measurable undo := by dsimp [undo]; fun_prop
  have hundo : undo ∘ K' = K := by
    funext ω
    ext z
    obtain ⟨x, y⟩ := z
    change landscapeValue (shearLandscape e (L ω)) 0 1 zero_lt_one x (y + e) +
      (⟪e, y - x⟫_ℝ + ‖e‖ ^ 2 / 2) = landscapeValue (L ω) 0 1 zero_lt_one x y
    have hs := shear_value e (L ω) zero_lt_one x y
    rw [zero_smul, add_zero, one_smul, sub_zero, mul_one] at hs
    rw [hs]
    ring
  have hindKF : IndepFun K f P := by
    have hi := hiK'.comp hundomeas hadd
    rw [hundo] at hi
    refine hi.congr EventuallyEq.rfl ?_
    filter_upwards [hzero] with ω hω
    ext x
    simp [addSlope, f, slope_value, limitShape, limitHeightSlice, linearHeight, hω]
  have hlaw : P.map g = P.map f := by
    let eval := fun z : Landscape × LimitHeight => addSlope (limitHeightSlice z.2 0)
    have heval : Measurable eval := hadd.comp ((measurable_limitHeightSlice 0).comp measurable_snd)
    have hs : Measurable (shearLandscape e) := by unfold shearLandscape; fun_prop
    have hsL : Measurable (fun ω => shearLandscape e (L ω)) := hs.comp hmL
    have ht : Measurable (translateLimit 1 e) := by unfold translateLimit; fun_prop
    have htL : Measurable (fun ω => translateLimit 1 e (shearLandscape e (L ω), h ω)) :=
      ht.comp (hsL.prodMk hmh)
    have hl := congrArg (Measure.map eval) htrans
    rw [Measure.map_map heval htL, Measure.map_map heval (hsL.prodMk hmh)] at hl
    have h₁ : eval ∘ (fun ω => translateLimit 1 e (shearLandscape e (L ω), h ω)) = g := by
      funext ω
      ext x
      simp only [eval, addSlope, g, Function.comp_apply, translateLimit, limitHeightSlice,
        ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        ContinuousMap.sub_apply, ContinuousMap.const_apply, zero_add, limitShape, slope_value,
        one_smul, add_zero, inner_zero_right, linearHeight]
      ring
    have h₂ : eval ∘ (fun ω => (shearLandscape e (L ω), h ω)) = f := by
      funext ω
      ext x
      simp [eval, addSlope, f, limitHeightSlice, slope_value, linearHeight]
    rwa [h₁, h₂] at hl
  have hfsub : ∀ ω, f ω - linearHeight e = limitHeightSlice (h ω) 0 := by
    intro ω
    ext x
    simp [f, limitHeightSlice, slope_value, linearHeight]
  have ha : ∀ᵐ v : Height ∂P.map f, v 0 = 0 ∧ weightedHeight (v - linearHeight e) < ⊤ := by
    have hm : Measurable (fun v : Height => v - linearHeight e) := by fun_prop
    apply (ae_map_iff hmf.aemeasurable
      ((measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const).inter
        (measurableSet_lt (KPZ.measurable_weightedHeight.comp hm) measurable_const))).2
    filter_upwards [hzero, hweight] with ω h₀ hw
    refine ⟨?_, ?_⟩
    · simp [f, limitHeightSlice, slope_value, h₀]
    · change weightedHeight (f ω - linearHeight e : Height) < ⊤
      rw [hfsub]
      exact hw
  obtain ⟨U, A, hU, hA, hUA⟩ := measurable_attained_update
  let D := fun ω => (K ω, f ω)
  have hD : Measurable D := hmK.prodMk hmf
  have hDlaw : P.map D = (P.map K).prod (P.map f) :=
    hindKF.map_prod_eq_prod_map_map hmK.aemeasurable hmf.aemeasurable
  have hu : ∀ᵐ ω ∂P, U (D ω) = g ω ∧ U (D ω) 0 = 0 ∧ ∀ x,
      IsAttainedMax (fun y => (D ω).2 y + (D ω).1 (y, x)) (U (D ω) x + A (D ω)) := by
    filter_upwards [hupdate] with ω hw
    let a := slopeHeight e (h ω) (1, 0)
    have hg₀ : g ω 0 = 0 := by simp [g, limitShape, limitHeightSlice]
    have hgmax (x : Plane) : IsAttainedMax (fun y => f ω y + K ω (y, x)) (g ω x + a) := by
      have heq : g ω x + a = slopeHeight e (h ω) (1, x) := by simp [g, a, limitShape, limitHeightSlice]
      rw [heq]
      exact hw x
    obtain ⟨hUg, hAa⟩ := hUA _ _ _ a hg₀ hgmax
    change U (D ω) = g ω at hUg
    change A (D ω) = a at hAa
    exact ⟨hUg, hUg ▸ hg₀, fun x => by rw [hUg, hAa]; exact hgmax x⟩
  change IsLimitInvariantLaw (P.map K) _ (P.map f)
  refine ⟨inferInstance, ha.mono (fun v hv => ⟨hv.1, Foundations.heightGrowthConversions.2 _ hv.2⟩),
    U, hU, ?_, ?_⟩
  · rw [← hDlaw]
    exact ae_attained_update_map P D hD U hU A hA (hu.mono fun _ hw => hw.2)
  · have heq : U ∘ D =ᵐ[P] g := hu.mono fun _ hw => hw.1
    rw [← hDlaw, Measure.map_map hU hD, Measure.map_congr heq, hlaw]

/-- Corollary 11.17, with the moving-height, reconstruction, moment and limit hypotheses. -/
public theorem strong_limit_attracts_every_slope_holds_of
    (h1 : strong_limit_attracts_moving_heights.Stmt)
    (h2 : strong_limit_height_reconstruction.Stmt)
    (h3 : strong_limit_rescale_and_moments.Stmt)
    (h4 : strong_limit_exists_and_fixed_time_properties.Stmt)
    (h5 : strong_limit_max_composition_all_times.Stmt) :
    strong_limit_attracts_every_slope.Stmt := by
  intro η Cw hCw Ω _ P _ Z hz e
  have hmZ : Measurable Z := hz.choose_spec.2.1
  obtain ⟨δ, cStar, G, hG⟩ :=
    KPZ.uniformGrowthBounds_of_statements sizeGrows growthUpperBound η Cw hCw
  have fixed := (h4 η Cw hCw).2 Ω P Z hz
  have hlaw := fixed.2.2.2.2.2.2 e
  obtain ⟨F, hF, hrec⟩ := h2
  let L' := fun ω => shearLandscape e (Z ω).1
  let W := fun ω => (L' ω, F (L' ω))
  have hs : Measurable (shearLandscape e) := by unfold shearLandscape; fun_prop
  have hmL' : Measurable L' := hs.comp hmZ.fst
  have hmW : Measurable W := hmL'.prodMk (hF.comp hmL')
  have hlawW : P.map W = P.map Z := by
    let graph := fun l => (l, F l)
    have hgraph : Measurable graph := measurable_id.prodMk hF
    change P.map (graph ∘ L') = P.map Z
    rw [← Measure.map_map hgraph hmL', show P.map L' = P.map (fun ω => (Z ω).1) from hlaw,
      Measure.map_map hgraph hmZ.fst]
    exact Measure.map_congr ((hrec η Cw hCw Ω P Z hz).1.mono fun ω hw => Prod.ext rfl hw)
  have hw := strongLimit_of_law hz hmW hlawW
  have hflat : ∀ᵐ ω ∂P, IsFlatLimit (L' ω) (W ω).2 := (hrec η Cw hCw Ω P W hw).2
  have hup : ∀ᵐ ω ∂P, ∀ s t : ℝ, ∀ hst : s < t,
      HasHeightUpdateAt (Z ω).1 (slopeHeight e (W ω).2) s t hst :=
    (h5 η Cw hCw Ω P W hw).mono fun ω hw' s t hst =>
      slope_update e (Z ω).1 (W ω).2 hst (hw'.2 s t hst)
  have hat := slope_attraction hCw hG h1 P (fun ω => (Z ω).1) (fun ω => (W ω).2) e hw
  refine ⟨hlaw, (fun ω => (W ω).2), hmW.snd, hflat, hup.and hat, ?_, ?_⟩
  · obtain ⟨_, _, Cm, _, _, hmoment⟩ := h3 η Cw δ cStar G hCw hG
    have hweight : ∀ᵐ ω ∂P, weightedHeight (limitHeightSlice (W ω).2 0) < ⊤ := by
      have hb := (hmoment Ω P W hw).2.2.2.2.2 1 le_rfl
      simp only [ENNReal.rpow_one] at hb
      exact ae_lt_top (KPZ.measurable_weightedHeight.comp ((measurable_limitHeightSlice 0).comp
        hmW.snd))
        (hb.trans_lt ENNReal.ofReal_lt_top).ne
    obtain ⟨hzero, _, _, _, hind, htrans, _⟩ := (h4 η Cw hCw).2 Ω P W hw
    exact slope_invariant P _ _ e hmZ.fst hmW.snd hzero hweight
      (hup.mono fun _ hu => hu 0 1 zero_lt_one) (hind 0) (htrans 1 e)
  · intro ν hν
    let : IsProbabilityMeasure ν := hν.1
    let V := fun ω => ((Z ω).1, slopeHeight e (W ω).2)
    have hms : Measurable (slopeHeight e) := by unfold slopeHeight; fun_prop
    have hmV : Measurable V := hmZ.fst.prodMk (hms.comp hmW.snd)
    exact eq_law_of_integer_updates_from_past P V hmV e hat ν
      (hν.2.1.mono fun _ h => h.2)
      (Foundations.invariantMaxUpdateIteration Ω P Z hmZ
        ((h5 η Cw hCw Ω P Z hz).mono fun _ h => h.1)
        fixed.2.2.2.1 fixed.2.2.2.2.2.1 _ ν hν)

end KPZ
