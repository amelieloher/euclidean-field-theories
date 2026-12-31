module

public import SigmaModel.Proofs.Grad.HistoryCoupling.Undo
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools
public import SigmaModel.Statements.Hist.Law
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# The variance after undoing the history, P2:L5000–5009, L5508–5511
Target: `TiltGrowthVariance`.

A spin of the fine field moves under the reverse history only on the event that a word covers its
block. So a bounded Lipschitz test has, after undoing, at most twice its variance under the
residual law plus a multiple of the history moment.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.TiltGrowthVariance

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
/-- The mean displacement of one fine spin under the history, at one supported input. -/
theorem lintegral_moved_le (hd : RuleProperties d C P c₀ cPath) (r : State X Y n) (x : X)
    [IsProbabilityMeasure (d.π ∅ r)] (hae : ∀ᵐ γ ∂d.π ∅ r, d.active ∅ r γ) {ε : ℝ}
    (hm : d.moment ∅ r (d.block x) 1 ≤ ε)
    (hmeas : Measurable fun γ : d.Collection => ((Collection.undo γ r).1 x : Amb n)) :
    ∫⁻ γ, ENNReal.ofReal ‖((Collection.undo γ r).1 x : Amb n) - (r.1 x : Amb n)‖ ∂d.π ∅ r ≤
      ENNReal.ofReal (2 * ε) := by
  classical
  set S : Set d.Collection := {γ | (Collection.undo γ r).1 x ≠ r.1 x} with hS
  have hSm : MeasurableSet S := by
    have h : S = (fun γ : d.Collection => ((Collection.undo γ r).1 x : Amb n)) ⁻¹'
        {(r.1 x : Amb n)}ᶜ := by
      ext γ
      simp only [hS, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff, ne_eq]
      rw [Subtype.coe_inj]
    rw [h]
    exact hmeas (measurableSet_singleton _).compl
  have hnorm (v : Sph n) : ‖(v : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hbound : ∀ γ : d.Collection,
      ENNReal.ofReal ‖((Collection.undo γ r).1 x : Amb n) - (r.1 x : Amb n)‖ ≤
        S.indicator (fun _ => (2 : ℝ≥0∞)) γ := by
    intro γ
    by_cases h : γ ∈ S
    · rw [Set.indicator_of_mem h]
      refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
      rw [hnorm, hnorm]
      norm_num
    · rw [Set.indicator_of_notMem h]
      have h' : (Collection.undo γ r).1 x = r.1 x := not_not.mp h
      rw [h', sub_self, norm_zero, ENNReal.ofReal_zero]
  refine (lintegral_mono hbound).trans ?_
  rw [lintegral_indicator_const hSm, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact mul_le_mul_right ((GradHistoryCoupling.measure_moved_le hd r hae x).trans
    (ENNReal.ofReal_le_ofReal hm)) _

omit [DecidableEq X] [DecidableEq Y] in
/-- The second moment of a test about any point after undoing the history, at one input. -/
theorem lintegral_fibre_le (hd : RuleProperties d C P c₀ cPath) (r : State X Y n)
    [IsProbabilityMeasure (d.π ∅ r)] (hae : ∀ᵐ γ ∂d.π ∅ r, d.active ∅ r γ) {ε : ℝ}
    (hε : 0 ≤ ε) (hm : ∀ x, d.moment ∅ r (d.block x) 1 ≤ ε)
    (hmeas : ∀ x, Measurable fun γ : d.Collection => ((Collection.undo γ r).1 x : Amb n))
    (F : Config X n → ℝ) (a B Λ : ℝ) (hB : 0 ≤ B) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x)
    (hΛ : ∑ x, c x ≤ Λ) (hFr : |F r.1| ≤ B)
    (hae' : ∀ᵐ γ ∂d.π ∅ r, |F (Collection.undo γ r).1| ≤ B ∧
      |F (Collection.undo γ r).1 - F r.1| ≤
        ∑ x, c x * ‖((Collection.undo γ r).1 x : Amb n) - (r.1 x : Amb n)‖) :
    ∫⁻ γ, ENNReal.ofReal ((F (Collection.undo γ r).1 - a) ^ 2) ∂d.π ∅ r ≤
      ENNReal.ofReal (8 * B * Λ * ε + 2 * (F r.1 - a) ^ 2) := by
  have hΛ0 : 0 ≤ Λ := (Finset.sum_nonneg fun x _ => hc x).trans hΛ
  set δ : X → d.Collection → ℝ := fun x γ =>
    ‖((Collection.undo γ r).1 x : Amb n) - (r.1 x : Amb n)‖ with hδ
  have hδm : ∀ x, Measurable fun γ => ENNReal.ofReal (δ x γ) := fun x =>
    ((hmeas x).sub_const _).norm.ennreal_ofReal
  have hpt : ∀ᵐ γ ∂d.π ∅ r, ENNReal.ofReal ((F (Collection.undo γ r).1 - a) ^ 2) ≤
      (∑ x, ENNReal.ofReal (4 * B * c x) * ENNReal.ofReal (δ x γ)) +
        ENNReal.ofReal (2 * (F r.1 - a) ^ 2) := by
    filter_upwards [hae'] with γ hγ
    obtain ⟨h1, h2⟩ := hγ
    have h4B : ∀ x, 0 ≤ 4 * B * c x := fun x => mul_nonneg (mul_nonneg (by norm_num) hB) (hc x)
    simp only [← ENNReal.ofReal_mul (h4B _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (h4B x) (norm_nonneg _),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun x _ => mul_nonneg (h4B x) (norm_nonneg _))
        (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set u := F (Collection.undo γ r).1
    set v := F r.1
    have h3 : |u - v| ≤ 2 * B := by
      refine (abs_sub _ _).trans ?_
      linarith
    have h4 : (u - v) ^ 2 ≤ 2 * B * ∑ x, c x * δ x γ := by
      rw [← sq_abs, sq]
      exact mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
    have h5 : ∑ x, 4 * B * c x * δ x γ = 4 * B * ∑ x, c x * δ x γ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h5]
    nlinarith [sq_nonneg ((u - v) - (v - a))]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun x _ => (hδm x).const_mul _,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ le_rfl
  have h6 : ∀ x, ∫⁻ γ, ENNReal.ofReal (4 * B * c x) * ENNReal.ofReal (δ x γ) ∂d.π ∅ r ≤
      ENNReal.ofReal (4 * B * c x * (2 * ε)) := by
    intro x
    have h4B : 0 ≤ 4 * B * c x := mul_nonneg (mul_nonneg (by norm_num) hB) (hc x)
    rw [lintegral_const_mul _ (hδm x), ENNReal.ofReal_mul h4B]
    exact mul_le_mul_right (lintegral_moved_le hd r x hae (hm x) (hmeas x)) _
  refine (Finset.sum_le_sum fun x _ => h6 x).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) (hc x)) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  calc 4 * B * (∑ x, c x) * (2 * ε) ≤ 4 * B * Λ * (2 * ε) := by gcongr
    _ = 8 * B * Λ * ε := by ring

/-- The variance of a bounded Lipschitz test after the reverse step. -/
theorem variance_step_le (hN : HistoryNormalisation.Stmt) (hn : 3 ≤ n) (hR : 3 ≤ R)
    (hd : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P)
    (V : Config Y n) (ν : Measure (Config X n)) [IsProbabilityMeasure ν]
    {A S : Set (Config X n)} (hA : MeasurableSet A) (hνA : ∀ᵐ q ∂ν, q ∈ A)
    (hchart : ∀ q ∈ A, (q, V) ∈ d.chart) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : ∀ q ∈ A, ∀ x, d.moment ∅ (q, V) (d.block x) 1 ≤ ε)
    (hS : ∀ᵐ v ∂(ν.bind fun q => (d.weights ∅).joint (q, V)).map
        (fun z => (d.weights ∅).undo z.1 z.2), v ∈ S)
    (F : Config X n → ℝ) (hF : Measurable F) (B Λ E : ℝ) (hB : 0 ≤ B) (c : X → ℝ)
    (hc : ∀ x, 0 ≤ c x) (hΛ : ∑ x, c x ≤ Λ) (hFA : ∀ q ∈ A, |F q| ≤ B)
    (hFS : ∀ v ∈ S, |F v| ≤ B)
    (hLip : ∀ q ∈ A, ∀ v ∈ S, |F v - F q| ≤ ∑ x, c x * ‖(v x : Amb n) - (q x : Amb n)‖)
    (hE : ∫ q, (F q - ∫ q', F q' ∂ν) ^ 2 ∂ν ≤ E) :
    variance F ((ν.bind fun q => (d.weights ∅).joint (q, V)).map
        fun z => (d.weights ∅).undo z.1 z.2) ≤ 8 * B * Λ * ε + 2 * E := by
  classical
  have hnormal := hN n hn C P c₀ cPath hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2
    R hR X Y J d hd hsm ∅ MeasurableSet.empty
  obtain ⟨hfin, -, hw, hu, -, hfib⟩ := hnormal
  have : SFinite (d.weights ∅).reference := by
    have := hfin
    infer_instance
  have hu' : Measurable fun z : State X Y n × d.Collection => (d.weights ∅).undo z.1 z.2 := hu
  have hA' : A.Nonempty := by
    obtain ⟨q, hq⟩ := hνA.exists
    exact ⟨q, hq⟩
  obtain ⟨q₀, hq₀⟩ := hA'
  have hjm : Measurable fun q : Config X n => (d.weights ∅).joint (q, V) :=
    (HistoryObservationKernel.measurable_joint (d.weights ∅) hw).comp measurable_prodMk_right
  let K : Kernel (Config X n) (State X Y n × d.Collection) :=
    Kernel.piecewise hA ⟨_, hjm⟩ (Kernel.const _ ((d.weights ∅).joint (q₀, V)))
  have hK (q : Config X n) (hq : q ∈ A) : K q = (d.weights ∅).joint (q, V) := by
    simp only [K, Kernel.piecewise_apply, ite_eq_left hq]
    rfl
  have hjoint (q : Config X n) :
      (d.weights ∅).joint (q, V) = (d.π ∅ (q, V)).map fun γ => ((q, V), γ) := rfl
  have hprob (q : Config X n) (hq : q ∈ A) : IsProbabilityMeasure (d.π ∅ (q, V)) :=
    (hfib (q, V) (hchart q hq)).2.2.1
  have : IsMarkovKernel K := by
    refine ⟨fun q => ?_⟩
    have key (p : Config X n) (hp : p ∈ A) :
        IsProbabilityMeasure ((d.weights ∅).joint (p, V)) := by
      have := hprob p hp
      rw [hjoint]
      exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 this
    by_cases hq : q ∈ A
    · rw [hK q hq]
      exact key q hq
    · have h : K q = (d.weights ∅).joint (q₀, V) := by
        simp only [K, Kernel.piecewise_apply, ite_eq_right hq, Kernel.const_apply]
      rw [h]
      exact key q₀ hq₀
  have hbind : (ν.bind fun q => (d.weights ∅).joint (q, V)) = ν.bind K :=
    Measure.bind_congr_right (hνA.mono fun q hq => (hK q hq).symm)
  rw [hbind] at hS ⊢
  set μ := (ν.bind K).map fun z => (d.weights ∅).undo z.1 z.2 with hμ
  have hmarkov : IsProbabilityMeasure (ν.bind K) := by
    have hcomp : (K ∘ₖ Kernel.const Unit ν) () = ν.bind K := by
      rw [Kernel.comp_apply, Kernel.const_apply]
    rw [← hcomp]
    infer_instance
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hu'.aemeasurable).2 hmarkov
  -- the undone field lies in the set, in almost every fibre
  have hSfib : ∀ᵐ q ∂ν, ∀ᵐ z ∂K q, (d.weights ∅).undo z.1 z.2 ∈ S := by
    obtain ⟨T, hsub, hT, hT0⟩ := exists_measurable_superset_of_null (ae_iff.mp hS)
    rw [hμ, Measure.map_apply hu' hT, Measure.bind_apply (hu' hT) K.measurable.aemeasurable,
      lintegral_eq_zero_iff (K.measurable_coe (hu' hT))] at hT0
    filter_upwards [hT0] with q hq
    have h0 : K q ((fun z => (d.weights ∅).undo z.1 z.2) ⁻¹' T) = 0 := hq
    rw [ae_iff]
    exact measure_mono_null (fun z hz => hsub hz) h0
  set a : ℝ := ∫ q, F q ∂ν with ha
  have hi : Integrable (fun q => (F q - a) ^ 2) ν := by
    refine Integrable.of_bound ((hF.sub_const a).pow_const 2).aestronglyMeasurable
      ((B + |a|) ^ 2) (hνA.mono fun q hq => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hFA q hq])) 2
  have hΛ0 : 0 ≤ Λ := (Finset.sum_nonneg fun x _ => hc x).trans hΛ
  have hE0 : 0 ≤ E := (integral_nonneg fun _ => sq_nonneg _).trans hE
  have hmain : ∫⁻ v, ENNReal.ofReal ((F v - a) ^ 2) ∂μ ≤
      ENNReal.ofReal (8 * B * Λ * ε + 2 * E) := by
    have hm2 : Measurable fun v : Config X n => ENNReal.ofReal ((F v - a) ^ 2) :=
      ((hF.sub_const a).pow_const 2).ennreal_ofReal
    have hm3 : Measurable fun z : State X Y n × d.Collection =>
        ENNReal.ofReal ((F ((d.weights ∅).undo z.1 z.2) - a) ^ 2) := hm2.comp hu'
    rw [hμ, lintegral_map hm2 hu',
      Measure.lintegral_bind K.measurable.aemeasurable hm3.aemeasurable]
    have hfibre : ∀ᵐ q ∂ν, ∫⁻ z, ENNReal.ofReal ((F ((d.weights ∅).undo z.1 z.2) - a) ^ 2) ∂K q ≤
        ENNReal.ofReal (8 * B * Λ * ε + 2 * (F q - a) ^ 2) := by
      filter_upwards [hνA, hSfib] with q hq hqS
      have := hprob q hq
      have hmz : Measurable fun z : State X Y n × d.Collection =>
          ENNReal.ofReal ((F ((d.weights ∅).undo z.1 z.2) - a) ^ 2) := hm2.comp hu'
      rw [hK q hq, hjoint, lintegral_map hmz measurable_prodMk_left]
      rw [hK q hq, hjoint] at hqS
      have hqS' : ∀ᵐ γ ∂d.π ∅ (q, V), (Collection.undo γ (q, V)).1 ∈ S :=
        ae_of_ae_map measurable_prodMk_left.aemeasurable hqS
      have hmx : ∀ x, Measurable fun γ : d.Collection =>
          ((Collection.undo γ (q, V)).1 x : Amb n) := fun x =>
        (measurable_subtype_coe.comp ((measurable_pi_apply x).comp hu')).comp
          (measurable_prodMk_left (x := ((q, V) : State X Y n)))
      exact lintegral_fibre_le hd (q, V) (hfib (q, V) (hchart q hq)).2.2.2 hε (hm q hq) hmx F a
        B Λ hB c hc hΛ (hFA q hq) (hqS'.mono fun γ hγ => ⟨hFS _ hγ, hLip q hq _ hγ⟩)
    refine (lintegral_mono_ae hfibre).trans ?_
    have hi2 : Integrable (fun q => 8 * B * Λ * ε + 2 * (F q - a) ^ 2) ν :=
      (integrable_const _).add (hi.const_mul 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hi2
      (ae_of_all _ fun q => add_nonneg (by positivity) (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add (integrable_const _) (hi.const_mul 2), integral_const, probReal_univ,
      one_smul, integral_const_mul]
    linarith
  have hsm2 : AEStronglyMeasurable (fun v => (F v - a) ^ 2) μ :=
    ((hF.sub_const a).pow_const 2).aestronglyMeasurable
  have hle : ∫ v, (F v - a) ^ 2 ∂μ ≤ 8 * B * Λ * ε + 2 * E := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hsm2]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (by positivity) (by positivity)) hmain
  have h1 := variance_le_expectation_sq (X := fun v => F v - a) (μ := μ)
    (hF.sub_const a).aestronglyMeasurable
  rw [variance_sub_const hF.aestronglyMeasurable] at h1
  exact h1.trans hle

end SigmaModel.TiltGrowthVariance
