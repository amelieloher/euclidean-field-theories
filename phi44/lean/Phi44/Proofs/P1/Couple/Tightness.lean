module

public import Phi44.Defs.P1.GaussianCoupling
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Tightness for the joint field laws

The compact-box argument in Step 4 of Theorem C (paper, line 3354)
uses only bounds on one-coordinate absolute first moments.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

private theorem abs_coord_tail {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : Measurable f) {C ε : ℝ≥0} (hε : 0 < ε)
    (hbound : (∫⁻ z, ENNReal.ofReal |f z| ∂μ) ≤ C) :
    μ {z | (((C + 1) / ε : ℝ≥0) : ℝ) < |f z|} ≤ ε := by
  let r : ℝ≥0 := (C + 1) / ε
  have hr : r ≠ 0 := (div_pos (by positivity) hε).ne'
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.mpr hr) ENNReal.coe_ne_top).1
  calc
    (r : ℝ≥0∞) * μ {z | (r : ℝ) < |f z|} ≤
        (r : ℝ≥0∞) * μ {z | (r : ℝ≥0∞) ≤ ENNReal.ofReal |f z|} := by
      gcongr
      exact fun hz => (ENNReal.ofReal_coe_nnreal (p := r)).symm.trans_le
        (ENNReal.ofReal_le_ofReal hz.le)
    _ ≤ C := (mul_meas_ge_le_lintegral (continuous_abs.measurable.comp hf).ennreal_ofReal r).trans hbound
    _ ≤ (r : ℝ≥0∞) * ε := by
      rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, show r * ε = C + 1 from
        div_mul_cancel₀ _ hε.ne']
      exact le_add_of_nonneg_right zero_le_one

private theorem fieldLaws_tight (S : Set (Measure Field)) (C : Site → ℝ≥0)
    (hS : ∀ μ ∈ S, ∀ x : Site, (∫⁻ φ, ENNReal.ofReal |φ x| ∂μ) ≤ C x) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' Site
  let r (x : Site) : ℝ≥0 := (C x + 1) / δ x
  let K : Set Field := Set.univ.pi fun x => Set.Icc (-(r x : ℝ)) (r x : ℝ)
  refine ⟨K, isCompact_univ_pi fun _ => isCompact_Icc, fun μ hμ => ?_⟩
  have hK : Kᶜ = ⋃ x, {φ : Field | (r x : ℝ) < |φ x|} := by
    ext φ
    simp only [K, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc,
      Set.mem_iUnion, Set.mem_ofPred_eq, not_forall]
    simp_rw [← abs_le, not_le]
  rw [hK]
  exact ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun x =>
    abs_coord_tail μ (measurable_pi_apply x) (hδ x) (hS μ hμ x))).trans hsum.le

/-- Uniform coordinate moment bounds give a weakly convergent subsequence of triple laws.
Each coordinate can have its own bound. -/
public theorem fieldTriple_subsequence (P : ℕ → ProbabilityMeasure (Field × Field × Field))
    (C₁ C₂ C₃ : Site → ℝ≥0)
    (h₁ : ∀ n x, (∫⁻ t, ENNReal.ofReal |t.1 x| ∂(P n).toMeasure) ≤ C₁ x)
    (h₂ : ∀ n x, (∫⁻ t, ENNReal.ofReal |t.2.1 x| ∂(P n).toMeasure) ≤ C₂ x)
    (h₃ : ∀ n x, (∫⁻ t, ENNReal.ofReal |t.2.2 x| ∂(P n).toMeasure) ≤ C₃ x) :
    ∃ (Q : ProbabilityMeasure (Field × Field × Field)) (s : ℕ → ℕ),
      StrictMono s ∧ Tendsto (P ∘ s) atTop (𝓝 Q) := by
  have hm (x : Site) : Measurable (fun φ : Field => ENNReal.ofReal |φ x|) := by
    exact (continuous_abs.measurable.comp
      (measurable_pi_apply x : Measurable (fun φ : Field => φ x))).ennreal_ofReal
  let S := (fun μ : ProbabilityMeasure (Field × Field × Field) => μ.toMeasure) '' Set.range P
  have hS : IsTightMeasureSet S := by
    apply IsTightMeasureSet.prodMk
    · apply fieldLaws_tight _ C₁
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩ x
      rw [Measure.fst, lintegral_map (hm x) measurable_fst]
      exact h₁ n x
    · apply IsTightMeasureSet.prodMk
      · apply fieldLaws_tight _ C₂
        rintro _ ⟨_, ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩, rfl⟩ x
        rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_snd,
          lintegral_map (hm x)
            (measurable_fst.comp measurable_snd)]
        exact h₂ n x
      · apply fieldLaws_tight _ C₃
        rintro _ ⟨_, ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩, rfl⟩ x
        rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd,
          lintegral_map (hm x)
            (measurable_snd.comp measurable_snd)]
        exact h₃ n x
  have hcompact : IsCompact (closure (Set.range P)) :=
    isCompact_closure_of_isTightMeasureSet hS
  have hmem : ∀ n, P n ∈ closure (Set.range P) :=
    fun n => subset_closure (Set.mem_range_self n)
  obtain ⟨Q, _, s, hs, hQ⟩ := hcompact.isSeqCompact hmem
  exact ⟨Q, s, hs, hQ⟩

private theorem continuous_shiftTriple (y : Site) : Continuous (shiftTriple y) := by
  have hshift : Continuous (shiftField y) :=
    continuous_pi fun x => continuous_apply (x + y)
  exact (hshift.comp continuous_fst).prodMk
    ((hshift.comp (continuous_fst.comp continuous_snd)).prodMk
      (hshift.comp (continuous_snd.comp continuous_snd)))

/-- Weak limits of simultaneous shift-invariant laws are shift invariant. -/
public theorem fieldTriple_shiftInvariant_of_tendsto
    {P : ℕ → ProbabilityMeasure (Field × Field × Field)}
    {Q : ProbabilityMeasure (Field × Field × Field)}
    (hQ : Tendsto P atTop (𝓝 Q)) (hP : ∀ n, IsShiftInvariant (P n).toMeasure) :
    IsShiftInvariant Q.toMeasure := by
  intro y
  let f := shiftTriple y
  let hf : Continuous f := continuous_shiftTriple y
  let push (μ : ProbabilityMeasure (Field × Field × Field)) := μ.map f
  have hpush : Continuous push := ProbabilityMeasure.continuous_map hf
  have hp : push ∘ P = P := by
    funext n
    exact Subtype.ext (hP n y)
  have ht := hpush.continuousAt.tendsto.comp hQ
  change Tendsto (push ∘ P) atTop (𝓝 (push Q)) at ht
  rw [hp] at ht
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht hQ)

/-- Local convergence identifies the marginal of a weak limit. It suffices to
compare bounded continuous tests on the finite coordinate restrictions. -/
public theorem fieldLaw_eq_of_local_moments
    {P : ℕ → ProbabilityMeasure Field} {Q : ProbabilityMeasure Field}
    {μ : Measure Field} [IsProbabilityMeasure μ]
    (hQ : Tendsto P atTop (𝓝 Q))
    (hμ : ConvergesLocallyWithMoments (fun n => (P n).toMeasure) μ) :
    Q.toMeasure = μ := by
  let laws := fun s : Finset Site => μ.map (restrictTo s)
  have hc (s : Finset Site) : Continuous (restrictTo s) :=
    continuous_pi fun x => continuous_apply (x : Site)
  have hfinite (s : Finset Site) : IsFiniteMeasure (laws s) := by
    change IsFiniteMeasure (μ.map (restrictTo s))
    infer_instance
  have hmarg (s : Finset Site) : Q.toMeasure.map (restrictTo s) = laws s := by
    have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q hQ (hc s)
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
    have hb : PolyBounded (fun x => f x) := by
      refine ⟨‖f‖, 0, fun x => ?_⟩
      simpa only [pow_zero, mul_one, ← Real.norm_eq_abs] using f.norm_coe_le_norm x
    have hlocal := (hμ s f f.continuous hb).2.2
    simp only [ProbabilityMeasure.toMeasure_map,
      integral_map (hc s).aemeasurable f.continuous.measurable.aestronglyMeasurable] at htest
    rw [show laws s = μ.map (restrictTo s) by rfl]
    rw [integral_map (hc s).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map (hc s).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    exact tendsto_nhds_unique htest hlocal
  have h₁ : IsProjectiveLimit Q.toMeasure laws := hmarg
  have h₂ : IsProjectiveLimit μ laws := fun _ => rfl
  exact h₁.unique h₂

private theorem continuous_finsuppPairing (v : Site →₀ ℝ) :
    Continuous (finsuppPairing v) := by
  unfold finsuppPairing Finsupp.sum
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x)

/-- A weak limit of centred Gaussian field laws with pointwise convergent
covariances is centred Gaussian with the limiting covariance. -/
public theorem centeredGaussianField_of_tendsto
    {P : ℕ → ProbabilityMeasure Field} {Q : ProbabilityMeasure Field}
    {K : ℕ → Site → Site → ℝ} {Klim : Site → Site → ℝ}
    (hP : ∀ n, IsCenteredGaussianField (P n).toMeasure (K n))
    (hQ : Tendsto P atTop (𝓝 Q))
    (hK : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (Klim x y))) :
    IsCenteredGaussianField Q.toMeasure Klim := by
  refine ⟨inferInstance, fun x y => ?_, fun v => ?_⟩
  · have heq : (fun n => K n x y) = (fun n => K n y x) :=
      funext fun n => (hP n).2.1 x y
    exact tendsto_nhds_unique (heq ▸ hK x y) (hK y x)
  · have hquad : Tendsto (fun n => gaussianQuadratic (K n) v) atTop
        (𝓝 (gaussianQuadratic Klim v)) := by
      unfold gaussianQuadratic Finsupp.sum
      refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ?_
      exact (hK x y).const_mul _
    refine ⟨ge_of_tendsto hquad (.of_forall fun n => ((hP n).2.2 v).1), ?_⟩
    let pair := finsuppPairing v
    have hlaw : Tendsto (fun n => (P n).map pair) atTop (𝓝 (Q.map pair)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q hQ
        (continuous_finsuppPairing v)
    apply Measure.ext_of_charFun
    funext t
    have hchar := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hlaw) t
    simp only [ProbabilityMeasure.toMeasure_map, pair] at hchar
    simp_rw [fun n => ((hP n).2.2 v).2, charFun_gaussianReal] at hchar
    apply tendsto_nhds_unique hchar
    rw [charFun_gaussianReal]
    have hvar :
        Tendsto (fun n => ((Real.toNNReal (gaussianQuadratic (K n) v) : ℝ) : ℂ))
          atTop (𝓝 ((Real.toNNReal (gaussianQuadratic Klim v) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((NNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt.tendsto.comp hquad)
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Function.comp_def] using
      (Complex.continuous_exp.continuousAt.tendsto.comp
        (((hvar.mul_const ((t : ℂ) ^ 2)).div_const (2 : ℂ)).neg))

/-- A weak limit inherits an upper bound on the squared pairing cost through
the liminf of the costs. No fourth moment bound is needed for this inequality. -/
public theorem coupling_pairing_cost_le_liminf
    {P : ℕ → ProbabilityMeasure (Field × Field × Field)}
    {Q : ProbabilityMeasure (Field × Field × Field)}
    (hQ : Tendsto P atTop (𝓝 Q)) {f : Field × Field × Field → Field}
    (hf : Continuous f) (v : Site →₀ ℝ) :
    (∫⁻ t, ENNReal.ofReal (finsuppPairing v (f t) ^ 2) ∂Q.toMeasure) ≤
      atTop.liminf (fun n =>
        ∫⁻ t, ENNReal.ofReal (finsuppPairing v (f t) ^ 2) ∂(P n).toMeasure) :=
  lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (((continuous_finsuppPairing v).comp hf).pow 2) (fun _ => sq_nonneg _)
    (fun _ hu => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ hu)

end Phi44.Proofs
