module

import KPZ.Proofs.Sec06.Covariance.Samples
public import KPZ.Statements.Sec06.Functions
public import KPZ.Statements.Sec06.ObservationExpansion
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.HeightChange
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec05.Energy.Stationary
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Sec05.Interval.Constants
import KPZ.Proofs.Sec06.Analysis.Pointwise
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Pi

/-! Lemma 6.8, functions of sampled positions. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace KPZ

private theorem productTest {l : ℝ≥0∞} {N : ℕ} (f : Fin N → Plane → ℝ)
    (hf : ∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ 1) :
    let F := fun X : Fin N → Plane => ∏ i, f i (X i)
    Measurable F ∧ IsPeriodicTest l F ∧ ∀ X, |F X| ≤ 1 := by
  refine ⟨Finset.measurable_prod _ fun i _ => (hf i).1.comp (measurable_pi_apply i), ?_, ?_⟩
  · intro β hβ X
    exact Finset.prod_congr rfl fun i _ => (hf i).2.1 (β i) (hβ i) (X i)
  · intro X
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => (hf i).2.2 (X i)

private def repeatedShape (N : ℕ) (g : Fin 4) : ObservationShape :=
  ⟨if g = 0 then N else 0, if g = 1 then N else 0,
    if g = 2 then N else 0, if g = 3 then N else 0, 0, 0⟩

private theorem repeatedShape_positions (N : ℕ) (g : Fin 4) :
    (repeatedShape N g).positions = N := by
  fin_cases g <;> simp [repeatedShape, ObservationShape.positions]

private theorem repeatedShape_group (N : ℕ) (g : Fin 4) (i : Fin (repeatedShape N g).positions) :
    (repeatedShape N g).group i = g := by
  have hi := i.isLt
  have hiN : i.val < N := hi.trans_le (repeatedShape_positions N g).le
  fin_cases g <;> simp [ObservationShape.group, repeatedShape, hiN]

private theorem freeLaw_probability {T : ℝ} (hT : 0 ≤ T) (g : Fin 4) :
    IsProbabilityMeasure (observationFreeLaw T g) := by
  let s := if g = 0 then 1 + T else 1
  have hs : 0 < s := by dsimp [s]; split <;> linarith
  constructor
  change (volume.withDensity fun x => ENNReal.ofReal (heatKernel s x)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : Integrable (heatKernel s) volume :=
    (Foundations.HeightHeat.kernel_integrable hs (0 : Plane)).congr (ae_of_all _ fun x => by
      simp only [heatKernel, zero_sub, norm_neg])
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => (Foundations.HeightHeat.kernel_pos hs x).le)]
  have he := Foundations.HeightHeat.kernel_mass hs (0 : Plane)
  simp only [zero_sub, heatKernel, norm_neg] at he
  simp only [heatKernel, he, ENNReal.ofReal_one]

private theorem integral_sub_one_div {M : Measure Plane} [IsProbabilityMeasure M]
    {f : Plane → ℝ} (hf : Measurable f) {U : ℝ}
    (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) U) :
    (∫ x, (f x - 1) / U ∂M) = ((∫ x, f x ∂M) - 1) / U := by
  have hi := Integrable.of_bound (μ := M) hf.aestronglyMeasurable U
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
  rw [integral_div, integral_sub hi (integrable_const _)]
  simp

private theorem signedRemainder {N J : ℕ} {u C : ℝ} (hu : 0 ≤ u) (hC : 0 ≤ C)
    (ν : SignedMeasure (Fin N → Plane)) (A : ℕ → SignedMeasure (Fin N → Plane))
    (h : ExpansionError (weightedVariation 1) J C u ν A)
    {F : (Fin N → Plane) → ℝ} (hF : Measurable F) (hb : ∀ X, |F X| ≤ 1)
    (hzero : ∀ j ≤ J, integrateSigned (A j) F = 0) :
    |integrateSigned ν F| ≤ C * u ^ (J + 1) := by
  have hi (σ : SignedMeasure (Fin N → Plane)) : σ.Integrable F := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact Integrable.of_bound hF.aestronglyMeasurable 1
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))
  let R := ν - expansionPolynomial J u A
  have he : integrateSigned R F = integrateSigned ν F := by
    unfold R integrateSigned expansionPolynomial
    rw [VectorMeasure.integral_sub_vectorMeasure (hi ν) (hi _),
      VectorMeasure.integral_finsetSum_vectorMeasure (fun _ _ => hi _)]
    simp only [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [show (A j).integral F (ContinuousLinearMap.mul ℝ ℝ) = 0 from
        hzero j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), mul_zero]), sub_zero]
  have htest := VectorMeasure.enorm_integral_le_lintegral_enorm
    (μ := R) (B := ContinuousLinearMap.mul ℝ ℝ) (f := F)
  simp only [← ofReal_norm, ContinuousLinearMap.opNorm_mul, ENNReal.ofReal_one, one_mul,
    ← SignedMeasure.totalVariation_eq_variation, Real.norm_eq_abs] at htest
  rw [← he]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  exact htest.trans ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hb x)).trans h)

private theorem sampledIntegral_bounds {M : Measure Plane} [IsProbabilityMeasure M]
    {f : Plane → ℝ} (hf : Measurable f) {U : ℝ}
    (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) U) :
    (∫ x, f x ∂M) ∈ Set.Icc (0 : ℝ) U := by
  refine ⟨integral_nonneg fun x => (hb x).1, ?_⟩
  have hi := Integrable.of_bound (μ := M) hf.aestronglyMeasurable U
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
    integral_mono hi (integrable_const U) fun x => (hb x).2

private theorem sampledIntegral_aemeasurable {A : Type*} [MeasurableSpace A] {M : Measure A}
    {κ : A → Measure Plane} (hκ : Measurable κ) (hp : ∀ᵐ z ∂M, IsProbabilityMeasure (κ z))
    {f : Plane → ℝ} (hf : Measurable f) {U : ℝ} (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) U) :
    AEMeasurable (fun z => ∫ x, f x ∂κ z) M := by
  refine ⟨fun z => (∫⁻ x, ENNReal.ofReal (f x) ∂κ z).toReal,
    ((Measure.measurable_lintegral hf.ennreal_ofReal).comp hκ).ennreal_toReal, ?_⟩
  filter_upwards [hp] with z hz
  let : IsProbabilityMeasure (κ z) := hz
  have hi := Integrable.of_bound (μ := κ z) hf.aestronglyMeasurable U
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hb x).1),
    ENNReal.toReal_ofReal (integral_nonneg fun x => (hb x).1)]

private theorem centeredSample_eq {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {η : Mollifier} {d v T U : ℝ} {ξ : NoiseSpace l → Ω → ℝ}
    {z : Height × (Ω × Ω)} {N : ℕ} {g : Fin 4} {f : Plane → ℝ}
    (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) U)
    (hp : IsProbabilityMeasure (observationMaximiser η d v ξ T z g)) :
    observationSampleIntegral η d v ξ T (repeatedShape N g)
        (fun X => ∏ i, (f (X i) - 1) / U) z =
      (((∫ x, f x ∂observationMaximiser η d v ξ T z g) - 1) / U) ^ N := by
  let : IsProbabilityMeasure (observationMaximiser η d v ξ T z g) := hp
  unfold observationSampleIntegral
  simp only [repeatedShape, pow_zero, one_mul]
  change (∫ X, ∏ i, (f (X i) - 1) / U ∂Measure.pi
    (fun i => observationMaximiser η d v ξ T z ((repeatedShape N g).group i))) = _
  simp_rw [repeatedShape_group]
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin (repeatedShape N g).positions) x =>
    (f x - 1) / U)]
  simp only [integral_sub_one_div hf hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    repeatedShape_positions]

private theorem eLpNorm_nat_pow {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {M : Measure A} {F : A → E} (hF : AEStronglyMeasurable F M) {q : ℕ} (hq : q ≠ 0) :
    eLpNorm F (q : ℝ≥0∞) M ^ q = ∫⁻ z, ‖F z‖ₑ ^ q ∂M := by
  let p : ℝ≥0 := q
  have hp : p ≠ 0 := by
    change (q : ℝ≥0) ≠ 0
    exact_mod_cast hq
  rw [show (q : ℝ≥0∞) = (p : ℝ≥0∞) by simp [p], ← ENNReal.rpow_natCast,
    show (q : ℝ) = (p : ℝ) by simp [p], eLpNorm_nnreal_pow_eq_lintegral hp hF]
  simp only [p, NNReal.coe_natCast, ENNReal.rpow_natCast]

private theorem normFromMoment {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {M : Measure A} {F : A → E} (hF : AEStronglyMeasurable F M) {q : ℕ} (hq : q ≠ 0)
    {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ z, ‖F z‖ₑ ^ q ∂M) ≤ ENNReal.ofReal (B ^ q)) :
    eLpNorm F (q : ℝ≥0∞) M ≤ ENNReal.ofReal B := by
  apply (ENNReal.rpow_le_rpow_iff (show 0 < (q : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hq)).mp
  rwa [ENNReal.rpow_natCast, ENNReal.rpow_natCast, eLpNorm_nat_pow hF hq, ← ENNReal.ofReal_pow hB]

private theorem sampledDistanceMoment {A : Type*} [MeasurableSpace A] {M : Measure A}
    {m q : ℕ} (hq : q ≠ 0) {Z : A → Fin m → ℝ} (hZ : AEMeasurable Z M) {B : ℝ}
    (hi : ∀ i, (∫⁻ z, ENNReal.ofReal (|Z z i - 1| ^ (q * 2)) ∂M) ≤ ENNReal.ofReal B) :
    (∫⁻ z, ‖‖Z z - 1‖ ^ q‖ₑ ^ (2 : ℕ) ∂M) ≤ (m : ℝ≥0∞) * ENNReal.ofReal B := by
  have hpoint (z : A) : ‖Z z - 1‖ ^ (q * 2) ≤ ∑ i, |Z z i - 1| ^ (q * 2) := by
    cases isEmpty_or_nonempty (Fin m) with
    | inl he =>
      have hz : ‖Z z - 1‖ = 0 := by
        rw [show Z z - 1 = 0 from Subsingleton.elim _ _, norm_zero]
      rw [hz, zero_pow (Nat.mul_ne_zero hq (by decide))]
      exact Finset.sum_nonneg fun _ _ => by positivity
    | inr hn =>
      obtain ⟨i, hi⟩ := (IsGreatest.pi_norm (Z z - 1)).1
      change ‖Z z i - 1‖ = ‖Z z - 1‖ at hi
      rw [← hi, Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun j => |Z z j - 1| ^ (q * 2))
        (fun _ _ => by positivity) (Finset.mem_univ i)
  calc
    _ ≤ ∫⁻ z, ∑ i, ENNReal.ofReal (|Z z i - 1| ^ (q * 2)) ∂M := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← pow_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpoint z)
    _ = ∑ i, ∫⁻ z, ENNReal.ofReal (|Z z i - 1| ^ (q * 2)) ∂M := by
      apply lintegral_finsetSum'
      intro i _
      simpa only [Real.norm_eq_abs, Function.comp_def] using
        ((((measurable_pi_apply i).comp_aemeasurable hZ).sub_const 1).norm.pow_const (q * 2)).ennreal_ofReal
    _ ≤ _ := by
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
        Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hi i)

private theorem heightPowers {A : Type*} [MeasurableSpace A] {M : Measure A}
    [IsProbabilityMeasure M] {Y : A → ℝ} (hY : Measurable Y) {n r : ℕ} (hr : r ≤ n)
    {D : ℝ} (hD : 1 ≤ D)
    (h : eLpNorm Y (8 * ((n + 1 : ℕ) : ℝ≥0∞)) M ≤ ENNReal.ofReal D) :
    eLpNorm (fun z => |Y z| ^ r) 8 M ≤ ENNReal.ofReal (D ^ n) := by
  have hn : 0 ≤ D := zero_le_one.trans hD
  by_cases hr0 : r = 0
  · subst r
    simp only [pow_zero]
    rw [eLpNorm_const (1 : ℝ) (by norm_num) (NeZero.ne M)]
    rw [measure_univ, ENNReal.one_rpow, mul_one]
    simpa only [← ofReal_norm, norm_one, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (one_le_pow₀ hD (n := n))
  · have hh := eLpNorm_norm_rpow (μ := M) (p := 8) Y hY.aestronglyMeasurable
      (show 0 < (r : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hr0)
    simp only [Real.rpow_natCast, Real.norm_eq_abs, ENNReal.rpow_natCast, ENNReal.ofReal_natCast] at hh
    rw [hh, ENNReal.ofReal_pow hn]
    exact (pow_le_pow_left' ((eLpNorm_le_eLpNorm_of_exponent_le
      (f := Y) (μ := M) (by gcongr; exact_mod_cast hr.trans (Nat.le_succ n))).trans h)
      r).trans (pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr hD) hr)

private theorem holderBound {A : Type*} [MeasurableSpace A] {M : Measure A}
    {F G : A → ℝ} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hF : AEStronglyMeasurable F M) (hG : AEStronglyMeasurable G M)
    {B D : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm F p M ≤ ENNReal.ofReal B) (h' : eLpNorm G q M ≤ ENNReal.ofReal D) :
    eLpNorm (fun z => F z * G z) r M ≤ ENNReal.ofReal (B * D) := by
  rw [ENNReal.ofReal_mul hB]
  exact (eLpNorm_smul_le_mul_eLpNorm hF hG).trans (mul_le_mul' h h')

private theorem sampleNorm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {η : Mollifier} {d v T u₀ D : ℝ}
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} {n : ℕ}
    (hξ : IsRegularWhiteNoise l ξ P) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hw : WeakCoupling η u₀ d v) (hμ : IsStationaryLaw η d v l μ) (hT : 0 ≤ T)
    (hD : 1 ≤ D)
    (hY : eLpNorm (fun q : Height × Ω => valueAlong η d v ξ (1 + T) T q.1 0 q.2)
      (8 * ((n + 1 : ℕ) : ℝ≥0∞)) (μ.prod P) ≤ ENNReal.ofReal D)
    (hp : ∀ᵐ z ∂observationInputLaw μ P,
      ∀ g, IsProbabilityMeasure (observationMaximiser η d v ξ T z g))
    (a : ObservationShape) (ha : a.size ≤ n) (φ : Fin a.positions → Plane → ℝ)
    (hφ : ∀ i, Measurable (φ i) ∧ IsPeriodic l (φ i) ∧ ∀ x, |φ i x| ≤ 1)
    (hS : AEStronglyMeasurable
      (observationSampleIntegral η d v ξ T a (fun X => ∏ i, φ i (X i)))
      (observationInputLaw μ P)) :
    eLpNorm (observationSampleIntegral η d v ξ T a (fun X => ∏ i, φ i (X i)))
      4 (observationInputLaw μ P) ≤ ENNReal.ofReal (D ^ n * D ^ n) := by
  let : IsProbabilityMeasure μ := hμ.1
  let M := observationInputLaw μ P
  let : IsProbabilityMeasure M := by dsimp [M, observationInputLaw]; infer_instance
  let Y (q : Height × Ω) := valueAlong η d v ξ (1 + T) T q.1 0 q.2
  have hflow := (Foundations.flowBasic η d v l hw.d_pos hw.v_pos.le
    ((ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl) hlt Ω P ξ hξ 0 T hT).1
  have hmeas : Measurable Y := by
    let hs (s : ℝ) (h : Height) := smoothedHeight s h 0
    have hh (s : ℝ) : Measurable (hs s) :=
      Foundations.maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk
        measurable_const)
    exact ((hh (1 + T - T)).comp hflow).sub ((hh (1 + T)).comp measurable_fst)
  let π₁ := Prod.map (id : Height → Height) (Prod.fst : Ω × Ω → Ω)
  let π₂ := Prod.map (id : Height → Height) (Prod.snd : Ω × Ω → Ω)
  have hπ₁ : MeasurePreserving π₁ M (μ.prod P) := by
    refine ⟨measurable_id.prodMap measurable_fst, ?_⟩
    rw [show M = μ.prod (P.prod P) from rfl, ← Measure.map_prod_map μ (P.prod P)
      measurable_id measurable_fst, Measure.map_id, measurePreserving_fst.map_eq]
  have hπ₂ : MeasurePreserving π₂ M (μ.prod P) := by
    refine ⟨measurable_id.prodMap measurable_snd, ?_⟩
    rw [show M = μ.prod (P.prod P) from rfl, ← Measure.map_prod_map μ (P.prod P)
      measurable_id measurable_snd, Measure.map_id, measurePreserving_snd.map_eq]
  let F : Height × (Ω × Ω) → ℝ := fun z => |Y (π₁ z)| ^ a.firstPower
  let G : Height × (Ω × Ω) → ℝ := fun z => |Y (π₂ z)| ^ a.secondPower
  have hr₁ : a.firstPower ≤ n := by unfold ObservationShape.size at ha; omega
  have hr₂ : a.secondPower ≤ n := by unfold ObservationShape.size at ha; omega
  have hF : AEStronglyMeasurable F M := by
    simpa only [F, Real.norm_eq_abs, Function.comp_def] using
      ((hmeas.comp hπ₁.measurable).norm.pow_const a.firstPower).aestronglyMeasurable (μ := M)
  have hG : AEStronglyMeasurable G M := by
    simpa only [G, Real.norm_eq_abs, Function.comp_def] using
      ((hmeas.comp hπ₂.measurable).norm.pow_const a.secondPower).aestronglyMeasurable (μ := M)
  have hFn : eLpNorm F 8 M ≤ ENNReal.ofReal (D ^ n) :=
    heightPowers (hmeas.comp hπ₁.measurable) hr₁ hD
      ((eLpNorm_comp_measurePreserving hmeas.aestronglyMeasurable hπ₁).trans_le hY)
  have hGn : eLpNorm G 8 M ≤ ENNReal.ofReal (D ^ n) :=
    heightPowers (hmeas.comp hπ₂.measurable) hr₂ hD
      ((eLpNorm_comp_measurePreserving hmeas.aestronglyMeasurable hπ₂).trans_le hY)
  let : ENNReal.HolderTriple 8 8 4 := by
    have h : Real.HolderTriple 8 8 4 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  have hW := holderBound (r := 4) hF hG (by positivity) hFn hGn
  refine (eLpNorm_mono_ae hS ?_).trans hW
  filter_upwards [hp] with z hz
  let : ∀ i : Fin a.positions, IsProbabilityMeasure
      (observationMaximiser η d v ξ T z (a.group i)) := fun i => hz (a.group i)
  have htest := (productTest φ hφ).2.2
  have hbound : |∫ X, ∏ i, φ i (X i) ∂Measure.pi
      (fun i => observationMaximiser η d v ξ T z (a.group i))| ≤ 1 := by
    have htest' : ∀ X : Fin a.positions → Plane, ‖∏ i, φ i (X i)‖ ≤ 1 := fun X => (Real.norm_eq_abs _).trans_le (htest X)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (μ := Measure.pi (fun i => observationMaximiser η d v ξ T z (a.group i)))
        (ae_of_all _ htest')
  rw [Real.norm_eq_abs, observationSampleIntegral, abs_mul, abs_mul, abs_pow, abs_pow]
  rw [Real.norm_of_nonneg (show 0 ≤ F z * G z by dsimp [F, G]; positivity)]
  have he : 1 + T - T = (1 : ℝ) := by ring
  simpa only [F, G, Y, valueAlong, he, π₁, π₂, Prod.map_fst, Prod.map_snd, id_eq] using
    mul_le_of_le_one_right (a := F z * G z) (by dsimp [F, G]; positivity) hbound

public theorem sampledFunctionExpansion_of (h : KPZ.ObservationExpansion.Stmt) :
    KPZ.SampledFunctionExpansion.Stmt := by
  classical
  intro η k n
  let q := 2 * k + 2
  let N := q * 2
  let p : ℝ := 8 * ((n + 1 : ℕ) : ℝ)
  obtain ⟨uo, θ, Co, huo, _, hCo, ho⟩ := h η (2 * k + 1) (max n N)
  obtain ⟨uh, Ch, huh, hh⟩ := heightChange η p (by dsimp [p]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpoly (m : ℕ) := sampledFunctionExpansion_partPointwise k m
  choose L hL hPoly using hpoly
  let D := max 1 Ch
  let K := ∑ m ∈ Finset.range (n + 1), L m
  let B := Real.sqrt ((n : ℝ) * Co)
  let C := max (N : ℝ) (max 1 (K * (D ^ n * D ^ n * 2 * B)))
  have hD : 1 ≤ D := le_max_left ..
  have hD0 := zero_le_one.trans hD
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨min 1 (min uo uh), C, lt_min one_pos (lt_min huo huh), zero_lt_one.trans_le hC, ?_⟩
  intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ T hT U hU a ha m hm index φ hφ f hf
    Υ Q hΥ Zlaw Z hΥLp hΥmoment hdeg hcoeff hlocal err
  let A := Height × (Ω × Ω)
  let M := observationInputLaw μ P
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure M := by dsimp [M, observationInputLaw]; infer_instance
  let u := referenceCoupling η d v
  have hu : 0 ≤ u := hw.coupling_pos.le
  have hu₁ : u ≤ 1 := hw.coupling_le.trans (min_le_left ..)
  have hU0 := zero_le_one.trans hU
  have hwo := Interval.weakCoupling_mono hw ((min_le_right _ _).trans (min_le_left _ _))
  have hwh := Interval.weakCoupling_mono hw ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hMax, hp⟩ := KPZ.CovarianceExpansion.sampledMaximisers hξ hl hlt hw hμ hT.1
  have hZm (i : Fin m) : AEMeasurable (fun z => Z z i) M :=
    sampledIntegral_aemeasurable (hMax (index i)) (hp.mono fun _ hz => hz (index i))
      (hf i).1 (hf i).2.2.1
  have hZ : AEMeasurable Z M := aemeasurable_pi_iff.mpr hZm
  have hcube : ∀ᵐ z ∂M, ∀ i, Z z i ∈ Set.Icc (0 : ℝ) U := by
    filter_upwards [hp] with z hz
    intro i
    let : IsProbabilityMeasure (observationMaximiser η d v ξ T z (index i)) := hz (index i)
    exact sampledIntegral_bounds (hf i).1 (hf i).2.2.1
  let S := observationSampleIntegral η d v ξ T a (fun X => ∏ i, φ i (X i))
  obtain ⟨_, _, _, _, _, haObs⟩ := ho a (ha.trans (le_max_left _ _))
  obtain ⟨ν, hν, _⟩ := haObs Ω P l ξ hξ hl hlt d v hwo μ hμ T hT
  obtain ⟨hφm, hφp, hφb⟩ := productTest φ hφ
  have hS : Integrable S M := (hν.2 _ hφm hφp hφb).1
  -- Test all N positions in the selected group by the same centered function.
  have hmoment (i : Fin m) :
      (∫⁻ z, ENNReal.ofReal (|Z z i - 1| ^ (q * 2)) ∂M) ≤
        ENNReal.ofReal (U ^ N * (Co * u ^ q)) := by
    let g := index i
    let b := repeatedShape N g
    have hb : b.size ≤ max n N := by
      change b.positions + 0 + 0 ≤ max n N
      rw [show b.positions = N from repeatedShape_positions N g, add_zero, add_zero]
      exact le_max_right _ _
    obtain ⟨Ab, _, _, hcoeffs, _, hObs⟩ := ho b hb
    obtain ⟨νb, hνb, hEb⟩ := hObs Ω P l ξ hξ hl hlt d v hwo μ hμ T hT
    let c (x : Plane) := (f i x - 1) / U
    have htest (j : Fin b.positions) : Measurable c ∧ IsPeriodic l c ∧ ∀ x, |c x| ≤ 1 := by
      refine ⟨((hf i).1.sub_const 1).div_const U, ?_, ?_⟩
      · intro β hβ x
        simp only [c, (hf i).2.1 β hβ x]
      · intro x
        rw [show c x = (f i x - 1) / U from rfl, abs_div, abs_of_nonneg hU0,
          div_le_iff₀ (zero_lt_one.trans_le hU), one_mul, abs_le]
        exact ⟨by linarith [(hf i).2.2.1 x |>.1], by linarith [(hf i).2.2.1 x |>.2]⟩
    let F (X : Fin b.positions → Plane) := ∏ j, c (X j)
    obtain ⟨hFm, hFp, hFb⟩ := productTest (fun _ => c) htest
    obtain ⟨hFi, hFe⟩ := hνb.2 F hFm hFp hFb
    have hc (j : Fin b.positions) (_ : j ∈ Finset.univ) :
        (∫ x, c x ∂observationFreeLaw T (b.group j)) = 0 := by
      rw [show b.group j = g from repeatedShape_group N g j]
      let : IsProbabilityMeasure (observationFreeLaw T g) := freeLaw_probability hT.1 g
      unfold c
      rw [integral_sub_one_div (hf i).1 (hf i).2.2.1, (hf i).2.2.2, sub_self, zero_div]
    have hzero (j : ℕ) (hj : j ≤ 2 * k + 1) : integrateSigned (Ab d l T j) F = 0 := by
      have hh := (hcoeffs T hT l hl d hw.d_pos hw.d_le_one).2.2 j hj
        (fun _ => c) htest Finset.univ hc
      have hcount : 2 * j < (Finset.univ : Finset (Fin b.positions)).card +
          b.firstPower + b.secondPower := by
        rw [Finset.card_univ, Fintype.card_fin, show b.positions = N from repeatedShape_positions N g]
        omega
      simpa only [ite_eq_right hlt.ne] using hh (Or.inl hcount)
    have hrem := signedRemainder hu hCo.le νb _ hEb hFm hFb hzero
    rw [hFe] at hrem
    have hpow : Even N := ⟨q, by dsimp [N]; omega⟩
    have he : (fun z => |Z z i - 1| ^ N) =ᵐ[M]
        (fun z => U ^ N * observationSampleIntegral η d v ξ T b F z) := by
      filter_upwards [hp] with z hz
      have hEq := centeredSample_eq (N := N) (g := g) (U := U)
        (hf i).1 (hf i).2.2.1 (hz g)
      change |Z z i - 1| ^ N = U ^ N * observationSampleIntegral η d v ξ T b F z
      rw [hEq, hpow.pow_abs, div_pow]
      change (Z z i - 1) ^ N = U ^ N * ((Z z i - 1) ^ N / U ^ N)
      exact (mul_div_cancel₀ _ (pow_ne_zero _ (zero_lt_one.trans_le hU).ne')).symm
    have hi : Integrable (fun z => |Z z i - 1| ^ N) M := (hFi.const_mul _).congr he.symm
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity),
      integral_congr_ae he, integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans hrem) (by positivity))
  let V (z : A) := ‖Z z - 1‖ ^ q
  have hV : AEStronglyMeasurable V M := ((hZ.sub_const 1).norm.pow_const q).aestronglyMeasurable
  have hVn : eLpNorm V 2 M ≤ ENNReal.ofReal (B * U ^ q * u ^ (k + 1)) := by
    apply normFromMoment hV (q := 2) (by decide) (by dsimp [B]; positivity)
    refine (sampledDistanceMoment (q := q) (by dsimp [q]; omega) hZ hmoment).trans ?_
    have hcast : (m : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hm
    refine (mul_le_mul' hcast le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1
    have hB : B ^ 2 = (n : ℝ) * Co := Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, hB, ← pow_mul, ← pow_mul]
    have hq : (k + 1) * 2 = q := by dsimp [q]; omega
    rw [hq]
    dsimp only [N]
    ring
  have hUpsilonNorm := normFromMoment hΥLp.aestronglyMeasurable (q := 4) (by decide) hU0 hΥmoment
  -- Take Hölder first with the sample and the polynomial majorant, then with the distance.
  let F (z : A) := U ^ q + |Υ (Z z)|
  have hΥabs : AEStronglyMeasurable (fun z => |Υ (Z z)|) M := by
    simpa only [Real.norm_eq_abs] using hΥLp.aestronglyMeasurable.norm
  have hF : AEStronglyMeasurable F M := aestronglyMeasurable_const.add hΥabs
  have hFn : eLpNorm F 4 M ≤ ENNReal.ofReal (2 * U ^ q) := by
    refine (eLpNorm_add_le (f := fun _ : A => U ^ q) (g := fun z => |Υ (Z z)|)
      (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans ?_
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne M), ← ofReal_norm, Real.norm_of_nonneg (by positivity),
      show (fun z => |Υ (Z z)|) = (fun z => ‖Υ (Z z)‖) by simp only [Real.norm_eq_abs],
      eLpNorm_norm _ hΥLp.aestronglyMeasurable]
    rw [measure_univ, ENNReal.one_rpow, mul_one]
    refine (add_le_add (le_refl _) hUpsilonNorm).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hU0]
    exact ENNReal.ofReal_le_ofReal (by
      have hh := le_self_pow₀ hU (show q ≠ 0 by dsimp [q]; omega)
      linarith)
  have hHeight := hh d v hwh l hl hlt μ hμ Ω P ξ hξ (1 + T) T hT.1 hT.2
    (by rw [show 1 + T - T = (1 : ℝ) by ring]; exact ⟨le_rfl, Or.inl (by norm_num)⟩)
    ⟨by linarith [hT.1], Or.inl (by linarith [hT.2])⟩ 0 T ⟨hT.1, le_rfl⟩
  have hYn : eLpNorm (fun z : Height × Ω => valueAlong η d v ξ (1 + T) T z.1 0 z.2)
      (8 * ((n + 1 : ℕ) : ℝ≥0∞)) (μ.prod P) ≤ ENNReal.ofReal D := by
    have he : ENNReal.ofReal p = 8 * ((n + 1 : ℕ) : ℝ≥0∞) := by
      dsimp [p]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
      norm_num
    rw [← he]
    refine hHeight.trans (ENNReal.ofReal_le_ofReal ?_)
    have hs : Real.sqrt (u * T) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hu₁ hT.1).trans (by simpa only [one_mul] using hT.2))
    by_cases hCh : 0 ≤ Ch
    · exact (mul_le_of_le_one_right hCh hs).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hCh) (Real.sqrt_nonneg _)).trans hD0
  have hSn := sampleNorm hξ hl hlt hw hμ hT.1 hD hYn hp a ha φ hφ hS.aestronglyMeasurable
  let : ENNReal.HolderTriple 4 4 2 := by
    have h : Real.HolderTriple 4 4 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  let : ENNReal.HolderTriple 2 2 1 := by
    have h : Real.HolderTriple 2 2 1 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one] using h.ennrealOfReal
  have hFn' := holderBound (r := 2) hS.aestronglyMeasurable hF
    (by positivity) hSn hFn
  have hWn := holderBound (r := 1) (hS.aestronglyMeasurable.mul hF) hV
    (by positivity) hFn' hVn
  let W (z : A) := L m * ((S z * F z) * V z)
  have hQ : Measurable (fun z : Fin m → ℝ => MvPolynomial.eval z Q) := by
    simp only [MvPolynomial.eval_eq']
    fun_prop
  have herr : AEStronglyMeasurable err M :=
    (hΥLp.aestronglyMeasurable.sub (hQ.comp_aemeasurable hZ).aestronglyMeasurable).mul
      hS.aestronglyMeasurable
  have hdom : ∀ᵐ z ∂M, ‖err z‖ ≤ ‖W z‖ := by
    filter_upwards [hcube] with z hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    change |(Υ (Z z) - MvPolynomial.eval (Z z) Q) * S z| ≤
      |L m * ((S z * F z) * V z)|
    rw [abs_mul, abs_mul, abs_of_nonneg (hL m).le, abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ F z by dsimp [F]; positivity),
      abs_of_nonneg (show 0 ≤ V z by dsimp [V]; positivity)]
    calc
      _ ≤ (L m * F z * V z) * |S z| :=
        mul_le_mul_of_nonneg_right (hPoly m U hU Υ Q hdeg hcoeff hlocal (Z z) hz) (abs_nonneg _)
      _ = _ := by ring
  have hwNorm : eLpNorm W 1 M ≤
      ENNReal.ofReal (L m * (D ^ n * D ^ n * (2 * U ^ q) * (B * U ^ q * u ^ (k + 1)))) := by
    change eLpNorm (L m • fun z => (S z * F z) * V z) 1 M ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (hL m).le,
      ENNReal.ofReal_mul (hL m).le]
    exact mul_le_mul' le_rfl hWn
  have heNorm := (eLpNorm_mono_ae herr hdom).trans hwNorm
  have hLp : MemLp err 1 M := heNorm.trans_lt ENNReal.ofReal_lt_top
  have hI : Integrable err M := memLp_one_iff_integrable.mp hLp
  refine ⟨hI, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  have hInt := enorm_integral_le_lintegral_enorm (μ := M) err
  rw [← ofReal_norm, Real.norm_eq_abs, ← eLpNorm_one_eq_lintegral_enorm herr] at hInt
  refine (hInt.trans heNorm).trans (ENNReal.ofReal_le_ofReal ?_)
  have hLk : L m ≤ K := Finset.single_le_sum (fun j _ => (hL j).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have hUC : U ^ N ≤ U ^ C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hU (le_max_left _ _)
  calc
    _ = (L m * (D ^ n * D ^ n * 2 * B)) * U ^ N * u ^ (k + 1) := by
      rw [show N = q + q by dsimp [N]; omega, pow_add]
      ring
    _ ≤ C * U ^ C * u ^ (k + 1) := by
      gcongr
      exact (mul_le_mul_of_nonneg_right hLk (by dsimp [B]; positivity)).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end KPZ
