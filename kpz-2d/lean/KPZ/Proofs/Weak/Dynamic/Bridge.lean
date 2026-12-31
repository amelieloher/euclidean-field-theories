module

public import KPZ.Defs.Observation.DynamicWeak
public import KPZ.Defs.Observation.Dynamic
public import KPZ.Proofs.Weak.Lemmas.TestBump
public import KPZ.Proofs.Observation.Dynamic.Sample
public import KPZ.Proofs.Sec07.Entries.Sample
import KPZ.Proofs.Sec07.Measurements.Test
import KPZ.Proofs.Sec07.Skew.Readouts
import KPZ.Proofs.Sec07.Ordered.Endpoints
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-!
# The paper-1 dynamic measurements as the instance ν = δ_τ, ψ = η_{1/4}

The tests X_i, Y of paper 1 are the tests of the original paper for the bump ψ = η_{1/4} (`KPZ.Weak.testBump`,
the bump ψ), 𝒞 is the covariance of the original paper for this bump, and at the law δ_τ:
* E[(X(H_τ) − X(H_0))²] = B_{δ_τ}(X, X), by stationarity (`meanSquareChange_eq`);
* 𝒜 = the sum of the skew entries at δ_τ (`asymmetry_eq`).
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Laplacian

namespace KPZ.Weak

open MatrixEntryProof Observation Observation.DynamicProof Foundations

/-- The paper-1 numerator f = −Δρ_{1/4} is the original paper's numerator of the bump η_{1/4}. -/
theorem radialTestNumerator_testBump (η : Mollifier) :
    radialTestNumerator (testBump η) = curvatureFunction η :=
  (testBump_spec η).2 (testBump η) (testBump_apply η)

theorem directionalTestNumerator_testBump (η : Mollifier) (d : ℝ) (i : Fin 2) :
    directionalTestNumerator η (testBump η) d i = slopeFunction η d i := by
  unfold directionalTestNumerator slopeFunction
  rw [radialTestNumerator_testBump]

/-- X_i of paper 1 is the original paper's test Φ_i for ψ = η_{1/4}. -/
theorem slopeTest_eq (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (i : Fin 2) :
    slopeTest η d l i = directionalHeightTest η (testBump η) d l i := by
  unfold slopeTest directionalHeightTest
  rw [directionalTestNumerator_testBump]

/-- Y of paper 1 is the original paper's test Ψ for ψ = η_{1/4}. -/
theorem curvatureTest_eq (η : Mollifier) (l : ℝ≥0∞) :
    curvatureTest η l = radialHeightTest (testBump η) l := by
  unfold curvatureTest radialHeightTest
  rw [radialTestNumerator_testBump]

/-- 𝒞 of paper 1 is the original paper's covariance C_{d,l} for ψ = η_{1/4}, on a finite torus. -/
theorem linearCovariance_eq (η : Mollifier) (d : ℝ) {l : ℝ≥0∞} (hlt : l < ⊤) :
    directionalCovariance η (testBump η) d l = linearCovariance η d l := by
  funext t
  unfold directionalCovariance linearCovariance directionalSpectrum
  simp only [hlt.ne, ↓reduceIte, testBump_apply]

/-- Measurability, boundedness and invariance of X_i and Y. -/
theorem tests_regular (η : Mollifier) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l)
    (hlt : l < ⊤) (V : Height → ℝ)
    (hV : V = curvatureTest η l ∨ ∃ i, V = slopeTest η d l i) :
    Measurable V ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ H : Height, IsPeriodic l H → |V H| ≤ M) ∧
      ∀ H : Height, IsPeriodic l H → ∀ c : ℝ, V (H + ContinuousMap.const Plane c) = V H := by
  have hl₀ := zero_lt_one.trans_le hl
  have key {h : Plane → ℝ} (hc : Continuous h) (hp : IsPeriodic l h) :
      Measurable (normalizedHeightTest l h) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ H : Height, IsPeriodic l H → |normalizedHeightTest l h H| ≤ M) ∧
        ∀ H : Height, IsPeriodic l H → ∀ c : ℝ,
          normalizedHeightTest l h (H + ContinuousMap.const Plane c) = normalizedHeightTest l h H := by
    obtain ⟨hm, ⟨M, hM⟩, hi⟩ := Measurements.normalized_test_properties hl₀ hlt hc hp
    exact ⟨hm, ⟨max M 0, le_max_right _ _, fun H hH => (hM H hH).trans (le_max_left _ _)⟩, hi⟩
  rcases hV with rfl | ⟨i, rfl⟩
  · obtain ⟨hc, hp, _⟩ := Skew.radial_test_data (testBump η) hl hlt
    rw [radialTestNumerator_testBump] at hc hp
    exact key hc.continuous hp
  · obtain ⟨hc, hp, _⟩ := Skew.directional_test_data η (testBump η) hd hl hlt i
    rw [directionalTestNumerator_testBump] at hc hp
    exact key hc.continuous hp

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

/-- Stationarity: for a function V of the height that does not see constants, the law of the
height after the time τ > 0 gives V the same mean as the stationary law. -/
theorem pairMoment_one_left (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {τ : ℝ} (hτ : 0 < τ) {V : Height → ℝ} (hV : Measurable V)
    (hinv : ∀ H : Height, IsPeriodic l H → ∀ c : ℝ, V (H + ContinuousMap.const Plane c) = V H) :
    pairMoment η d v μ P ξ (fun _ => 1) V τ = ∫ h, V h ∂μ := by
  let : IsProbabilityMeasure μ := hμ.1
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let ξ' : NoiseSpace l → Height × Ω → ℝ := fun f z => ξ f z.2
  have hξ' : IsRegularWhiteNoise l ξ' (μ.prod P) := StationaryProof.product_noise hξ μ
  have hprod (z : Height × Ω) : flow η d v ξ' 0 τ z.1 z = flow η d v ξ 0 τ z.1 z.2 := by
    unfold flow evolve ξ' transitionKernel weight
    rfl
  have hlaw := hμ.2.2 (Height × Ω) (μ.prod P) ξ' hξ' Prod.fst measurable_fst
    measurePreserving_fst.map_eq (StationaryProof.product_indep hξ μ _) τ hτ
  simp only [hprod] at hlaw
  have hF := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 τ hτ.le).1
  have hc : Measurable (fun z : Height × Ω => center l (flow η d v ξ 0 τ z.1 z.2)) :=
    (StationaryProof.measurable_center hl hlt).comp hF
  have hcen (h : Height) : center l h = h + ContinuousMap.const Plane (-cellMean l h) := by
    ext x
    simp [center, sub_eq_add_neg]
  have hper := OrderedProof.rightHeight_periodic (P := P) hd hv hdl hlt hξ hμ hτ.le
  have e := integral_map (μ := μ.prod P) hc.aemeasurable hV.aestronglyMeasurable
  rw [hlaw] at e
  rw [e]
  unfold pairMoment
  refine integral_congr_ae ?_
  filter_upwards [hper] with z hz
  simp only [OrderedProof.rightHeight] at hz
  rw [one_mul, hcen, hinv _ hz]

private theorem bounded_measurable {V : Height → ℝ} (hV : Measurable V) {M : ℝ}
    (hM : ∀ H : Height, IsPeriodic l H → |V H| ≤ M) :
    Measurable (fun h => V h ^ 2) ∧ ∀ H : Height, IsPeriodic l H → |V H ^ 2| ≤ M ^ 2 := by
  refine ⟨hV.pow_const 2, fun H hH => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM H hH) 2

/-- At the law δ_τ the mean square change of a bounded test that does not see constants is its
energy pairing with itself. -/
theorem meanSquareChange_eq (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {τ : ℝ} (hτ : 0 < τ) {V : Height → ℝ} (hV : Measurable V) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ H : Height, IsPeriodic l H → |V H| ≤ M)
    (hinv : ∀ H : Height, IsPeriodic l H → ∀ c : ℝ, V (H + ContinuousMap.const Plane c) = V H) :
    meanSquareChange η d v τ μ P ξ V = Observation.energyPairing (Measure.dirac τ) η d v μ P ξ V V := by
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨hV2, hM2⟩ := bounded_measurable hV hM
  have h1 : ∀ H : Height, IsPeriodic l H → |(fun _ : Height => (1 : ℝ)) H| ≤ 1 :=
    fun _ _ => le_of_eq abs_one
  have iA := pair_integrable hd hv hdl hlt hξ hμ hτ.le measurable_const hV2 zero_le_one h1 hM2
  have iB := pair_integrable hd hv hdl hlt hξ hμ hτ.le hV hV hM₀ hM hM
  have iC := pair_integrable hd hv hdl hlt hξ hμ hτ.le hV2 measurable_const (sq_nonneg M) hM2 h1
  have hpt : (fun z : Height × Ω => (V (flow η d v ξ 0 τ z.1 z.2) - V z.1) ^ 2) =
      fun z => (1 * V (flow η d v ξ 0 τ z.1 z.2) ^ 2 - 2 * (V z.1 * V (flow η d v ξ 0 τ z.1 z.2))) +
        V z.1 ^ 2 * 1 := by
    funext z
    ring
  have hI : Integrable (fun z : Height × Ω => (V (flow η d v ξ 0 τ z.1 z.2) - V z.1) ^ 2)
      (μ.prod P) := by
    rw [hpt]
    exact (iA.sub (iB.const_mul 2)).add iC
  unfold meanSquareChange
  rw [integral_integral (f := fun h ω => (V (flow η d v ξ 0 τ h ω) - V h) ^ 2) hI, hpt,
    integral_add (f := fun z : Height × Ω => 1 * V (flow η d v ξ 0 τ z.1 z.2) ^ 2 -
      2 * (V z.1 * V (flow η d v ξ 0 τ z.1 z.2))) (g := fun z : Height × Ω => V z.1 ^ 2 * 1)
      (iA.sub (iB.const_mul 2)) iC,
    integral_sub (f := fun z : Height × Ω => 1 * V (flow η d v ξ 0 τ z.1 z.2) ^ 2)
      (g := fun z : Height × Ω => 2 * (V z.1 * V (flow η d v ξ 0 τ z.1 z.2))) iA (iB.const_mul 2),
    integral_const_mul (2 : ℝ) (fun z : Height × Ω => V z.1 * V (flow η d v ξ 0 τ z.1 z.2)),
    energy_difference (ν := Measure.dirac τ) (ae_dirac_iff (measurableSet_le measurable_const
      measurable_id) |>.mpr hτ.le) hd hv hdl hlt hξ hμ hV hV hM₀ hM₀ hM hM, integral_dirac]
  have e1 := pairMoment_one_left hd hv hdl hlt hξ hμ hτ hV2 (fun H hH c => by rw [hinv H hH c])
  have e2 := pairMoment_one (η := η) (ξ := ξ) (d := d) (v := v) (μ := μ) (P := P)
    (fun h => V h ^ 2) τ
  change pairMoment η d v μ P ξ (fun _ => 1) (fun h => V h ^ 2) τ -
      2 * pairMoment η d v μ P ξ V V τ + pairMoment η d v μ P ξ (fun h => V h ^ 2) (fun _ => 1) τ = _
  rw [e1, e2]
  simp only [← sq]
  ring

/-- At the law δ_τ the paper-1 asymmetry is the sum of the original paper's skew entries for
ψ = η_{1/4}. -/
theorem asymmetry_eq (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 ≤ v) (hl : 1 ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    asymmetry η d v τ μ P ξ = Observation.directionalSkew (Measure.dirac τ) η (testBump η) d v μ P ξ := by
  let : IsProbabilityMeasure μ := hμ.1
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.2 hd.2).trans hl
  have hν : ∀ᵐ t ∂(Measure.dirac τ), 0 ≤ t :=
    (ae_dirac_iff (measurableSet_le measurable_const measurable_id)).mpr hτ
  unfold asymmetry Observation.directionalSkew
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hX, ⟨A, hA₀, hA⟩, -⟩ := tests_regular η hd hl hlt _ (Or.inr ⟨i, rfl⟩)
  obtain ⟨hY, ⟨B, hB₀, hB⟩, -⟩ := tests_regular η hd hl hlt _ (Or.inl rfl)
  obtain ⟨hX2, hA2⟩ := bounded_measurable hX hA
  rw [← slopeTest_eq, ← curvatureTest_eq]
  set X := slopeTest η d l i
  set Y := curvatureTest η l
  have i1 := pair_integrable hd.1 hv hdl hlt hξ hμ hτ hX2 hY (sq_nonneg A) hA2 hB
  have i2 := pair_integrable hd.1 hv hdl hlt hξ hμ hτ hY hX2 hB₀ hB hA2
  rw [integral_integral (f := fun h ω => X h ^ 2 * Y (flow η d v ξ 0 τ h ω) -
      X (flow η d v ξ 0 τ h ω) ^ 2 * Y h) ((i1.sub i2).congr (ae_of_all _ fun z => by
        simp only [Function.uncurry, Pi.sub_apply]; ring))]
  dsimp only
  rw [energy_difference hν hd.1 hv hdl hlt hξ hμ hX2 hY (sq_nonneg A) hB₀ hA2 hB,
    energy_difference hν hd.1 hv hdl hlt hξ hμ hY hX2 hB₀ (sq_nonneg A) hB hA2,
    integral_dirac, integral_dirac]
  have e : (∫ z : Height × Ω, X z.1 ^ 2 * Y (flow η d v ξ 0 τ z.1 z.2) -
      X (flow η d v ξ 0 τ z.1 z.2) ^ 2 * Y z.1 ∂μ.prod P) =
      pairMoment η d v μ P ξ (fun h => X h ^ 2) Y τ - pairMoment η d v μ P ξ Y (fun h => X h ^ 2) τ := by
    simp only [pairMoment]
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [e]
  have hc : (∫ h, Y h * X h ^ 2 ∂μ) = ∫ h, X h ^ 2 * Y h ∂μ :=
    integral_congr_ae (ae_of_all _ fun h => mul_comm _ _)
  rw [hc]
  ring

end KPZ.Weak
