module

public import KPZ.Proofs.Sec09a.LocalTest.TestVersions
import KPZ.Proofs.Sec09a.LocalTest.CovarianceStability
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.Probability.Independence.Integration

/-!
# Covariance of two tests with equal velocity

The enlarged moving tubes are disjoint at sufficiently large torus distance.
Together with the free escape estimate this gives the Gaussian bound of
Step 4 of the proof of Lemma 9.10.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

private theorem indepNoise_of_disjoint {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {S T : Set (ℝ × Plane)} (h : Disjoint S T) :
    Indep (noiseSigma ξ S) (noiseSigma ξ T) P := by
  have hz : spaceTimeMeasure l (S ∩ T) = 0 := by
    rw [disjoint_iff_inter_eq_empty.mp h, measure_empty]
  let R : Bool → Set (ℝ × Plane) := fun b => cond b S T
  have hd : Pairwise (fun i j => spaceTimeMeasure l (R i ∩ R j) = 0) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [R, Set.inter_comm]
  have hi : iIndep (fun i => noiseSigma ξ (R i)) P :=
    Foundations.noiseIndependence l Ω P ξ hξ R hd
  exact hi.indep (i := true) (j := false) (by decide)

private theorem indepFun_of_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {m n : MeasurableSpace Ω} {F G : Ω → ℝ}
    (h : Indep m n P) (hF : Measurable[m] F) (hG : Measurable[n] G) : IndepFun F G P := by
  exact indep_of_indep_of_le h (measurable_iff_comap_le.1 hF) (measurable_iff_comap_le.1 hG)

private theorem test_abs_cov_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hfB : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B) (hgB : ∀ ω, 0 ≤ g ω ∧ g ω ≤ B) :
    |(∫ ω, f ω * g ω ∂P) - (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P)| ≤ 4 * B ^ 2 := by
  have h := covariance_perturbation hf hg (F := 0) (G := 0)
    aestronglyMeasurable_zero aestronglyMeasurable_zero hfB hgB (fun _ => ⟨le_rfl, hB⟩)
    (fun _ => ⟨le_rfl, hB⟩)
  have hμ {a : Ω → ℝ} (ha : AEStronglyMeasurable a P) (haB : ∀ ω, 0 ≤ a ω ∧ a ω ≤ B) :
      (∫ ω, |a ω| ∂P) ≤ B := by
    have habs : (fun ω => |a ω|) = a := funext fun ω => abs_of_nonneg (haB ω).1
    rw [habs]
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using
      integral_mono (integrable_of_mem_Icc ha haB) (integrable_const B) (fun ω => (haB ω).2)
  simp only [Pi.zero_apply, integral_zero, sub_zero, mul_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hμ hf hfB) (hμ hg hgB))
    (by positivity)).trans_eq (by ring))

/-- Covariances of the bounded tests with equal velocities are summable over separated centres. -/
public theorem testTube_covariance_bound (B : ℝ) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ (η : Mollifier) {d v : ℝ},
      0 < d → d ≤ 1 → 0 ≤ v → ENNReal.ofReal d ≤ l →
      ∀ (t : ℝ) (x x' u : Plane) {f g : Ω → ℝ},
      AEStronglyMeasurable f P → AEStronglyMeasurable g P →
      (∀ ω, 0 ≤ f ω ∧ f ω ≤ B) → (∀ ω, 0 ≤ g ω ∧ g ω ≤ B) →
      (f =ᵐ[P] fun ω => clipMass B (testMass η d v ξ t x u ω)) →
      (g =ᵐ[P] fun ω => clipMass B (testMass η d v ξ t x' u ω)) →
      |(∫ ω, f ω * g ω ∂P) - (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P)| ≤
        C * Real.exp (-c * torusNorm l (x - x') ^ 2) := by
  obtain ⟨A, c, hA, hc, hescape⟩ := testTube_escape
  let C := 4 * B * A + 4 * B ^ 2 * Real.exp (c * 64)
  refine ⟨C, c, by dsimp [C]; positivity, hc, ?_⟩
  intro Ω _ l P _ ξ hξ η d v hd hd₁ hv hdl t x x' u f g hf hg hfB hgB hfe hge
  let R := torusNorm l (x - x')
  by_cases hR : 8 ≤ R
  · obtain ⟨F, hF, hFB, hFe⟩ := exists_clippedTubeTest hξ η hd hv hdl t x u R hB.le
    obtain ⟨G, hG, hGB, hGe⟩ := exists_clippedTubeTest hξ η hd hv hdl t x' u R hB.le
    have hFmeas : AEStronglyMeasurable F P :=
      (hF.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl).aestronglyMeasurable
    have hGmeas : AEStronglyMeasurable G P :=
      (hG.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl).aestronglyMeasurable
    have hind := indepNoise_of_disjoint hξ.toIsWhiteNoise
      (tubeRegion_disjoint l hd₁ t x x' u hR le_rfl)
    have hprod := (indepFun_of_measurable hind hF hG).integral_fun_mul_eq_mul_integral hFmeas hGmeas
    have h := covariance_perturbation hf hg hFmeas hGmeas hfB hgB hFB hGB
    rw [hprod, sub_self, sub_zero] at h
    let a := t + 3 / 8
    let b := t + 5 / 8
    have herr (z : Plane) {j J : Ω → ℝ}
        (hj : j =ᵐ[P] fun ω => clipMass B (testMass η d v ξ t z u ω))
        (hJ : J =ᵐ[P] fun ω => clipMass B (lawMass η d v ξ (Icc a b) a b
          ((bridgeMixture a b (testEnds z u)).restrict (testTube t z u R)) ω)) :
        (∫ ω, |j ω - J ω| ∂P) ≤ A * Real.exp (-c * R ^ 2) := by
      rw [testMass_eq_lawMass hξ η hd hv hdl t z u] at hj
      refine (clippedLawMass_L1 hξ η hd hv hdl measurableSet_Icc a b
        (bridgeMixture a b (testEnds z u)) (measurableSet_testTube t z u R) hB.le hj hJ).trans ?_
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hescape t z u R hR)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hscaled := mul_le_mul_of_nonneg_left (add_le_add (herr x hfe hFe) (herr x' hge hGe))
      (show 0 ≤ 2 * B by positivity)
    refine h.trans (hscaled.trans ?_)
    dsimp only [C]
    have h' : (4 * B * A) * Real.exp (-c * R ^ 2) ≤
        (4 * B * A + 4 * B ^ 2 * Real.exp (c * 64)) * Real.exp (-c * R ^ 2) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le
    convert h' using 1
    ring
  · have hR₀ : 0 ≤ R := Metric.infDist_nonneg
    have hsq : R ^ 2 ≤ 64 := by nlinarith [lt_of_not_ge hR]
    have hexp : 1 ≤ Real.exp (c * 64) * Real.exp (-c * R ^ 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hsq)]
    refine (test_abs_cov_le hB.le hf hg hfB hgB).trans ?_
    dsimp only [C]
    calc
      _ ≤ (4 * B ^ 2) * (Real.exp (c * 64) * Real.exp (-c * R ^ 2)) :=
        le_mul_of_one_le_right (by positivity) hexp
      _ = (4 * B ^ 2 * Real.exp (c * 64)) * Real.exp (-c * R ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le

end KPZ.LocalTest
