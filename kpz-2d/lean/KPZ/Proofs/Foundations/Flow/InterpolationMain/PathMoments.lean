module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.Tests
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.MomentBounds
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.Adapted.PathFunctionalMoments
import KPZ.Proofs.Foundations.Flow.Interpolation.Mass

/-!
# Uniform estimates for path tests and masses

Rescaling a test by its deterministic bound preserves the factor given by
the total path measure, including if this measure vanishes.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω I : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ}

omit [MeasurableSpace Ω] in
public theorem testAt_const_mul (Λ : Measure (Fin n → Path)) (t : ℝ) (ω : Ω)
    (a : ℝ) (G : (Fin n → Path) → ℝ) :
    testAt η d v ξ t Λ (fun X => a * G X) ω = a * testAt η d v ξ t Λ G ω := by
  simp only [testAt, mul_assoc, integral_const_mul]

private theorem scale_test {G : (Fin n → Path) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hG : Measurable G) (hb : ∀ X, ‖G X‖ ≤ C) :
    ∃ H : (Fin n → Path) → ℝ, Measurable H ∧ (∀ X, |H X| ≤ 1) ∧ G = fun X => C * H X := by
  by_cases h : C = 0
  · subst C
    exact ⟨fun _ => 0, measurable_const, fun _ => by norm_num,
      funext fun X => by simpa using norm_le_zero_iff.mp (hb X)⟩
  refine ⟨fun X => G X / C, hG.div_const _, ?_, ?_⟩
  · intro X
    rw [abs_div, abs_of_nonneg hC]
    exact (div_le_iff₀ (lt_of_le_of_ne hC (Ne.symm h))).2 (by simpa using hb X)
  · funext X
    field_simp

public theorem test_moment_family (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {T : ℝ} (hT : 0 ≤ T)
    {s t : I → ℝ} (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i) (ht : ∀ i, t i ≤ T)
    {G : I → (Fin n → Path) → ℝ} (hG : ∀ i, Measurable (G i)) {D : I → ℝ}
    (hD : ∀ i, 0 ≤ D i) (hb : ∀ i X, ‖G i X‖ ≤ D i) :
    MomentBound P (fun i => testAt η d v ξ (t i) Λ (G i))
        (fun i => ENNReal.ofReal (D i)) ∧
    MomentBound P (fun i ω =>
      testAt η d v ξ (t i) Λ (G i) ω - testAt η d v ξ (s i) Λ (G i) ω)
        (fun i => ENNReal.ofReal (D i * Real.sqrt (t i - s i))) := by
  have hw := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).1
  have hm (r : ℝ) (i : I) : Measurable (testAt η d v ξ r Λ (G i)) :=
    measurable_pathTest hw Λ measurable_const measurable_id ((hG i).comp measurable_snd)
  have he (i : I) := scale_test (hD i) (hG i) (hb i)
  have hnorm (p : ℝ) (hp : 1 ≤ p) : ∃ C : ℝ≥0, ∀ i,
      eLpNorm (testAt η d v ξ (t i) Λ (G i)) (ENNReal.ofReal p) P ≤
        ↑C * ENNReal.ofReal (D i) ∧
      eLpNorm (fun ω => testAt η d v ξ (t i) Λ (G i) ω -
        testAt η d v ξ (s i) Λ (G i) ω) (ENNReal.ofReal p) P ≤
        ↑C * ENNReal.ofReal (D i * Real.sqrt (t i - s i)) := by
    obtain ⟨C, hC⟩ := pathFunctionalMoments η d v l hd hv hdl n p T hp hT
    have hΛ : Λ univ ≠ ⊤ := (measure_lt_top Λ univ).ne
    refine ⟨C.toNNReal * (Λ univ).toNNReal, fun i => ?_⟩
    obtain ⟨H, hmH, hbH, heH⟩ := he i
    obtain ⟨h₁, h₂⟩ := (hC Ω P ξ hξ (s i) (t i) (hs i) (hst i) (ht i)).1 Λ H hmH hbH
    have e (r : ℝ) : testAt η d v ξ r Λ (G i) = D i • testAt η d v ξ r Λ H := by
      funext ω
      rw [heH, testAt_const_mul]
      rfl
    simp_rw [e, Pi.smul_apply, smul_eq_mul, ← mul_sub]
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hΛ]
    constructor
    · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (hD i), mul_comm _ (ENNReal.ofReal (D i))]
      exact mul_le_mul' le_rfl (by simpa only [ENNReal.ofNNReal_toNNReal] using h₁)
    · change eLpNorm (D i • (fun ω => testAt η d v ξ (t i) Λ H ω -
        testAt η d v ξ (s i) Λ H ω)) _ _ ≤ _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (hD i), ENNReal.ofReal_mul (hD i),
        mul_left_comm _ (ENNReal.ofReal (D i))]
      refine mul_le_mul' le_rfl (h₂.trans ?_)
      rw [ENNReal.ofReal_mul' (Real.sqrt_nonneg _), ENNReal.ofNNReal_toNNReal]
      exact le_of_eq (by ac_rfl)
  exact ⟨⟨fun i => (hm (t i) i).aestronglyMeasurable, fun p hp =>
    (hnorm p hp).imp fun _ h i => (h i).1⟩,
    ⟨fun i => ((hm (t i) i).sub (hm (s i) i)).aestronglyMeasurable, fun p hp =>
      (hnorm p hp).imp fun _ h i => (h i).2⟩⟩

private theorem uniform_mass_moments (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (μ : Measure Path) [IsProbabilityMeasure μ] {T p : ℝ} (hT : 0 ≤ T) (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (∀ᵐ ω ∂P, 0 < massAt η d v ξ t μ ω) ∧
      eLpNorm (massAt η d v ξ t μ) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C ∧
      eLpNorm (fun ω => (massAt η d v ξ t μ ω)⁻¹) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C ∧
      eLpNorm (fun ω => massAt η d v ξ t μ ω - massAt η d v ξ s μ ω)
        (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * Real.sqrt (t - s)) := by
  obtain ⟨C, hC⟩ := pathFunctionalMoments η d v l hd hv hdl 0 p T hp hT
  exact ⟨C, fun s t hs hst ht => (hC Ω P ξ hξ s t hs hst ht).2 μ inferInstance⟩

public theorem mass_moment_family (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (μ : Measure Path) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 ≤ T)
    {s t : I → ℝ} (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i) (ht : ∀ i, t i ≤ T) :
    (∀ i, ∀ᵐ ω ∂P, 0 < massAt η d v ξ (t i) μ ω) ∧
    MomentBound P (fun i => massAt η d v ξ (t i) μ) (fun _ => 1) ∧
    MomentBound P (fun i ω => (massAt η d v ξ (t i) μ ω)⁻¹) (fun _ => 1) ∧
    MomentBound P (fun i ω => massAt η d v ξ (t i) μ ω - massAt η d v ξ (s i) μ ω)
      (fun i => ENNReal.ofReal (Real.sqrt (t i - s i))) := by
  let M := fun r => massAt η d v ξ r μ
  have hw := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).1
  have hm (r : ℝ) : Measurable (M r) := by
    let J (p : ℝ × Ω) := M p.1 p.2
    have hJ : Measurable J := InterpolationProof.measurable_mass μ hw
    change Measurable (J ∘ Prod.mk r)
    exact hJ.comp measurable_prodMk_left
  have hmom (p : ℝ) (hp : 1 ≤ p) :=
    uniform_mass_moments (η := η) hξ hd hv hdl μ hT hp
  obtain ⟨_, hpos⟩ := hmom 1 le_rfl
  change (∀ i, ∀ᵐ ω ∂P, 0 < M (t i) ω) ∧ MomentBound P (M ∘ t) (fun _ => 1) ∧
    MomentBound P (fun i ω => (M (t i) ω)⁻¹) (fun _ => 1) ∧
    MomentBound P (fun i ω => M (t i) ω - M (s i) ω)
      (fun i => ENNReal.ofReal (Real.sqrt (t i - s i)))
  refine ⟨fun i => (hpos _ _ (hs i) (hst i) (ht i)).1, ⟨fun i => (hm (t i)).aestronglyMeasurable,
    fun p hp => ?_⟩, ⟨fun i => (hm (t i)).inv.aestronglyMeasurable, fun p hp => ?_⟩,
    ⟨fun i => ((hm (t i)).sub (hm (s i))).aestronglyMeasurable, fun p hp => ?_⟩⟩
  · obtain ⟨C, hC⟩ := hmom p hp
    refine ⟨C.toNNReal, fun i => ?_⟩
    rw [mul_one, ENNReal.ofNNReal_toNNReal]
    exact (hC _ _ (hs i) (hst i) (ht i)).2.1
  · obtain ⟨C, hC⟩ := hmom p hp
    refine ⟨C.toNNReal, fun i => ?_⟩
    rw [mul_one, ENNReal.ofNNReal_toNNReal]
    exact (hC _ _ (hs i) (hst i) (ht i)).2.2.1
  · obtain ⟨C, hC⟩ := hmom p hp
    refine ⟨C.toNNReal, fun i => ?_⟩
    rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul' (Real.sqrt_nonneg _)]
    exact (hC _ _ (hs i) (hst i) (ht i)).2.2.2

end KPZ.Foundations.InterpolationMain
