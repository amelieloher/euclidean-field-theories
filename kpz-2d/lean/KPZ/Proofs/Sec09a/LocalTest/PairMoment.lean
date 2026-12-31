module

public import KPZ.Proofs.Sec09a.LocalTest.MatchingEnds
import KPZ.Proofs.Sec09a.LocalTest.PairInteraction
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# The matching test's mixed second moment

The gain in the covariance comes from pairs sharing the two test disks, as in
Step 2 of the proof of Lemma 9.10. The integrals are kept in the extended nonnegative reals
until their finiteness follows from the mixed third moment.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

noncomputable section

private theorem lintegral_pi_two {E : Type*} [MeasurableSpace E] (μ : Fin 2 → Measure E)
    [∀ i, SigmaFinite (μ i)] (F : E × E → ℝ≥0∞) :
    (∫⁻ X, F (X 0, X 1) ∂Measure.pi μ) = ∫⁻ p, F p ∂(μ 0).prod (μ 1) :=
  (measurePreserving_piFinTwo μ).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) F

private theorem pairSumPotential_two (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (x : Fin 2 → Plane) :
    pairSumPotential η d v l x = periodize l (pairPotential η d v) (x 0 - x 1) := by
  have h₀ : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h₁ : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [pairSumPotential, Fin.sum_univ_two, h₀, h₁, Finset.sum_singleton, Finset.sum_empty, add_zero]

private def pairMean (V : Plane → ℝ) (a b : ℝ) (z : (Plane × Plane) × (Plane × Plane)) : ℝ≥0∞ :=
  ∫⁻ p : Path × Path, Removal.interaction V a b (p.1 - p.2)
    ∂(bridge a b z.1.1 z.1.2).prod (bridge a b z.2.1 z.2.2)

private theorem pairMean_eq (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (a b : ℝ)
    (z : Fin 2 → Plane × Plane) :
    (∫⁻ X : Fin 2 → Path, ENNReal.ofReal (Real.exp (∫ q in a..b,
        pairSumPotential η d v l (fun i => X i q)))
      ∂Measure.pi (fun i => bridge a b (z i).1 (z i).2)) =
        pairMean (periodize l (pairPotential η d v)) a b (z 0, z 1) := by
  have he (X : Fin 2 → Path) :
      ENNReal.ofReal (Real.exp (∫ q in a..b, pairSumPotential η d v l (fun i => X i q))) =
        Removal.interaction (periodize l (pairPotential η d v)) a b (X 0 - X 1) := by
    simp only [Removal.interaction, pairSumPotential_two, ContinuousMap.sub_apply]
  rw [lintegral_congr he]
  let _ : ∀ i : Fin 2, SigmaFinite (bridge a b (z i).1 (z i).2) := fun _ => inferInstance
  exact lintegral_pi_two _ (fun p => Removal.interaction (periodize l (pairPotential η d v)) a b (p.1 - p.2))

private theorem pairMoment_identity {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (t : ℝ) (y₁ y₂ x u : Plane) :
    (∫⁻ ω, middleBridgeMass η d v ξ t y₁ y₂ ω * testMass η d v ξ t x u ω ∂P) =
      ∫⁻ z, pairMean (periodize l (pairPotential η d v)) (t + 3 / 8) (t + 5 / 8) z
        ∂(replicaEnds (n := 1) t y₁ y₂ x u 0).prod (replicaEnds (n := 1) t y₁ y₂ x u 1) := by
  have hfin (i : Fin 2) : IsFiniteMeasure (replicaEnds (n := 1) t y₁ y₂ x u i) :=
    replicaEnds_finite t y₁ y₂ x u i
  let _ : ∀ i, SigmaFinite (replicaEnds (n := 1) t y₁ y₂ x u i) := fun i =>
    @IsFiniteMeasure.toSigmaFinite _ _ _ (hfin i)
  have he (ω : Ω) : testMass η d v ξ t x u ω =
      testMass η d v ξ t x u ω ^ (1 : ℕ) := (pow_one _).symm
  calc
    _ = ∫⁻ ω, middleBridgeMass η d v ξ t y₁ y₂ ω * testMass η d v ξ t x u ω ^ (1 : ℕ) ∂P :=
      lintegral_congr fun ω => congrArg (middleBridgeMass η d v ξ t y₁ y₂ ω * ·) (he ω)
    _ = _ := (mixedTestMoment hξ η hd hv hdl 1 t y₁ y₂ x u).trans
      ((lintegral_congr (pairMean_eq η d v l (t + 3 / 8) (t + 5 / 8))).trans
        (lintegral_pi_two _ _))

private theorem one_le_pairMean (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l)
    {a b : ℝ} (hab : a ≤ b) (z : (Plane × Plane) × (Plane × Plane)) :
    1 ≤ pairMean (periodize l (pairPotential η d v)) a b z := by
  unfold pairMean
  have hP (p : Path × Path) :
      (1 : ℝ≥0∞) ≤ Removal.interaction (periodize l (pairPotential η d v)) a b (p.1 - p.2) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.one_le_exp_iff.2
    exact intervalIntegral.integral_nonneg hab fun q _ =>
      (moments_periodized_pairPotential_bounds η hd hv hl hdl _).1
  let μ := (bridge a b z.1.1 z.1.2).prod (bridge a b z.2.1 z.2.2)
  calc
    (1 : ℝ≥0∞) = ∫⁻ _ : Path × Path, 1 ∂μ := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono hP

/-- The nonnegative moment form of the lower covariance bound in equation (9.6). -/
public theorem pairMoment_excess {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {Cw d v : ℝ} (hCw : 1 ≤ Cw)
    (hw : TwoSidedWindow Cw d v) (hdl : ENNReal.ofReal d ≤ l) (t : ℝ) (y₁ y₂ x u : Plane)
    (hx : ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • y₁ + y₂) - x‖ ≤ 1) (hu : ‖(2 : ℝ) • (y₂ - y₁) - u‖ ≤ 1) :
    testEnds x u univ + ENNReal.ofReal (heatLower ^ 6 * Real.pi ^ 3 / (256 * (Cw + 1))) ≤
      ∫⁻ ω, middleBridgeMass η d v ξ t y₁ y₂ ω * testMass η d v ξ t x u ω ∂P := by
  let a := t + 3 / 8
  let b := t + 5 / 8
  have hab : a < b := by dsimp [a, b]; linarith
  have htime : a + 1 / 4 = b := by dsimp [a, b]; ring
  have hl := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  let μ := volume.withDensity (middleEndsDensity (t + 1 / 4) a b (t + 3 / 4) y₁ y₂)
  let ν := testEnds x u
  let D := testDisks x u ×ˢ testDisks x u
  let β := ENNReal.ofReal (heatLower ^ 2 / (256 * (Cw + 1)))
  let V := periodize l (pairPotential η d v)
  have hD : MeasurableSet D := (measurableSet_testDisks x u).prod (measurableSet_testDisks x u)
  have hdist {z z' : Plane × Plane} (hz : z ∈ testDisks x u) (hz' : z' ∈ testDisks x u) :
      ‖z.1 - z'.1‖ ≤ 4 ∧ ‖z.2 - z'.2‖ ≤ 4 := by
    have h₀ : dist z.1 x ≤ 1 := Metric.mem_closedBall.1 hz.1
    have h₀' : dist z'.1 x ≤ 1 := Metric.mem_closedBall.1 hz'.1
    have h₁ : dist z.2 (x + (1 / 4 : ℝ) • u) ≤ 1 := Metric.mem_closedBall.1 hz.2
    have h₁' : dist z'.2 (x + (1 / 4 : ℝ) • u) ≤ 1 := Metric.mem_closedBall.1 hz'.2
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact ⟨(dist_triangle_right _ _ x).trans (by linarith),
      (dist_triangle_right _ _ (x + (1 / 4 : ℝ) • u)).trans (by linarith)⟩
  have hpoint (z : (Plane × Plane) × (Plane × Plane)) :
      1 + D.indicator (fun _ => β) z ≤ pairMean V a b z := by
    by_cases hz : z ∈ D
    · have h := hdist hz.1 hz.2
      have h' := pairInteraction_local_lower η hCw hw hl a z.1.1 z.2.1 z.1.2 z.2.2 h.1 h.2
      rwa [indicator_of_mem hz, ← htime]
    · rw [indicator_of_notMem hz, add_zero]
      exact one_le_pairMean η hw.d_pos hw.v_pos.le hl hdl hab.le z
  have hν :
      (∫⁻ ω, middleBridgeMass η d v ξ t y₁ y₂ ω * testMass η d v ξ t x u ω ∂P) =
        ∫⁻ z, pairMean V a b z ∂μ.prod ν := by
    rw [pairMoment_identity hξ η hw.d_pos hw.v_pos.le hdl t y₁ y₂ x u]
    rfl
  have hμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_middleEnds _ a b _ (by dsimp [a]; linarith) hab (by dsimp [b]; linarith) y₁ y₂
  let _ : IsProbabilityMeasure μ := hμ
  have hvolume := matchingEnds_product_lower t x u y₁ y₂ hx hu
  rw [hν]
  calc
    _ ≤ ν univ + (μ.prod ν) D * β := by
      apply add_le_add_right
      refine le_trans ?_ (mul_le_mul_left hvolume β)
      rw [← ENNReal.ofReal_mul (by positivity [heatLower_pos])]
      apply le_of_eq
      congr 1
      ring
    _ = ∫⁻ z, 1 + D.indicator (fun _ => β) z ∂μ.prod ν := by
      change _ = ∫⁻ z, (1 : ((Plane × Plane) × (Plane × Plane)) → ℝ≥0∞) z +
        D.indicator (fun _ => β) z ∂μ.prod ν
      rw [lintegral_add_left measurable_one]
      simp only [Pi.one_apply]
      have huniv : (μ.prod ν) univ = ν univ := by
        calc
          _ = (μ.prod ν) (univ ×ˢ univ) := by rw [univ_prod_univ]
          _ = _ := by rw [Measure.prod_prod, measure_univ, one_mul]
      rw [lintegral_one, huniv, lintegral_indicator hD, lintegral_const,
        Measure.restrict_apply_univ, mul_comm β]
    _ ≤ _ := lintegral_mono hpoint

end

end KPZ.LocalTest
