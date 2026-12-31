module

public import KPZ.Proofs.Sec09a.LocalTest.TestPaths
public import KPZ.Proofs.Sec09a.LocalTest.ReplicaBridges
public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Sec09a.LocalTest.MixedMoments
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Mixed test moments on the common time interval

This is the path-integral identity of Step 2 of the proof of Lemma 9.10, before multiplying
the three-particle bridge expectation by the free heat factors. Particle zero is the
original bridge. All other particles follow the free test law.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

/-- The mass on the middle half, for fixed ends. -/
@[expose] public noncomputable def middleBridgeMass {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (x y : Plane) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (weight η d v ξ (Icc (t + 1 / 4) (t + 3 / 4)) X ω)
    ∂bridge (t + 1 / 4) (t + 3 / 4) x y

/-- For the replica path law on the central quarter, the distribution of the endpoints
of particle zero is its free two-cut law. Every other endpoint pair has the test law. -/
@[expose] public noncomputable def replicaEnds {n : ℕ} (t : ℝ) (y₁ y₂ x u : Plane)
    (i : Fin (n + 1)) : Measure (Plane × Plane) :=
  if i = 0 then volume.withDensity
    (middleEndsDensity (t + 1 / 4) (t + 3 / 8) (t + 5 / 8) (t + 3 / 4) y₁ y₂)
  else testEnds x u

public theorem replicaEnds_finite {n : ℕ} (t : ℝ) (y₁ y₂ x u : Plane) (i : Fin (n + 1)) :
    IsFiniteMeasure (replicaEnds t y₁ y₂ x u i) := by
  by_cases h : i = 0
  · rw [replicaEnds, ite_eq_left h]
    have := isProbabilityMeasure_middleEnds (t + 1 / 4) (t + 3 / 8) (t + 5 / 8)
      (t + 3 / 4) (by linarith) (by linarith) (by linarith) y₁ y₂
    infer_instance
  · rw [replicaEnds, ite_eq_right h]
    infer_instance

private theorem commonInteraction {n : ℕ} (η : Mollifier) {l : ℝ≥0∞} {d v : ℝ}
    (hd : 0 < d) (hl : 0 < l) {a r s b : ℝ} (har : a ≤ r) (hrs : r ≤ s) (hsb : s ≤ b)
    (X : Fin (n + 1) → Path) :
    let J := fun i : Fin (n + 1) => if i = 0 then Icc a b else Icc r s
    (∑ i, ∑ j ∈ Finset.Ioi i,
      ∫ q in J i ∩ J j, periodize l (pairPotential η d v) (X i q - X j q)) =
      ∫ q in r..s, pairSumPotential η d v l (fun i => X i q) := by
  dsimp only
  have hc (i j : Fin (n + 1)) : Continuous (fun q =>
      periodize l (pairPotential η d v) (X i q - X j q)) :=
    (moments_continuous_periodized_pairPotential η hd hl).comp ((X i).continuous.sub (X j).continuous)
  have hint (i j : Fin (n + 1)) : IntervalIntegrable (fun q =>
      periodize l (pairPotential η d v) (X i q - X j q)) volume r s :=
    (hc i j).intervalIntegrable _ _
  let V := fun (i j : Fin (n + 1)) (q : ℝ) => periodize l (pairPotential η d v) (X i q - X j q)
  change (∑ i, ∑ j ∈ Finset.Ioi i, ∫ q in _ ∩ _, V i j q) =
    ∫ q in r..s, ∑ i, ∑ j ∈ Finset.Ioi i, V i j q
  let U := fun i : Fin (n + 1) => ∑ j ∈ Finset.Ioi i, V i j
  have heq : (fun q => ∑ i, ∑ j ∈ Finset.Ioi i, V i j q) = (fun q => ∑ i, U i q) := by
    funext q
    simp only [U, Finset.sum_apply]
  have hint' (i : Fin (n + 1)) : IntervalIntegrable (U i) volume r s :=
    IntervalIntegrable.sum (Finset.Ioi i) (fun j _ => hint i j)
  rw [heq, intervalIntegral.integral_finsetSum (fun i _ => hint' i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [U, Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj₀ : j ≠ 0 := (Fin.zero_le i).trans_lt (Finset.mem_Ioi.mp hj) |>.ne'
  simp only [ite_eq_right hj₀]
  have hs : (if i = 0 then Icc a b else Icc r s) ∩ Icc r s = Icc r s := by
    split_ifs
    · exact inter_eq_right.mpr (Icc_subset_Icc har hsb)
    · exact inter_self _
  rw [hs, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hrs]

/-- The mixed moment with (n) test paths and one fixed-end original bridge on the middle half. -/
public theorem mixedTestMoment {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (n : ℕ) (t : ℝ) (y₁ y₂ x u : Plane) :
    (∫⁻ ω, middleBridgeMass η d v ξ t y₁ y₂ ω * testMass η d v ξ t x u ω ^ n ∂P) =
      ∫⁻ z : Fin (n + 1) → (Plane × Plane),
        (∫⁻ X : Fin (n + 1) → Path,
            ENNReal.ofReal (Real.exp (∫ r in (t + 3 / 8)..(t + 5 / 8),
              pairSumPotential η d v l (fun i => X i r)))
          ∂Measure.pi (fun i => bridge (t + 3 / 8) (t + 5 / 8) (z i).1 (z i).2))
        ∂Measure.pi (replicaEnds t y₁ y₂ x u) := by
  let a := t + 1 / 4
  let r := t + 3 / 8
  let s := t + 5 / 8
  let b := t + 3 / 4
  have har : a < r := by dsimp [a, r]; linarith
  have hrs : r < s := by dsimp [r, s]; linarith
  have hsb : s < b := by dsimp [s, b]; linarith
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let μ : Fin (n + 1) → Measure Path := fun i =>
    if i = 0 then bridge a b y₁ y₂ else bridgeMixture r s (testEnds x u)
  have hμ (i : Fin (n + 1)) : IsFiniteMeasure (μ i) := by
    unfold μ
    split_ifs <;> infer_instance
  let _ : ∀ i, IsFiniteMeasure (μ i) := hμ
  let J := fun i : Fin (n + 1) => if i = 0 then Icc a b else Icc r s
  have hJ (i : Fin (n + 1)) : MeasurableSet (J i) := by
    unfold J
    split_ifs <;> exact measurableSet_Icc
  have hb (i : Fin (n + 1)) : Bornology.IsBounded (J i) := by
    unfold J
    split_ifs <;> exact Metric.isBounded_Icc _ _
  let f := fun X : Fin (n + 1) → Path =>
    ENNReal.ofReal (Real.exp (∫ q in r..s, pairSumPotential η d v l (fun i => X i q)))
  have hf : Measurable f := Foundations.FeynmanKac.measurable_expIntegral
    (moments_continuous_pairSumPotential η hd hl (n + 1)).measurable r s
  have hsingle (ω : Ω) :
      (∫⁻ X, ENNReal.ofReal (weight η d v ξ (Icc r s) X ω) ∂bridgeMixture r s (testEnds x u)) =
        testMass η d v ξ t x u ω := by
    have hw : Measurable (fun X => ENNReal.ofReal (weight η d v ξ (Icc r s) X ω)) :=
      ENNReal.measurable_ofReal.comp (Foundations.Measurability.measurable_weight_path η hd hv hl
        hξ.measurable_uncurry measurableSet_Icc (Metric.isBounded_Icc _ _) ω)
    rw [lintegral_bridgeMixture _ _ _ hw]
    simp only [testMass, mass, Kernel.const_apply, inter_self, r, s]
  have hP (ω : Ω) :
      (∏ i, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (J i) X ω) ∂μ i) =
        middleBridgeMass η d v ξ t y₁ y₂ ω * testMass η d v ξ t x u ω ^ n := by
    rw [Fin.prod_univ_succ]
    simp only [J, μ, Fin.succ_ne_zero, ite_false, ite_true, hsingle, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, middleBridgeMass, a, b]
  have hstat : (∫⁻ ω, middleBridgeMass η d v ξ t y₁ y₂ ω * testMass η d v ξ t x u ω ^ n ∂P) =
      ∫⁻ X, f X ∂Measure.pi μ := by
    calc
      _ = ∫⁻ ω, ∏ i, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (J i) X ω) ∂μ i ∂P :=
        lintegral_congr fun ω => (hP ω).symm
      _ = _ := (mixed_mass_lintegral hξ η hd hv hdl J hJ hb μ).trans
        (lintegral_congr fun X => congrArg (fun z => ENNReal.ofReal (Real.exp z))
          (commonInteraction η hd hl har.le hrs.le hsb.le X))
  rw [hstat]
  let T (i : Fin (n + 1)) (X : Path) := if i = 0 then Path.clamp r s X else X
  have hT (i : Fin (n + 1)) : Measurable (T i) := by
    classical
    unfold T
    by_cases h : i = 0
    · simp only [h, ite_true]
      exact ContinuousMap.measurable_iff_eval.2 fun q => ContinuousMap.measurable_eval (max r (min s q))
    · simp only [h, ite_false]
      exact measurable_id
  have hT' : Measurable (fun X : Fin (n + 1) → Path => fun i => T i (X i)) :=
    Measurable.of_eval fun i => (hT i).comp (measurable_pi_apply i)
  have hclamp (X : Fin (n + 1) → Path) : f X = f (fun i => T i (X i)) := by
    apply congrArg (fun q => ENNReal.ofReal (Real.exp q))
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hrs.le] at hq
    apply congrArg (pairSumPotential η d v l)
    funext i
    by_cases h : i = 0
    · simp only [T, h, ite_true, Foundations.FeynmanKac.clamp_apply_of_mem _ hq.1 hq.2]
    · simp only [T, h, ite_false]
  have he (i : Fin (n + 1)) : (μ i).map (T i) = bridgeMixture r s (replicaEnds t y₁ y₂ x u i) := by
    by_cases h : i = 0
    · simpa only [μ, T, replicaEnds, h, ite_true] using
        map_middle_eq_bridgeMixture a r s b har hrs hsb y₁ y₂
    · simp only [μ, T, replicaEnds, h, ite_false]
      exact Measure.map_id
  let _ : ∀ i, IsFiniteMeasure (replicaEnds (n := n) t y₁ y₂ x u i) :=
    replicaEnds_finite (n := n) t y₁ y₂ x u
  change (∫⁻ X, f X ∂Measure.pi μ) = _
  calc
    _ = ∫⁻ X, f (fun i => T i (X i)) ∂Measure.pi μ := lintegral_congr hclamp
    _ = ∫⁻ X, f X ∂Measure.pi (fun i => (μ i).map (T i)) := by
      rw [← Measure.pi_map_pi (fun i => (hT i).aemeasurable), lintegral_map hf hT']
    _ = _ := by
      simp only [he]
      exact lintegral_pi_bridgeMixture r s (replicaEnds t y₁ y₂ x u) hf

end KPZ.LocalTest
