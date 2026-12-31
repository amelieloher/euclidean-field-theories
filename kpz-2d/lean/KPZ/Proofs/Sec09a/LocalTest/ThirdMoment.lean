module

public import KPZ.Proofs.Sec09a.LocalTest.TestMomentIdentity
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
public import KPZ.Proofs.Sec09a.LocalTest.MomentPairing
import KPZ.Proofs.Sec09a.LocalTest.SeriesLower
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# The matching test's mixed third moment

Equation (9.6), upper bound, and the three-particle pairing in
Step 2 of the proof of Lemma 9.10. All three bridge densities can use the proposed common
drift. It cancels from each conditional bridge law.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.LocalTest

open Foundations.Measurability

private theorem heatKernel_even (s : ℝ) (z : Plane) :
    heatKernel s (-z) = heatKernel s z := by simp only [heatKernel, norm_neg]

private theorem π_mul_testEndsDensity (x u : Plane) (z : Plane × Plane) :
    ENNReal.ofReal Real.pi * testEndsDensity x u z =
      (Metric.closedBall x 1).indicator 1 z.1 *
        (Metric.closedBall (x + (1 / 4 : ℝ) • u) 1).indicator 1 z.2 *
        ENNReal.ofReal (heatKernel (1 / 4) (z.2 - z.1 - (1 / 4 : ℝ) • u)) := by
  unfold testEndsDensity
  let h := heatKernel (1 / 4) (z.2 - z.1 - (1 / 4 : ℝ) • u)
  have he : ENNReal.ofReal Real.pi * ENNReal.ofReal (h / Real.pi) = ENNReal.ofReal h := by
    rw [← ENNReal.ofReal_mul Real.pi_pos.le]
    congr 1
    field_simp [Real.pi_ne_zero]
  let a := (Metric.closedBall x 1).indicator (1 : Plane → ℝ≥0∞) z.1
  let b := (Metric.closedBall (x + (1 / 4 : ℝ) • u) 1).indicator (1 : Plane → ℝ≥0∞) z.2
  change ENNReal.ofReal Real.pi * (a * b * ENNReal.ofReal (h / Real.pi)) = a * b * ENNReal.ofReal h
  rw [show ENNReal.ofReal Real.pi * (a * b * ENNReal.ofReal (h / Real.pi)) =
    a * b * (ENNReal.ofReal Real.pi * ENNReal.ofReal (h / Real.pi)) by ac_rfl, he]

public theorem outerMiddleDensity (t : ℝ) (y₁ y₂ u : Plane) (z : Plane × Plane) :
    ENNReal.ofReal (heatKernel (1 / 2) (y₂ - y₁ - (1 / 2 : ℝ) • u)) *
      middleEndsDensity (t + 1 / 4) (t + 3 / 8) (t + 5 / 8) (t + 3 / 4) y₁ y₂ z =
      ENNReal.ofReal (heatKernel (1 / 8) (z.1 - (y₁ + (1 / 8 : ℝ) • u))) *
        ENNReal.ofReal (heatKernel (1 / 8) (z.2 - (y₂ - (1 / 8 : ℝ) • u))) *
        ENNReal.ofReal (heatKernel (1 / 4) (z.2 - z.1 - (1 / 4 : ℝ) • u)) := by
  have h := two_cut_density_drift (a := 1 / 8) (b := 1 / 4) (c := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) y₁ z.1 z.2 y₂ u
  unfold middleEndsDensity
  rw [show t + 3 / 8 - (t + 1 / 4) = 1 / 8 by ring, show t + 5 / 8 - (t + 3 / 8) = 1 / 4 by ring,
    show t + 3 / 4 - (t + 5 / 8) = 1 / 8 by ring, show t + 3 / 4 - (t + 1 / 4) = 1 / 2 by ring]
  rw [show z.1 - (y₁ + (1 / 8 : ℝ) • u) = z.1 - y₁ - (1 / 8 : ℝ) • u by abel,
    show z.2 - (y₂ - (1 / 8 : ℝ) • u) = -(y₂ - z.2 - (1 / 8 : ℝ) • u) by abel,
    heatKernel_even]
  rw [mul_right_comm (ENNReal.ofReal (heatKernel (1 / 8) (z.1 - y₁ - (1 / 8 : ℝ) • u)))]
  simpa only [show (1 / 8 + 1 / 4 + 1 / 8 : ℝ) = 1 / 2 by norm_num] using h

private theorem measurable_bridgeIntegral {n : ℕ} (a b : ℝ)
    {F : (Fin n → Path) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun z : Fin n → Plane × Plane =>
      ∫⁻ X, F X ∂Measure.pi (fun i => bridge a b (z i).1 (z i).2)) := by
  let T (p : (Fin n → Plane × Plane) × (Fin n → C(I, Plane))) :=
    fun i => bridgePath a b (p.1 i).1 (p.1 i).2 (p.2 i)
  have hT : Measurable T := by
    refine Measurable.of_eval fun i => ?_
    have h₁ : Measurable (fun p : (Fin n → Plane × Plane) × (Fin n → C(I, Plane)) => p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have h₂ : Measurable (fun p : (Fin n → Plane × Plane) × (Fin n → C(I, Plane)) => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (measurable_bridgePath a b).comp (h₁.prodMk h₂)
  have he (z : Fin n → Plane × Plane) :
      (∫⁻ X, F X ∂Measure.pi (fun i => bridge a b (z i).1 (z i).2)) =
        ∫⁻ w, F (T (z, w)) ∂Measure.pi (fun _ : Fin n => stdBridge) :=
    Foundations.FeynmanKac.lintegral_pi_bridge a b _ _ hF
  have hFT : Measurable (fun p => F (T p)) := hF.comp hT
  exact (funext he).symm ▸ hFT.lintegral_prod_right'

public theorem measurable_bridgeExp {n : ℕ} (a b : ℝ) {V : (Fin n → Plane) → ℝ}
    (hV : Measurable V) :
    Measurable (fun z : Fin n → Plane × Plane =>
      ∫⁻ X, ENNReal.ofReal (Real.exp (∫ r in a..b, V (fun i => X i r)))
        ∂Measure.pi (fun i => bridge a b (z i).1 (z i).2)) :=
  measurable_bridgeIntegral a b (Foundations.FeynmanKac.measurable_expIntegral hV a b)

private theorem threeMoments_density (t : ℝ) (y₁ y₂ x u : Plane) (z : Fin 3 → Plane × Plane) :
    ENNReal.ofReal (heatKernel (1 / 2) (y₂ - y₁ - (1 / 2 : ℝ) • u)) *
      ENNReal.ofReal Real.pi ^ 2 *
        (∏ i : Fin 3, (![middleEndsDensity (t + 1 / 4) (t + 3 / 8) (t + 5 / 8)
              (t + 3 / 4) y₁ y₂, testEndsDensity x u, testEndsDensity x u] i) (z i)) =
      (heatDiskData (y₁ + (1 / 8 : ℝ) • u) x (fun i => (z i).1)) *
        (heatDiskData (y₂ - (1 / 8 : ℝ) • u) (x + (1 / 4 : ℝ) • u) (fun i => (z i).2)) *
        ∏ i : Fin 3, ENNReal.ofReal (heatKernel (1 / 4) ((z i).2 - (z i).1 - (1 / 4 : ℝ) • u)) := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three, pow_two]
  change _ * (_ * _) * (middleEndsDensity _ _ _ _ _ _ (z 0) *
    testEndsDensity x u (z 1) * testEndsDensity x u (z 2)) = _
  calc
    _ = (ENNReal.ofReal (heatKernel (1 / 2) (y₂ - y₁ - (1 / 2 : ℝ) • u)) *
          middleEndsDensity (t + 1 / 4) (t + 3 / 8) (t + 5 / 8) (t + 3 / 4) y₁ y₂ (z 0)) *
        (ENNReal.ofReal Real.pi * testEndsDensity x u (z 1)) *
        (ENNReal.ofReal Real.pi * testEndsDensity x u (z 2)) := by ac_rfl
    _ = _ := by
      rw [outerMiddleDensity, π_mul_testEndsDensity, π_mul_testEndsDensity]
      dsimp only [heatDiskData]
      ac_rfl

private theorem lintegral_pair_data {n : ℕ} (f g : (Fin n → Plane) → ℝ≥0∞)
    (K : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hK : Measurable (Function.uncurry K)) :
    (∫⁻ z : Fin n → Plane × Plane,
        f (fun i => (z i).1) * (K (fun i => (z i).1) (fun i => (z i).2) * g (fun i => (z i).2))) =
      ∫⁻ a, f a * ∫⁻ b, K a b * g b := by
  let F := fun p : (Fin n → Plane) × (Fin n → Plane) => f p.1 * (K p.1 p.2 * g p.2)
  have he : (∫⁻ z : Fin n → Plane × Plane, F (fun i => (z i).1, fun i => (z i).2)) =
      ∫⁻ p, F p ∂(volume.prod volume) :=
    (volume_measurePreserving_arrowProdEquivProdArrow Plane Plane (Fin n)).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _) F
  have hKG : Measurable (Function.uncurry (fun a b => K a b * g b)) := hK.mul (hg.comp measurable_snd)
  have hF : Measurable F := (hf.comp measurable_fst).mul hKG
  change (∫⁻ z : Fin n → Plane × Plane, F (fun i => (z i).1, fun i => (z i).2)) = _
  rw [he, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun a => ?_
  have hsection : Measurable (fun b => K a b * g b) := hKG.comp measurable_prodMk_left
  exact lintegral_const_mul (f a) hsection

private theorem replicaEnds_three_density (t : ℝ) (y₁ y₂ x u : Plane) :
    Measure.pi (replicaEnds (n := 2) t y₁ y₂ x u) =
      volume.withDensity (fun z => ∏ i : Fin 3,
        (![middleEndsDensity (t + 1 / 4) (t + 3 / 8) (t + 5 / 8) (t + 3 / 4) y₁ y₂,
          testEndsDensity x u, testEndsDensity x u] i) (z i)) := by
  let r := t + 3 / 8
  let s := t + 5 / 8
  let ρ := ![middleEndsDensity (t + 1 / 4) r s (t + 3 / 4) y₁ y₂, testEndsDensity x u, testEndsDensity x u]
  have hρ (i : Fin 3) : Measurable (ρ i) := by
    fin_cases i
    · exact measurable_middleEndsDensity _ _ _ _ _ _
    · exact measurable_testEndsDensity _ _
    · exact measurable_testEndsDensity _ _
  have hη (i : Fin 3) : replicaEnds t y₁ y₂ x u i = volume.withDensity (ρ i) := by
    fin_cases i
    · rfl
    · change replicaEnds t y₁ y₂ x u (1 : Fin 3) = volume.withDensity (testEndsDensity x u)
      rw [replicaEnds, ite_eq_right (by decide : (1 : Fin 3) ≠ 0), testEnds_eq_withDensity]
    · change replicaEnds t y₁ y₂ x u (2 : Fin 3) = volume.withDensity (testEndsDensity x u)
      rw [replicaEnds, ite_eq_right (by decide : (2 : Fin 3) ≠ 0), testEnds_eq_withDensity]
  have hfin (i : Fin 3) : IsFiniteMeasure (volume.withDensity (ρ i)) :=
    hη i ▸ replicaEnds_finite t y₁ y₂ x u i
  let _ : ∀ i, IsFiniteMeasure (volume.withDensity (ρ i)) := hfin
  have hπ : Measure.pi (replicaEnds (n := 2) t y₁ y₂ x u) =
      Measure.pi (fun i => volume.withDensity (ρ i)) := congrArg Measure.pi (funext hη)
  calc
    _ = _ := hπ
    _ = _ := by
      rw [volume_pi]
      exact pi_withDensity (fun _ => volume) ρ hρ

private theorem thirdMoment_pointwise (V : (Fin 3 → Plane) → ℝ) (hV : Measurable V)
    (t : ℝ) (y₁ y₂ x u : Plane) (z : Fin 3 → Plane × Plane) :
    let r := t + 3 / 8
    let s := t + 5 / 8
    let ρ := ![middleEndsDensity (t + 1 / 4) r s (t + 3 / 4) y₁ y₂, testEndsDensity x u, testEndsDensity x u]
    let G := fun z : Fin 3 → Plane × Plane =>
      ∫⁻ X, ENNReal.ofReal (Real.exp (∫ q in r..s, V (fun i => X i q)))
        ∂Measure.pi (fun i => bridge r s (z i).1 (z i).2)
    ENNReal.ofReal (heatKernel (1 / 2) (y₂ - y₁ - (1 / 2 : ℝ) • u)) * ENNReal.ofReal Real.pi ^ 2 *
        ((∏ i, ρ i (z i)) * G z) =
      heatDiskData (y₁ + (1 / 8 : ℝ) • u) x (fun i => (z i).1) *
        (feynmanKacKernel V (fun _ : Fin 3 => u) (1 / 4) (fun i => (z i).1) (fun i => (z i).2) *
          heatDiskData (y₂ - (1 / 8 : ℝ) • u) (x + (1 / 4 : ℝ) • u) (fun i => (z i).2)) := by
  intro r s ρ G
  have hg₀ := Foundations.FeynmanKac.lintegral_exp_shift hV r s (fun i => (z i).1) (fun i => (z i).2)
  have htime : s - r = 1 / 4 := by dsimp [s, r]; ring
  rw [htime] at hg₀
  change G z = _ at hg₀
  unfold feynmanKacKernel
  rw [← mul_assoc, threeMoments_density, hg₀]
  ac_rfl

private theorem lintegral_weighted_pairing {n : ℕ} (μ : Measure (Fin n → Plane × Plane))
    (A : ℝ≥0∞) (D G : (Fin n → Plane × Plane) → ℝ≥0∞)
    (f g : (Fin n → Plane) → ℝ≥0∞)
    (K : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞)
    (hμ : μ = volume.withDensity D) (hD : Measurable D) (hG : Measurable G)
    (hf : Measurable f) (hg : Measurable g) (hK : Measurable (Function.uncurry K))
    (he : ∀ z, A * (D z * G z) =
      f (fun i => (z i).1) * (K (fun i => (z i).1) (fun i => (z i).2) * g (fun i => (z i).2))) :
    A * (∫⁻ z, G z ∂μ) = ∫⁻ a, f a * ∫⁻ b, K a b * g b := by
  calc
    _ = A * (∫⁻ z, G z ∂volume.withDensity D) :=
      congrArg (fun ν : Measure (Fin n → Plane × Plane) => A * ∫⁻ z, G z ∂ν) hμ
    _ = A * (∫⁻ z, (D * G) z) :=
      congrArg (A * ·) (lintegral_withDensity_eq_lintegral_mul _ hD hG)
    _ = (∫⁻ z, A * (D * G) z) := (lintegral_const_mul A (hD.mul hG)).symm
    _ = (∫⁻ z : Fin n → Plane × Plane,
          f (fun i => (z i).1) * (K (fun i => (z i).1) (fun i => (z i).2) * g (fun i => (z i).2))) :=
      lintegral_congr he
    _ = _ := lintegral_pair_data f g K hf hg hK

private theorem measurable_threeDensity (t : ℝ) (y₁ y₂ x u : Plane) :
    Measurable (fun z : Fin 3 → Plane × Plane => ∏ i : Fin 3,
        (![middleEndsDensity (t + 1 / 4) (t + 3 / 8) (t + 5 / 8) (t + 3 / 4) y₁ y₂,
          testEndsDensity x u, testEndsDensity x u] i) (z i)) := by
  refine Finset.measurable_prod _ fun i _ => Measurable.comp ?_ (measurable_pi_apply i)
  fin_cases i
  · exact measurable_middleEndsDensity _ _ _ _ _ _
  · exact measurable_testEndsDensity _ _
  · exact measurable_testEndsDensity _ _

private theorem measurable_feynmanKac_fixed (V : (Fin 3 → Plane) → ℝ)
    (hV : Measurable V) (u : Plane) :
    Measurable (fun p : (Fin 3 → Plane) × (Fin 3 → Plane) =>
      feynmanKacKernel (n := 3) V (fun _ : Fin 3 => u) (1 / 4) p.1 p.2) := by
  let E := (Fin 3 → Plane) × (Fin 3 → Plane)
  let e (p : E) (i : Fin 3) := (p.1 i, p.2 i)
  have he : Measurable e := by
    refine Measurable.of_eval fun i => ?_
    exact ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hheat : Measurable (fun p : E =>
      ∏ i : Fin 3, ENNReal.ofReal (heatKernel (1 / 4) (p.2 i - p.1 i - (1 / 4 : ℝ) • u))) := by
    refine Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp ?_
    have hx : Measurable (fun p : E => p.1 i) := (measurable_pi_apply i).comp measurable_fst
    have hy : Measurable (fun p : E => p.2 i) := (measurable_pi_apply i).comp measurable_snd
    exact resolvent_measurable_heatKernel.comp
      (measurable_const.prodMk ((hy.sub hx).sub measurable_const))
  have hexp := (measurable_bridgeExp 0 (1 / 4) hV).comp he
  exact hheat.mul hexp

private theorem thirdMoment_end_pairing (V : (Fin 3 → Plane) → ℝ) (hV : Measurable V)
    (t : ℝ) (y₁ y₂ x u : Plane) :
    ENNReal.ofReal (heatKernel (1 / 2) (y₂ - y₁ - (1 / 2 : ℝ) • u)) *
      ENNReal.ofReal Real.pi ^ 2 *
      (∫⁻ z : Fin 3 → Plane × Plane,
        (∫⁻ X : Fin 3 → Path,
            ENNReal.ofReal (Real.exp (∫ r in (t + 3 / 8)..(t + 5 / 8),
              V (fun i => X i r)))
          ∂Measure.pi (fun i => bridge (t + 3 / 8) (t + 5 / 8) (z i).1 (z i).2))
        ∂Measure.pi (replicaEnds t y₁ y₂ x u)) =
        ∫⁻ a, heatDiskData (y₁ + (1 / 8 : ℝ) • u) x a * ∫⁻ b,
          feynmanKacKernel V (fun _ : Fin 3 => u) (1 / 4) a b *
          heatDiskData (y₂ - (1 / 8 : ℝ) • u) (x + (1 / 4 : ℝ) • u) b := by
  let r := t + 3 / 8
  let s := t + 5 / 8
  let ρ := ![middleEndsDensity (t + 1 / 4) r s (t + 3 / 4) y₁ y₂, testEndsDensity x u, testEndsDensity x u]
  have hp : Measurable (fun z : Fin 3 → Plane × Plane => ∏ i, ρ i (z i)) :=
    measurable_threeDensity t y₁ y₂ x u
  let G := fun z : Fin 3 → Plane × Plane =>
    ∫⁻ X, ENNReal.ofReal (Real.exp (∫ q in r..s, V (fun i => X i q)))
      ∂Measure.pi (fun i => bridge r s (z i).1 (z i).2)
  have hG : Measurable G := measurable_bridgeExp r s hV
  let A := ENNReal.ofReal (heatKernel (1 / 2) (y₂ - y₁ - (1 / 2 : ℝ) • u)) * ENNReal.ofReal Real.pi ^ 2
  let D := fun z : Fin 3 → Plane × Plane => ∏ i, ρ i (z i)
  let K := feynmanKacKernel V (fun _ : Fin 3 => u) (1 / 4)
  let f := heatDiskData (y₁ + (1 / 8 : ℝ) • u) x
  let g := heatDiskData (y₂ - (1 / 8 : ℝ) • u) (x + (1 / 4 : ℝ) • u)
  have hK : Measurable (Function.uncurry K) := measurable_feynmanKac_fixed V hV u
  have hdens : Measure.pi (replicaEnds (n := 2) t y₁ y₂ x u) = volume.withDensity D :=
    replicaEnds_three_density t y₁ y₂ x u
  change A * (∫⁻ z, G z ∂Measure.pi (replicaEnds (n := 2) t y₁ y₂ x u)) =
    ∫⁻ a, f a * ∫⁻ b, K a b * g b
  exact lintegral_weighted_pairing _ A D G f g K hdens hp hG
    (measurable_heatDiskData _ _) (measurable_heatDiskData _ _) hK
    (thirdMoment_pointwise V hV t y₁ y₂ x u)

/-- The drifted version of equation (9.6)'s three-particle pairing, before division
by the free heat density. -/
public theorem thirdMoment_pairing {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (t : ℝ) (y₁ y₂ x u : Plane) :
    ENNReal.ofReal (heatKernel (1 / 2) (y₂ - y₁ - (1 / 2 : ℝ) • u)) *
      ENNReal.ofReal Real.pi ^ 2 *
      (∫⁻ ω, middleBridgeMass η d v ξ t y₁ y₂ ω * testMass η d v ξ t x u ω ^ 2 ∂P) =
        ∫⁻ a, heatDiskData (y₁ + (1 / 8 : ℝ) • u) x a * ∫⁻ b,
          feynmanKacKernel (pairSumPotential η d v l) (fun _ : Fin 3 => u) (1 / 4) a b *
          heatDiskData (y₂ - (1 / 8 : ℝ) • u) (x + (1 / 4 : ℝ) • u) b := by
  rw [mixedTestMoment hξ η hd hv hdl 2 t y₁ y₂ x u]
  exact thirdMoment_end_pairing (pairSumPotential η d v l)
    (moments_continuous_pairSumPotential η hd ((ENNReal.ofReal_pos.2 hd).trans_le hdl) 3).measurable
    t y₁ y₂ x u

end KPZ.LocalTest
