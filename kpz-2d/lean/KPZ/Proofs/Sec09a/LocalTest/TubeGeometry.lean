module

public import KPZ.Proofs.Sec09a.LocalTest.TestPaths
public import KPZ.Proofs.Sec09a.LocalTest.ReplicaBridges
public import KPZ.Proofs.Sec09a.LocalTest.TorusPacking
import KPZ.Proofs.Foundations.BridgeTail
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.Resolvent.Weight

/-!
# Moving tubes for the local test

Step 4 of the proof of Lemma 9.10. Tubes with the same velocity
have disjoint noise regions when their initial centres are sufficiently separated.
A free test leaves its tube only when its standard bridge has a large fluctuation.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.LocalTest

/-- The tube of radius (R/4) about the test line, on its active interval. -/
@[expose] public noncomputable def testTube (t : ℝ) (x u : Plane) (R : ℝ) : Set Path :=
  {X | ∀ q ∈ Icc (t + 3 / 8) (t + 5 / 8), X q ∈ Metric.closedBall (x + (q - (t + 3 / 8)) • u) (R / 4)}

/-- The noise region of the moving tube enlarged by the support radius of the mollifier. -/
@[expose] public noncomputable def tubeRegion (l : ℝ≥0∞) (d t : ℝ) (x u : Plane) (R : ℝ) :
    Set (ℝ × Plane) :=
  {p | p.1 ∈ Icc (t + 3 / 8) (t + 5 / 8) ∧
    torusNorm l (p.2 - (x + (p.1 - (t + 3 / 8)) • u)) ≤ R / 4 + d / 8}

public theorem measurableSet_testTube (t : ℝ) (x u : Plane) (R : ℝ) :
    MeasurableSet (testTube t x u R) := by
  have he : testTube t x u R = ⋂ q ∈ Icc (t + 3 / 8) (t + 5 / 8),
      (fun X : Path => X q) ⁻¹' Metric.closedBall (x + (q - (t + 3 / 8)) • u) (R / 4) := by
    ext X
    simp only [testTube, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [he]
  exact (isClosed_iInter fun q => isClosed_iInter fun _ =>
    Metric.isClosed_closedBall.preimage (continuous_eval.comp (continuous_id.prodMk continuous_const))).measurableSet

/-- Bridge weight locality places the confined test in the enlarged region. -/
public theorem tube_locality_subset (l : ℝ≥0∞) (d t : ℝ) (x u : Plane) (R : ℝ) :
    {p : ℝ × Plane | p.1 ∈ Icc (t + 3 / 8) (t + 5 / 8) ∧
      ∃ z ∈ Metric.closedBall (x + (p.1 - (t + 3 / 8)) • u) (R / 4),
        torusNorm l (p.2 - z) ≤ d / 8} ⊆ tubeRegion l d t x u R := by
  rintro p ⟨hp, z, hz, hz'⟩
  let c := x + (p.1 - (t + 3 / 8)) • u
  change p.1 ∈ Icc _ _ ∧ torusNorm l (p.2 - c) ≤ R / 4 + d / 8
  refine ⟨hp, ?_⟩
  have hnorm : torusNorm l (z - c) ≤ ‖z - c‖ := by
    unfold torusNorm
    rw [← dist_zero_right (z - c)]
    exact Metric.infDist_le_dist_of_mem (x := z - c) (zero_mem_lattice l)
  have hz₀ : ‖z - c‖ ≤ R / 4 := Metric.mem_closedBall.1 hz
  calc
    _ ≤ torusNorm l (p.2 - z) + torusNorm l (z - c) := by
      simpa only [sub_add_sub_cancel] using local_torusNorm_add_le l (p.2 - z) (z - c)
    _ ≤ _ := by linarith [hnorm.trans hz₀]

/-- At the same velocity the distance between the moving centres is their initial distance. -/
public theorem tubeRegion_disjoint (l : ℝ≥0∞) {d : ℝ} (hd : d ≤ 1) (t : ℝ)
    (x x' u : Plane) {R : ℝ} (hR : 8 ≤ R) (hsep : R ≤ torusNorm l (x - x')) :
    Disjoint (tubeRegion l d t x u R) (tubeRegion l d t x' u R) := by
  refine Set.disjoint_left.2 fun p hp hp' => ?_
  let c := x + (p.1 - (t + 3 / 8)) • u
  let c' := x' + (p.1 - (t + 3 / 8)) • u
  have h := local_torusNorm_add_le l (c - p.2) (p.2 - c')
  have he : c - p.2 + (p.2 - c') = x - x' := by dsimp [c, c']; abel
  rw [he, show c - p.2 = -(p.2 - c) by abel, resolvent_torusNorm_neg] at h
  have h₁ : torusNorm l (p.2 - c) ≤ R / 4 + d / 8 := hp.2
  have h₂ : torusNorm l (p.2 - c') ≤ R / 4 + d / 8 := hp'.2
  linarith

private theorem path_stays_of_stdBridge_bound {t R : ℝ} (hR : 8 ≤ R)
    {x u z w : Plane} (hz : z ∈ Metric.closedBall x 1)
    (hw : w ∈ Metric.closedBall (x + (1 / 4 : ℝ) • u) 1) (b : C(I, Plane))
    (hb : ∀ a : I, ‖b a‖ < R / 4) :
    bridgePath (t + 3 / 8) (t + 5 / 8) z w b ∈ testTube t x u R := by
  let r := t + 3 / 8
  let s := t + 5 / 8
  have htime : s - r = 1 / 4 := by dsimp [r, s]; ring
  have hz' : ‖z - x‖ ≤ 1 := Metric.mem_closedBall.1 hz
  have hw' : ‖w - (x + (1 / 4 : ℝ) • u)‖ ≤ 1 := Metric.mem_closedBall.1 hw
  change ∀ q ∈ Icc r s, bridgePath r s z w b q ∈ Metric.closedBall (x + (q - r) • u) (R / 4)
  intro q hq
  let θ := Set.projIcc 0 1 zero_le_one ((q - r) / (s - r))
  have hθ : (θ : ℝ) = (q - r) / (s - r) := by
    have hp : (q - r) / (s - r) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hq.1) (by linarith),
        (div_le_one (by linarith : 0 < s - r)).2 (by linarith [hq.2])⟩
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hp)
  have hθmul : (θ : ℝ) * (1 / 4) = q - r := by rw [hθ, htime]; ring
  have hsqrt : Real.sqrt (s - r) = 1 / 2 := by
    rw [htime, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num)]
  have he : bridgePath r s z w b q - (x + (q - r) • u) =
      (1 - (θ : ℝ)) • (z - x) + (θ : ℝ) • (w - (x + (1 / 4 : ℝ) • u)) +
        (1 / 2 : ℝ) • b θ := by
    change z + (θ : ℝ) • (w - z) + Real.sqrt (s - r) • b θ - (x + (q - r) • u) = _
    rw [hsqrt, ← hθmul]
    module
  have ha₀ : 0 ≤ (θ : ℝ) := θ.2.1
  have ha₁ : (θ : ℝ) ≤ 1 := θ.2.2
  have hnorm : ‖(1 - (θ : ℝ)) • (z - x) + (θ : ℝ) • (w - (x + (1 / 4 : ℝ) • u))‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha₁), Real.norm_of_nonneg ha₀]
    linarith [mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr ha₁), mul_le_mul_of_nonneg_left hw' ha₀]
  rw [Metric.mem_closedBall, dist_eq_norm, he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith [hb θ]

/-- The free test's probability of leaving the moving tube has a Gaussian bound. -/
public theorem testTube_escape :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (t : ℝ) (x u : Plane) (R : ℝ), 8 ≤ R →
      bridgeMixture (t + 3 / 8) (t + 5 / 8) (testEnds x u) (testTube t x u R)ᶜ ≤
        ENNReal.ofReal (C * Real.exp (-c * R ^ 2)) := by
  obtain ⟨C, c, hc, htail⟩ := Foundations.stdBridgeTail
  refine ⟨max C 1, c / 16, zero_lt_one.trans_le (le_max_right _ _), by positivity, ?_⟩
  intro t x u R hR
  let B : Set C(I, Plane) := {b | ∃ a : I, R / 4 ≤ ‖b a‖}
  let D := Metric.closedBall x 1 ×ˢ Metric.closedBall (x + (1 / 4 : ℝ) • u) 1
  let ν := testEnds x u
  let F := fun p : (Plane × Plane) × C(I, Plane) =>
    bridgePath (t + 3 / 8) (t + 5 / 8) p.1.1 p.1.2 p.2
  have hF : Measurable F := Foundations.Measurability.measurable_bridgePath _ _
  have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet.prod
    Metric.isClosed_closedBall.measurableSet
  have hae : ∀ᵐ z ∂ν, z ∈ D := by
    change ∀ᵐ z ∂testEnds x u, z ∈ D
    rw [testEnds, Measure.prod_restrict]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hD)
  have hp : ∀ᵐ p ∂ν.prod stdBridge, p.1 ∈ D :=
    (Measure.quasiMeasurePreserving_fst).ae hae
  rw [bridgeMixture, Measure.map_apply hF (measurableSet_testTube _ _ _ _).compl]
  calc
    _ ≤ (ν.prod stdBridge) (univ ×ˢ B) := by
      apply measure_mono_ae
      filter_upwards [hp] with p hp hp'
      refine ⟨Set.mem_univ _, ?_⟩
      by_contra hb
      exact hp' (path_stays_of_stdBridge_bound hR hp.1 hp.2 p.2
        (fun a => lt_of_not_ge (fun h => hb ⟨a, h⟩)))
    _ ≤ stdBridge B := by rw [Measure.prod_prod]; exact mul_le_of_le_one_left' (testEnds_le_one x u)
    _ ≤ _ := by
      refine (htail (R / 4) (by positivity)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [show -c * (R / 4) ^ 2 = -(c / 16) * R ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end KPZ.LocalTest
