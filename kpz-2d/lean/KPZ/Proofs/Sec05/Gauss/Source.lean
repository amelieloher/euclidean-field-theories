module

public import KPZ.Proofs.Sec05.Gauss.PeriodicProduct
public import KPZ.Proofs.Sec05.Gauss.PairMoments
import KPZ.Proofs.Sec05.Gauss.PairMass
import KPZ.Proofs.DiskProblem.Potential
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sanity
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential

/-!
The mass of one pair source and its leading periodized Gaussian value.
The center is the displacement from `c = (m_j-m_i)/r`.
-/

open Filter MeasureTheory ProbabilityTheory Metric WithLp
open scoped ENNReal ContDiff Topology

namespace KPZ

private theorem gauss_potential_nonneg (η : Mollifier) (h : ℝ) {v : ℝ} (hv : 0 ≤ v) (z : Plane) :
    0 ≤ pairPotential η h v z := by
  unfold pairPotential rescale
  exact mul_nonneg hv (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (DiskProblem.diskAutocorr_nonneg _ _))

/-- On the support of a single interaction the corresponding factor is the
uncut disk profile. -/
public theorem gauss_pair_source_product {n : ℕ} {l : ℝ≥0∞} (hl : 2 ≤ l.toReal)
    (η : Mollifier) {h v : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (χ : Plane → ℝ)
    (c : GaussPair n → Plane) (e : GaussPair n) (x : GaussianConfigSpace n) :
    gaussScaledPairPotential η h v l c e x * gaussPairFactor l χ c e x =
      periodize l (fun z => pairPotential η h v z * χ z)
        (gaussPairDisplacement e.1.1 e.1.2 x - c e) := by
  let z := gaussPairDisplacement e.1.1 e.1.2 x - c e
  let w := pairPotential η h v
  have hψ (y : Plane) (hy : 3 / 4 ≤ ‖y‖) : gaussProfileCorrection χ y = 0 :=
    gauss_profileCorrection_zero χ (by linarith)
  have hw (y : Plane) (hy : 3 / 4 ≤ ‖y‖) : w y = 0 :=
    KPZ.ContactSquare.pairPotential_zero_of_lt η hh (by linarith)
  have hF (y : Plane) (hy : 3 / 4 ≤ ‖y‖) : w y * χ y = 0 := by rw [hw y hy, zero_mul]
  change periodize l w z * (1 + periodize l (gaussProfileCorrection χ) z) = _
  rcases gauss_lattice_local_translates hl z with ⟨β, hβ⟩ | hz
  · rw [(gauss_periodize_eq_single hβ hw).eq_of_nhds, (gauss_periodize_eq_single hβ hψ).eq_of_nhds,
      (gauss_periodize_eq_single hβ hF).eq_of_nhds]
    by_cases hclose : ‖z - (β : Plane)‖ ≤ h / 4
    · have hβ : gaussProfileBump (z - β) = 1 :=
        gaussProfileBump.one_of_mem_closedBall (by
          change dist (z - (β : Plane)) 0 ≤ (3 : ℝ) / 8
          rw [dist_zero_right]
          linarith)
      rw [gaussProfileCorrection, hβ, one_mul]
      ring
    · have hzero : w (z - β) = 0 := KPZ.ContactSquare.pairPotential_zero_of_lt η hh (lt_of_not_ge
      hclose)
      rw [hzero, zero_mul, zero_mul]
  · rw [(gauss_periodize_eq_zero hz hw).eq_of_nhds,
      (gauss_periodize_eq_zero hz hF).eq_of_nhds, zero_mul]

private theorem gauss_difference_density_euclidean {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (stdGaussian (GaussianConfigSpace n)).map (gaussPairDisplacement i j) =
      (volume : Measure Plane).withDensity (fun z => ENNReal.ofReal (heatKernel 2 z)) := by
  have ht : Measurable (@toLp 2 (Fin n → Plane)) := by fun_prop
  rw [← gauss_config_toLp n, Measure.map_map (gaussPairDisplacement i j).continuous.measurable ht]
  exact gauss_pair_difference_density hij

/-- The nonnegative mass of one pair source against the configuration Gaussian
has the center value of the periodized Gaussian and a quadratic radius error. -/
public theorem gauss_pair_source_mass :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {l : ℝ≥0∞}, 2 ≤ l → 2 ≤ l.toReal →
      ∀ (η : Mollifier) {h v : ℝ}, 0 < h → h ≤ 1 → 0 ≤ v →
      ∀ {χ : Plane → ℝ}, IsDiskProfile η h v χ → (∀ z, ‖z‖ ≤ 1 → 0 ≤ χ z) →
      ∀ {u : ℝ}, 0 ≤ u → (∫ z, pairPotential η h v z * χ z) = u →
      ∀ (c : GaussPair n → Plane) (e : GaussPair n),
        let f := fun x => gaussScaledPairPotential η h v l c e x * gaussPairFactor l χ c e x
        Integrable f (stdGaussian (GaussianConfigSpace n)) ∧
          (∫ x, f x ∂stdGaussian (GaussianConfigSpace n)) ≤
            u * (periodize l (heatKernel 2) (c e) + C * h ^ 2) := by
  obtain ⟨C, hC, hmass⟩ := gauss_periodized_source_mass
  refine ⟨C, hC, ?_⟩
  intro n l hl₀ hl η h v hh hh₁ hv χ hχ hχ₀ u hu hU c e
  let μ := stdGaussian (GaussianConfigSpace n)
  let D := gaussPairDisplacement e.1.1 e.1.2
  let W (z : Plane) := pairPotential η h v z * χ z
  let f (x : GaussianConfigSpace n) := periodize l W (D x - c e)
  let F (z : Plane) := ENNReal.ofReal (W z)
  have hWm : Continuous W := (DiskProblem.pairPotential_continuous η h v).mul hχ.contDiff.continuous
  have hWs (z : Plane) (hz : h / 4 < ‖z‖) : W z = 0 := by
    unfold W
    rw [KPZ.ContactSquare.pairPotential_zero_of_lt η hh hz, zero_mul]
  have hW₀ (z : Plane) : 0 ≤ W z := by
    by_cases hz : ‖z‖ ≤ h / 4
    · exact mul_nonneg (gauss_potential_nonneg η h hv z) (hχ₀ z (by linarith))
    · rw [hWs z (lt_of_not_ge hz)]
  have hwInt : Integrable W := by
    refine hWm.integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) (h / 4))
    intro z hz
    by_contra hn
    have H : h / 4 < ‖z‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
    exact hz (hWs z H)
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp hWm.measurable
  have hFe (z : Plane) : F (-z) = F z := by
    unfold F W
    congr 1
    unfold pairPotential rescale
    rw [smul_neg, DiskProblem.diskAutocorr_radial η _ (h⁻¹ • z) (norm_neg _),
      hχ.radial _ z (norm_neg _)]
  have hFmass : (∫⁻ z, F z) = ENNReal.ofReal u := by
    rw [← ofReal_integral_eq_lintegral_ofReal hwInt (ae_of_all _ hW₀)]
    exact congrArg ENNReal.ofReal hU
  have hmono (z : Plane) : ENNReal.ofReal (periodize l W z) = ∑' β : lattice l, F (z - β) := by
    simpa only [Real.rpow_one] using gauss_periodized_positive_power hl
      (fun z hz => hWs z (by linarith)) (by norm_num : (0 : ℝ) < 1) z
  have H := hmass hl₀ (-(c e)) hh.le hh₁ hFm hFe
    (fun z hz => by unfold F; rw [hWs z (by linarith), ENNReal.ofReal_zero])
  have hf₀ (x : GaussianConfigSpace n) : 0 ≤ f x := tsum_nonneg fun β => hW₀ _
  have hE : (fun x => gaussScaledPairPotential η h v l c e x * gaussPairFactor l χ c e x) = f :=
    funext (gauss_pair_source_product hl η hh hh₁ χ c e)
  simp only [hE]
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  have hfM : Measurable f := Measurable.tsum (fun β =>
    hWm.measurable.comp ((D.continuous.measurable.sub_const (c e)).sub_const (β : Plane)))
  have hb : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal (periodize l (heatKernel 2) (c e) + C * h ^ 2) * ENNReal.ofReal u := by
    have hm : Measurable (fun z : Plane => ENNReal.ofReal (periodize l W (z - c e))) :=
      by
        simp_rw [hmono]
        exact Measurable.tsum (fun β : lattice l => (ENNReal.measurable_ofReal.comp hWm.measurable).comp
          ((measurable_id.sub_const (c e)).sub_const (β : Plane)))
    change (∫⁻ x, ENNReal.ofReal (periodize l W (D x - c e)) ∂μ) ≤ _
    rw [← lintegral_map hm D.continuous.measurable, gauss_difference_density_euclidean (ne_of_lt e.2)]
    simp_rw [hmono, sub_eq_add_neg, add_comm _ (-(c e))]
    rw [hFmass, neg_neg] at H
    exact H
  have hi : Integrable f μ :=
    ⟨hfM.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf₀)).2
      (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hi.aestronglyMeasurable]
  have hn : 0 ≤ periodize l (heatKernel 2) (c e) + C * h ^ 2 := by
    refine add_nonneg (tsum_nonneg fun β => ?_) (mul_nonneg hC (sq_nonneg _))
    unfold heatKernel
    positivity
  exact (ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne hb).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hn, ENNReal.toReal_ofReal hu, mul_comm])

end KPZ
