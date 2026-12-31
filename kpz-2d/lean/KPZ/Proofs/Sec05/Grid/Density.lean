module

import KPZ.Proofs.Common.Autocorrelation
public import KPZ.Statements.Sec05.Grid
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sanity

/-!
# A lower bound for the periodized pair density

The autocorrelation is uniformly positive on a neighborhood of zero, as used in
the proof of Lemma 5.9.
-/

open MeasureTheory
open scoped ENNReal Convolution

namespace KPZ

public theorem grid_periodized_density_lower (η : Mollifier) :
    ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (l : ℝ≥0∞) (h : ℝ), 0 < h → ∀ x : Plane, torusNorm l x < r * h →
        c / h ^ 2 ≤ periodize l (rescale h η.autocorr) x := by
  have hc := KPZ.autocorr_zero_pos η
  have hcont : Continuous η.autocorr := by
    have he : rescale 1 η.autocorr = η.autocorr := by
      funext x
      simp only [rescale, inv_one, one_pow, one_mul, one_smul]
    rw [← he]
    exact
      resolvent_continuous_rescale_autocorr η 1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const hcont) (0 : Plane) (show η.autocorr 0 / 2 < η.autocorr 0 by linarith)
  refine ⟨r, hr, η.autocorr 0 / 2, by positivity, ?_⟩
  intro l h hh x hx
  obtain ⟨β, hβ, hb⟩ := (Metric.infDist_lt_iff ⟨0, zero_mem_lattice l⟩).mp hx
  have hn : ‖h⁻¹ • (x - β)‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), ← div_eq_inv_mul,
      div_lt_iff₀ hh]
    exact (dist_eq_norm x β).symm ▸ hb
  have hp : η.autocorr 0 / 2 < η.autocorr (h⁻¹ • (x - β)) :=
    hball (by simpa only [Metric.mem_ball, dist_zero_right] using hn)
  calc
    η.autocorr 0 / 2 / h ^ 2 ≤ rescale h η.autocorr (x - β) := by
      rw [rescale, div_eq_mul_inv (η.autocorr 0 / 2), mul_comm (η.autocorr 0 / 2)]
      exact mul_le_mul_of_nonneg_left hp.le (inv_nonneg.mpr (sq_nonneg h))
    _ ≤ periodize l (rescale h η.autocorr) x :=
      (resolvent_summable_autocorr η hh x).le_tsum ⟨β, hβ⟩
        (fun _ _ => resolvent_rescale_autocorr_nonneg η _)

open scoped BigOperators

/-- The diagonal rectangles of a finite measurable mesh give a lower bound for
the pair-density integral. -/
public theorem grid_sum_sq_mass_le {ι : Type*} (I : Finset ι) (Q : ι → Set Plane)
    (hQ : ∀ i ∈ I, MeasurableSet (Q i))
    (hdisj : Set.PairwiseDisjoint (↑I : Set ι) Q)
    (η : Mollifier) {l : ℝ≥0∞} {h : ℝ} (hh : 0 < h) (hl : 1 ≤ l) (hh₁ : h ≤ 1)
    (A : Measure Plane) [IsFiniteMeasure A] {k : ℝ}
    (hk : ∀ i ∈ I, ∀ y ∈ Q i, ∀ z ∈ Q i,
      k ≤ periodize l (rescale h η.autocorr) (y - z)) :
    k * (∑ i ∈ I, (A.real (Q i)) ^ 2) ≤ pairDensity η l h A := by
  let S : Set (Plane × Plane) := ⋃ i ∈ I, Q i ×ˢ Q i
  have hS : MeasurableSet S := by
    exact I.measurableSet_biUnion fun i hi => (hQ i hi).prod (hQ i hi)
  have hμ : (A.prod A).real S = ∑ i ∈ I, (A.real (Q i)) ^ 2 := by
    have hd : Set.PairwiseDisjoint (↑I : Set ι) (fun i => Q i ×ˢ Q i) := by
      intro i hi j hj hij
      exact Set.disjoint_left.mpr fun _ hp hq =>
        Set.disjoint_left.mp (hdisj hi hj hij) hp.1 hq.1
    rw [measureReal_def, show (A.prod A) S = ∑ i ∈ I, (A.prod A) (Q i ×ˢ Q i) from
      measure_biUnion_finset hd (fun i hi => (hQ i hi).prod (hQ i hi)),
      ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, pow_two]
  let F : Plane × Plane → ℝ := fun p => periodize l (rescale h η.autocorr) (p.1 - p.2)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hb (p : Plane × Plane) := resolvent_periodize_autocorr_bounds η hh hl₀
    ((ENNReal.ofReal_le_one.mpr hh₁).trans hl) (p.1 - p.2)
  have hF : Integrable F (A.prod A) :=
    Integrable.of_bound ((resolvent_continuous_periodize_autocorr η hh hl₀).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable _ (ae_of_all _ fun p => by
        change ‖F p‖ ≤ _
        rw [Real.norm_of_nonneg (hb p).1]
        exact (hb p).2)
  have hle : (∫ p, S.indicator (fun _ => k) p ∂A.prod A) ≤ ∫ p, F p ∂A.prod A := by
    apply integral_mono ((integrable_const k).indicator hS) hF
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp hp
      rw [Set.indicator_of_mem hp]
      exact hk i hi p.1 hpi.1 p.2 hpi.2
    · rw [Set.indicator_of_notMem hp]
      exact (hb p).1
  rw [integral_indicator_const k hS, smul_eq_mul, hμ, mul_comm, integral_prod F hF] at hle
  exact hle

end KPZ
