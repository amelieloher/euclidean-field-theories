module

public import Phi44.Proofs.Foundations.GPPS.Cluster.BoxCount
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # The expected surface bound rules out coarse trifurcations

This is GPPS (5.15)–(5.16) on the nearest-neighbour lattice in dimension four.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS

private def coarseAt (R : ℕ) (a : Site) : Set ClusterPair :=
  {q | coarseTrifurcation (siteLift (↑(translatedBox R a) : Set Site)) q}

private theorem coarseAt_measurable (h : current_events_measurable) (R : ℕ) (a : Site) :
    MeasurableSet (coarseAt R a) :=
  measurable_coarseTrifurcation h _

private theorem coarseAt_translate {P : Measure ClusterPair}
    (h : current_events_measurable) (hinv : IsTangledMixing P) (R : ℕ) (a : Site) :
    P (coarseAt R a) = P {q | coarseTrifurcation (siteLift (↑(box R) : Set Site)) q} := by
  let E := {q | coarseTrifurcation (siteLift (↑(box R) : Set Site)) q}
  have he : coarseAt R a = shiftTangled a ⁻¹' E := by
    ext q
    change coarseTrifurcation (siteLift (↑(translatedBox R a) : Set Site)) q ↔
      coarseTrifurcation (siteLift (↑(box R) : Set Site)) (shiftTangled a q)
    rw [← coarseTrifurcation_shift a q, coe_translatedBox, siteLift_translate]
  rw [he, ← Measure.map_apply (hinv.1 a).1 (measurable_coarseTrifurcation h _), (hinv.1 a).2]

private theorem mean_degree_translate {P : Measure ClusterPair}
    (h : current_events_measurable) (hinv : IsTangledMixing P) (a : Site) :
    (∫⁻ q, (latticeDegree q a : ℝ≥0∞) ∂P) = ∫⁻ q, (latticeDegree q 0 : ℝ≥0∞) ∂P := by
  have he := lintegral_map (μ := P) (h.2.2.2.2 0) (hinv.1 a).1
  rw [(hinv.1 a).2] at he
  simpa only [latticeDegree_shift, zero_add] using he.symm

private theorem expected_coarse_count {P : Measure ClusterPair}
    (h : current_events_measurable) (hinv : IsTangledMixing P)
    (hs : ∀ᵐ q ∂P, HasLatticeSupport q) (R n : ℕ) :
    (((2 * n + 1) ^ 4 : ℕ) : ℝ≥0∞) *
        P {q | coarseTrifurcation (siteLift (↑(box R) : Set Site)) q} ≤
      ((boxShell ((2 * R + 1) * n + R)).card : ℝ≥0∞) *
        (∫⁻ q, (latticeDegree q 0 : ℝ≥0∞) ∂P) := by
  classical
  let A := sparseCenters R n
  let r := (2 * R + 1) * n + R
  let E := coarseAt R
  have hpt : ∀ᵐ q ∂P, (∑ a ∈ A, (E a).indicator (1 : ClusterPair → ℝ≥0∞) q) ≤
      ∑ a ∈ boxShell r, (latticeDegree q a : ℝ≥0∞) := by
    filter_upwards [hs] with q hq
    let T := A.filter fun a => q ∈ E a
    have hc : T.card ≤ ∑ a ∈ boxShell r, latticeDegree q a := by
      have hh := coarse_boxes_card_le hq r (I := T)
        (fun a => translatedBox R a.val)
        (fun a => sparseBoxes_inside (Finset.mem_filter.mp a.property).1)
        (fun a b hab => sparseBoxes_disjoint (Finset.mem_filter.mp a.property).1
          (Finset.mem_filter.mp b.property).1 (fun he => hab (Subtype.ext he)))
        (fun a => (Finset.mem_filter.mp a.property).2)
      simpa only [Fintype.card_coe] using hh
    simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole, ← Nat.cast_sum]
    exact_mod_cast hc
  have hL (a : Site) (_ : a ∈ A) : Measurable ((E a).indicator (1 : ClusterPair → ℝ≥0∞)) :=
    measurable_const.indicator (coarseAt_measurable h _ _)
  have he := lintegral_mono_ae hpt
  rw [lintegral_finsetSum A hL, lintegral_finsetSum (boxShell r) (fun a _ => h.2.2.2.2 a)] at he
  have hi (a : Site) : (∫⁻ q, (E a).indicator (1 : ClusterPair → ℝ≥0∞) q ∂P) = P (E a) :=
    lintegral_indicator_one (coarseAt_measurable h R a)
  simp only [hi, E, coarseAt_translate h hinv, mean_degree_translate h hinv] at he
  simpa only [Finset.sum_const, nsmul_eq_mul, A, sparseCenters_card] using he

/-- A fixed box has zero probability of being a coarse trifurcation. -/
public theorem coarseTrifurcation_null {P : Measure ClusterPair} [IsProbabilityMeasure P]
    (h : current_events_measurable) (hinv : IsTangledMixing P)
    (hs : ∀ᵐ q ∂P, HasLatticeSupport q)
    (hdegree : (∫⁻ q, (latticeDegree q 0 : ℝ≥0∞) ∂P) < ⊤) (R : ℕ) :
    P {q | coarseTrifurcation (siteLift (↑(box R) : Set Site)) q} = 0 := by
  let E := {q | coarseTrifurcation (siteLift (↑(box R) : Set Site)) q}
  let p := (P E).toReal
  let m := (∫⁻ q, (latticeDegree q 0 : ℝ≥0∞) ∂P).toReal
  by_contra hp
  have hp₀ : 0 < p := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have hm₀ : 0 ≤ m := ENNReal.toReal_nonneg
  let C := (544 : ℝ) * (2 * (R : ℝ) + 1) ^ 3 * m
  have hbound (n : ℕ) : ((n : ℝ) + 1) * p ≤ C := by
    let r := (2 * R + 1) * n + R
    have hh := expected_coarse_count h hinv hs R n
    have hb : ((boxShell r).card : ℝ≥0∞) * (∫⁻ q, (latticeDegree q 0 : ℝ≥0∞) ∂P) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hdegree.ne
    have hreal : (2 * (n : ℝ) + 1) ^ 4 * p ≤ ((boxShell r).card : ℝ) * m := by
      have hreal' := ENNReal.toReal_mono hb hh
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal'
      push_cast at hreal'
      exact hreal'
    have hr : r + 1 ≤ (2 * R + 1) * (n + 1) := by
      dsimp only [r]
      rw [Nat.mul_succ]
      omega
    have hcard : ((boxShell r).card : ℝ) ≤
        544 * ((2 * (R : ℝ) + 1) * ((n : ℝ) + 1)) ^ 3 := by
      have he := (boxShell_card_le r).trans (Nat.mul_le_mul_left 544 (Nat.pow_le_pow_left hr _))
      exact_mod_cast he
    have hnp : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hl : ((n : ℝ) + 1) ^ 4 ≤ (2 * (n : ℝ) + 1) ^ 4 := by
      gcongr
      linarith only [hnp]
    have hmain := (mul_le_mul_of_nonneg_right hl hp₀.le).trans
      (hreal.trans (mul_le_mul_of_nonneg_right hcard hm₀))
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((n : ℝ) + 1) ^ 3)
    convert hmain using 1
    · ring
    · unfold C
      ring
  obtain ⟨n, hn⟩ := exists_nat_gt (C / p)
  have hnp := (div_lt_iff₀ hp₀).mp hn
  have hb := hbound n
  linarith only [hnp, hb, hp₀]

end Phi44.Proofs.GPPSCluster
