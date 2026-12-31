module

public import KPZ.Proofs.Sec09b.Partition.FreePartition
public import KPZ.Proofs.Sec09b.Partition.Observables
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Dyadic refinement of the displacement functional

Minkowski's inequality in Step 3 of the proof of Lemma 9.19.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Partition

private theorem sum_range_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) = ∑ j ∈ Finset.range (2 * n), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

private theorem sqrt_sum_sq_triangle {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    Real.sqrt (∑ j ∈ s, (f j + g j) ^ 2) ≤
      Real.sqrt (∑ j ∈ s, f j ^ 2) + Real.sqrt (∑ j ∈ s, g j ^ 2) := by
  let F := ∑ j ∈ s, f j ^ 2
  let G := ∑ j ∈ s, g j ^ 2
  let W := ∑ j ∈ s, f j * g j
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW : W ≤ Real.sqrt F * Real.sqrt G := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq s f g
    calc
      W ≤ Real.sqrt (W ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt (F * G) := Real.sqrt_le_sqrt H
      _ = _ := Real.sqrt_mul hF G
  have hE : (∑ j ∈ s, (f j + g j) ^ 2) = F + 2 * W + G := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rfl
  rw [hE]
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith only [Real.sq_sqrt hF, Real.sq_sqrt hG, hW]

private theorem partitionMaxima_refinement_pointwise {s : ℝ} (_hs : 0 ≤ s) (n : ℕ)
    (X : Path) :
    Real.sqrt (partitionMaxima (2 * s) n X) ≤
      Real.sqrt (partitionMaxima s (2 * n) X) +
        Real.sqrt (∑ j ∈ Finset.range (2 * n), segmentIncr s j ((), X) ^ 2) := by
  let M (j : ℕ) := maxDisplacement (j * s) ((j + 1) * s) X
  let R (j : ℕ) := Real.sqrt (M (2 * j) ^ 2 + M (2 * j + 1) ^ 2)
  let D (j : ℕ) := segmentIncr s (2 * j) ((), X)
  have he (j : ℕ) : maxDisplacement (j * (2 * s)) ((j + 1) * (2 * s)) X ≤ R j + D j := by
    have h₁ : ((2 * j : ℕ) : ℝ) * s = j * (2 * s) := by push_cast; ring
    have h₂ : (((2 * j + 1 : ℕ) : ℝ) + 1) * s = ((j : ℝ) + 1) * (2 * s) := by push_cast; ring
    have h₃ : ((2 * j + 1 : ℕ) : ℝ) * s = (((2 * j : ℕ) : ℝ) + 1) * s := by push_cast; ring
    have H := maxDisplacement_split
      (a := ((2 * j : ℕ) : ℝ) * s) (b := ((2 * j + 1 : ℕ) : ℝ) * s)
      (c := (((2 * j + 1 : ℕ) : ℝ) + 1) * s) X
    rw [h₁, h₂] at H
    simpa only [R, D, M, segmentIncr, h₁, h₂, h₃] using H
  have hpair : ∑ j ∈ Finset.range n, R j ^ 2 = partitionMaxima s (2 * n) X := by
    simp_rw [R, Real.sq_sqrt (by positivity : 0 ≤ M _ ^ 2 + M _ ^ 2), partitionMaxima]
    exact sum_range_pairs (fun j => M j ^ 2) n
  have hinc : (∑ j ∈ Finset.range n, D j ^ 2) ≤
      ∑ j ∈ Finset.range (2 * n), segmentIncr s j ((), X) ^ 2 := by
    rw [← sum_range_pairs]
    exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ ≤ Real.sqrt (∑ j ∈ Finset.range n, (R j + D j) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (maxDisplacement_nonneg _ _ _) (he j) _)
    _ ≤ Real.sqrt (∑ j ∈ Finset.range n, R j ^ 2) + Real.sqrt (∑ j ∈ Finset.range n, D j ^ 2) :=
      sqrt_sum_sq_triangle _ R D
    _ ≤ _ := by rw [hpair]; exact add_le_add_right (Real.sqrt_le_sqrt hinc) _

private theorem lpNorm_two_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    lpNorm f 2 μ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (hn _)]
  rw [Real.sqrt_eq_rpow, one_div]

/-- Passing from two half-segments to a segment costs the (L^2) norm of the
endpoint increments at the finer scale. -/
public theorem partitionMaxima_refinement {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Ω × Path)) {s : ℝ} (hs : 0 ≤ s) (n : ℕ)
    (hsmall : Integrable (fun p => partitionMaxima s (2 * n) p.2) μ)
    (hinc : ∀ j : Fin (2 * n), Integrable (fun p => segmentIncr s j.val p ^ 2) μ) :
    Integrable (fun p => partitionMaxima (2 * s) n p.2) μ ∧
      Real.sqrt (∫ p, partitionMaxima (2 * s) n p.2 ∂μ) ≤
      Real.sqrt (∫ p, partitionMaxima s (2 * n) p.2 ∂μ) +
        Real.sqrt (∑ j : Fin (2 * n), ∫ p, segmentIncr s j.val p ^ 2 ∂μ) := by
  let f (p : Ω × Path) := Real.sqrt (partitionMaxima (2 * s) n p.2)
  let g (p : Ω × Path) := Real.sqrt (partitionMaxima s (2 * n) p.2)
  let H (p : Ω × Path) := ∑ j : Fin (2 * n), segmentIncr s j.val p ^ 2
  let h (p : Ω × Path) := Real.sqrt (H p)
  have hHm : Measurable H := Finset.measurable_sum _ fun j _ =>
    (measurable_segmentIncr s j.val).pow_const 2
  have hHn (p : Ω × Path) : 0 ≤ H p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hHi : Integrable H μ := integrable_finsetSum _ fun j _ => hinc j
  have hHe : (∫ p, H p ∂μ) = ∑ j : Fin (2 * n), ∫ p, segmentIncr s j.val p ^ 2 ∂μ :=
    integral_finsetSum _ fun j _ => hinc j
  have hfm : Measurable f := Real.continuous_sqrt.measurable.comp
    ((continuous_partitionMaxima (2 * s) n).measurable.comp measurable_snd)
  have hgm : Measurable g := Real.continuous_sqrt.measurable.comp
    ((continuous_partitionMaxima s (2 * n)).measurable.comp measurable_snd)
  have hhm : Measurable h := Real.continuous_sqrt.measurable.comp hHm
  have hf₂ (p : Ω × Path) : f p ^ 2 = partitionMaxima (2 * s) n p.2 :=
    Real.sq_sqrt (partitionMaxima_nonneg _ _ _)
  have hg₂ (p : Ω × Path) : g p ^ 2 = partitionMaxima s (2 * n) p.2 :=
    Real.sq_sqrt (partitionMaxima_nonneg _ _ _)
  have hh₂ (p : Ω × Path) : h p ^ 2 = H p := Real.sq_sqrt (hHn p)
  have hgp : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2
    (hsmall.congr (Eventually.of_forall fun p => (hg₂ p).symm))
  have hhp : MemLp h 2 μ := (memLp_two_iff_integrable_sq hhm.aestronglyMeasurable).2
    (hHi.congr (Eventually.of_forall fun p => (hh₂ p).symm))
  have hpoint (p : Ω × Path) : ‖f p‖ ≤ (g + h) p := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change _ ≤ g p + h p
    have he := partitionMaxima_refinement_pointwise hs n p.2
    rwa [← Fin.sum_univ_eq_sum_range] at he
  have hfp := (hgp.add hhp).mono' hfm.aestronglyMeasurable (Eventually.of_forall hpoint)
  refine ⟨hfp.integrable_sq.congr (Eventually.of_forall hf₂), ?_⟩
  have H := (lpNorm_mono_real (hgp.add hhp) hpoint).trans
    (lpNorm_add_le hgp (g := h) (by norm_num))
  rw [lpNorm_two_nonneg hfm (fun _ => Real.sqrt_nonneg _),
    lpNorm_two_nonneg hgm (fun _ => Real.sqrt_nonneg _),
    lpNorm_two_nonneg hhm (fun _ => Real.sqrt_nonneg _)] at H
  simpa only [hf₂, hg₂, hh₂, hHe] using H

end KPZ.Partition
