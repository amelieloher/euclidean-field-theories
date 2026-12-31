module

public import SigmaModel.Proofs.Drift.MapFolding.SlotGaussian
public import SigmaModel.Proofs.Drift.MapFolding.PairOrder
public import SigmaModel.Proofs.Drift.MapFolding.MaskedCovariance

/-!
# The two distinct groups of slots of a Wick covariance

L2262 and L2435. The copies of a fine site in the two monomials remain
distinct labels even when they represent the same Gaussian coordinate.
-/

public section

open Finset MeasureTheory

namespace SigmaModel.DriftMapFold

open Bg Bg.WickPairings

namespace ActionMonomial

variable {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]

/-- A shared ordered slot space for two action monomials. -/
abbrev PairSlots (A B : ActionMonomial d X Y) := Fin A.degree ⊕ Fin B.degree

@[reducible] def pairSlotsOrder (A B : ActionMonomial d X Y) :
    LinearOrder (PairSlots A B) := pairLabelOrder A.degree B.degree

@[expose] def slotsLeft (A B : ActionMonomial d X Y) : Finset (PairSlots A B) :=
  univ.map Function.Embedding.inl

@[expose] def slotsRight (A B : ActionMonomial d X Y) : Finset (PairSlots A B) :=
  univ.map Function.Embedding.inr

@[expose] def noiseLeft (A B : ActionMonomial d X Y) : Finset (PairSlots A B) :=
  A.noiseSlots.map Function.Embedding.inl

@[expose] def noiseRight (A B : ActionMonomial d X Y) : Finset (PairSlots A B) :=
  B.noiseSlots.map Function.Embedding.inr

@[expose] noncomputable def meanPair (A B : ActionMonomial d X Y) (P : X → Y → ℝ) :
    PairSlots A B → (Y → Amb d) →L[ℝ] ℝ :=
  Sum.elim (A.meanSlot P) (B.meanSlot P)

@[expose] def noisePair (A B : ActionMonomial d X Y) (fallback : X × Fin d) :
    PairSlots A B → X × Fin d :=
  Sum.elim (A.noiseCoord fallback) (B.noiseCoord fallback)

omit [Fintype X] [DecidableEq X] [Fintype Y] in
theorem pairSlots_disjoint (A B : ActionMonomial d X Y) :
    Disjoint (slotsLeft A B) (slotsRight A B) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨a, _, rfl⟩ := mem_map.mp hi
  obtain ⟨b, _, hb⟩ := mem_map.mp hj
  change Sum.inr b = Sum.inl a at hb
  cases hb

omit [Fintype X] [DecidableEq X] [Fintype Y] in
theorem noiseLeft_subset (A B : ActionMonomial d X Y) :
    noiseLeft A B ⊆ slotsLeft A B := map_subset_map.mpr (subset_univ _)

omit [Fintype X] [DecidableEq X] [Fintype Y] in
theorem noiseRight_subset (A B : ActionMonomial d X Y) :
    noiseRight A B ⊆ slotsRight A B := map_subset_map.mpr (subset_univ _)

omit [Fintype X] [DecidableEq X] in
open Classical in
theorem eval_gaussian_left (A B : ActionMonomial d X Y) (P : X → Y → ℝ)
    (fallback : X × Fin d) (z : X × Fin d → ℝ) (v : Y → Amb d) :
    A.eval (gaussianField P z v) v = A.coefficient *
      ∏ i ∈ slotsLeft A B,
        ((if i ∈ noiseLeft A B then z (noisePair A B fallback i) else 0) + meanPair A B P i v) := by
  rw [eval_gaussianField A P fallback, slotsLeft, prod_map]
  apply congrArg (A.coefficient * ·)
  refine prod_congr rfl fun j _ => ?_
  simp only [noiseLeft, mem_map, Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right,
    noisePair, meanPair, Sum.elim_inl]

omit [Fintype X] [DecidableEq X] in
open Classical in
theorem eval_gaussian_right (A B : ActionMonomial d X Y) (P : X → Y → ℝ)
    (fallback : X × Fin d) (z : X × Fin d → ℝ) (v : Y → Amb d) :
    B.eval (gaussianField P z v) v = B.coefficient *
      ∏ i ∈ slotsRight A B,
        ((if i ∈ noiseRight A B then z (noisePair A B fallback i) else 0) +
          meanPair A B P i v) := by
  rw [eval_gaussianField B P fallback, slotsRight, prod_map]
  apply congrArg (B.coefficient * ·)
  refine prod_congr rfl fun j _ => ?_
  simp only [noiseRight, mem_map, Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right,
    noisePair, meanPair, Sum.elim_inr]

@[expose] noncomputable def gaussianPairCovariance (A B : ActionMonomial d X Y)
    (P : X → Y → ℝ) (S : Matrix (X × Fin d) (X × Fin d) ℝ)
    (v : Y → Amb d) : ℝ :=
  let μ := gaussianCoords 0 S
  let p z := A.eval (gaussianField P z v) v
  let q z := B.eval (gaussianField P z v) v
  ∫ z, (p z - ∫ x, p x ∂μ) * (q z - ∫ x, q x ∂μ) ∂μ

@[expose] noncomputable def maskedPairCovariance (A B : ActionMonomial d X Y)
    (P : X → Y → ℝ) (S : Matrix (X × Fin d) (X × Fin d) ℝ)
    (fallback : X × Fin d) (v : Y → Amb d) : ℝ :=
  let μ := gaussianCoords 0 S
  let a := noisePair A B fallback
  let L := meanPair A B P
  let p (z : X × Fin d → ℝ) :=
    ∏ j ∈ slotsLeft A B, ((if j ∈ noiseLeft A B then z (a j) else 0) + L j v)
  let q (z : X × Fin d → ℝ) :=
    ∏ j ∈ slotsRight A B, ((if j ∈ noiseRight A B then z (a j) else 0) + L j v)
  ∫ z, (p z - ∫ x, p x ∂μ) * (q z - ∫ x, q x ∂μ) ∂μ

theorem gaussianPairCovariance_eq_masked (A B : ActionMonomial d X Y)
    (P : X → Y → ℝ) (S : Matrix (X × Fin d) (X × Fin d) ℝ)
    (fallback : X × Fin d) (v : Y → Amb d) :
    gaussianPairCovariance A B P S v =
      (A.coefficient * B.coefficient) * maskedPairCovariance A B P S fallback v := by
  let μ := gaussianCoords 0 S
  let p (z : X × Fin d → ℝ) := ∏ j ∈ slotsLeft A B,
    ((if j ∈ noiseLeft A B then z (noisePair A B fallback j) else 0) + meanPair A B P j v)
  let q (z : X × Fin d → ℝ) := ∏ j ∈ slotsRight A B,
    ((if j ∈ noiseRight A B then z (noisePair A B fallback j) else 0) + meanPair A B P j v)
  unfold gaussianPairCovariance
  simp_rw [eval_gaussian_left A B P fallback, eval_gaussian_right A B P fallback,
    integral_const_mul, ← mul_sub]
  have he (z : X × Fin d → ℝ) :
      (A.coefficient * (p z - ∫ x, p x ∂μ)) * (B.coefficient * (q z - ∫ x, q x ∂μ)) =
        (A.coefficient * B.coefficient) *
          ((p z - ∫ x, p x ∂μ) * (q z - ∫ x, q x ∂μ)) := by ring
  change (∫ z, (A.coefficient * (p z - ∫ x, p x ∂μ)) *
    (B.coefficient * (q z - ∫ x, q x ∂μ)) ∂μ) = _
  simp_rw [he, integral_const_mul]
  rfl

private def multiplyMonomial (A B : ActionMonomial d X Y) : ActionMonomial d X Y :=
  ⟨A.degree + B.degree, Fin.append A.site B.site, A.coefficient * B.coefficient⟩

omit [Fintype X] [DecidableEq X] [Fintype Y] in
private theorem multiplyMonomial_eval (A B : ActionMonomial d X Y)
    (u : X → Amb d) (v : Y → Amb d) :
    (multiplyMonomial A B).eval u v = A.eval u v * B.eval u v := by
  unfold multiplyMonomial ActionMonomial.eval
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

theorem gaussianPairCovariance_smooth (A B : ActionMonomial d X Y)
    (P : X → Y → ℝ) (S : Matrix (X × Fin d) (X × Fin d) ℝ) (hS : S.PosSemidef)
    (fallback : X × Fin d) (m : ℕ) :
    ContDiff ℝ m (gaussianPairCovariance A B P S) := by
  let μ := gaussianCoords 0 S
  let U := gaussianField (d := d) P
  let E (A : ActionMonomial d X Y) (v : Y → Amb d) := ∫ z, A.eval (U z v) v ∂μ
  have he : gaussianPairCovariance A B P S =
      fun v => E (multiplyMonomial A B) v - E A v * E B v := by
    funext v
    let p z := A.eval (U z v) v
    let q z := B.eval (U z v) v
    let a := E A v
    let b := E B v
    have hp : Integrable p μ := integrable_gaussian_eval P fallback v S
    have hq : Integrable q μ := integrable_gaussian_eval P fallback v S
    have hpq : Integrable (fun z => p z * q z) μ := by
      simpa only [multiplyMonomial_eval] using
        (integrable_gaussian_eval (A := multiplyMonomial A B) P fallback v S)
    have h1 : Integrable (fun z => p z * b) μ := hp.mul_const _
    have h2 : Integrable (fun z => a * q z) μ := hq.const_mul _
    have h3 : Integrable (fun _ : X × Fin d → ℝ => a * b) μ := integrable_const _
    change (∫ z, (p z - a) * (q z - b) ∂μ) = E (multiplyMonomial A B) v - a * b
    have h (z : X × Fin d → ℝ) :
        (p z - a) * (q z - b) = (p z * q z - p z * b) - a * q z + a * b := by ring
    simp_rw [h]
    have h4 : (∫ z, p z * q z - p z * b - a * q z + a * b ∂μ) =
        (∫ z, p z * q z - p z * b - a * q z ∂μ) + ∫ _ : X × Fin d → ℝ, a * b ∂μ := by
      simpa only [Pi.add_apply, Pi.sub_apply] using integral_add ((hpq.sub h1).sub h2) h3
    have h5 : (∫ z, p z * q z - p z * b - a * q z ∂μ) =
        (∫ z, p z * q z - p z * b ∂μ) - ∫ z, a * q z ∂μ := by
      simpa only [Pi.sub_apply] using integral_sub (hpq.sub h1) h2
    have h6 : (∫ z, p z * q z - p z * b ∂μ) =
        (∫ z, p z * q z ∂μ) - ∫ z, p z * b ∂μ := by
      simpa only [Pi.sub_apply] using integral_sub hpq h1
    rw [h4, h5, h6, integral_mul_const, integral_const_mul, integral_const]
    simp only [E, multiplyMonomial_eval]
    change (∫ z, p z * q z ∂μ) - a * b - a * b + _ = (∫ z, p z * q z ∂μ) - a * b
    simp
  rw [he]
  exact (gaussian_mean_slot_smooth (multiplyMonomial A B) P fallback S hS m).sub
    ((gaussian_mean_slot_smooth A P fallback S hS m).mul
      (gaussian_mean_slot_smooth B P fallback S hS m))

end ActionMonomial

end SigmaModel.DriftMapFold


