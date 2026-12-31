module

public import SigmaModel.Proofs.Drift.TorusIntegrals.Chart
public import SigmaModel.Proofs.Drift.TorusIntegrals.Cutoff
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Local pinned graph integral for DriftFiniteJointLaplace, L2217

Adapted from sigma-model, `SigmaModel/Proofs/Drift/TorusIntegrals/Integral.lean`.

-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DriftFiniteJoint

open DriftTorus

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

private def insertAmbient (o : X) (e : Sph n) (v : FreeSites o → Amb n) : X → Amb n :=
  fun x => if h : x ≠ o then v ⟨x,h⟩ else (e : Amb n)

omit [Fintype X] in
private theorem continuous_insertAmbient (o : X) (e : Sph n) :
    Continuous (insertAmbient o e) := by
  refine continuous_pi fun x => ?_
  by_cases h : x ≠ o
  · simp only [insertAmbient, dite_eq_left h]
    exact continuous_apply (⟨x,h⟩ : FreeSites o)
  · simp only [insertAmbient, dite_eq_right h]
    exact continuous_const

omit [Fintype X] in
private theorem insertAmbient_eq (o : X) (e : Sph n) (q : Config (FreeSites o) n) :
    insertAmbient o e (fun x => (q x : Amb n)) = (fun x => (insertPin o e q x : Amb n)) := by
  funext x
  by_cases h : x ≠ o <;> simp [insertAmbient, insertPin, h]

omit [Fintype X] in
private theorem insertAmbient_graph (o : X) (e : Sph n) (z : PinnedField o e) :
    insertAmbient o e (fun x => Bg.spinGraphChart e (z x)) = pinnedGraph o e z := by
  funext x
  by_cases h : x ≠ o
  · simp [insertAmbient, pinnedGraph, extendTangent, h]
  · obtain rfl : x = o := by simpa using h
    simp [insertAmbient]

theorem localized_graph_integral (o : X) (e : Sph n) (hn : 0 < n)
    (G : (X → Amb n) → ℝ) (hG : Continuous G) {δ t : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (ht : 0 < t)
    (hGz : ∀ z, localCutoff o δ z = 0 → G z = 0) :
    (∫ q, G (fun x => (insertPin o e q x : Amb n)) ∂productUnif (FreeSites o) n) =
      t ^ ((Module.finrank ℝ (PinnedField o e) : ℝ) / 2) *
        (chartMass (FreeSites o) n * ∫ u : PinnedField o e,
          (∏ x, chartDensity e ((√t • u) x)) * G (pinnedGraph o e (√t • u))) := by
  have hS (q : Config (FreeSites o) n)
      (h : ∃ i, inner ℝ (e : Amb n) (q i : Amb n) ≤ 0) :
      (G ∘ insertAmbient o e) (fun i => (q i : Amb n)) = 0 := by
    obtain ⟨i, hi⟩ := h
    rw [Function.comp_apply, insertAmbient_eq]
    apply hGz
    by_contra hnz
    let z := fun x => (insertPin o e q x : Amb n)
    have hp : (insertPin o e q o : Amb n) = e := by simp [insertPin]
    have hq : (insertPin o e q i.val : Amb n) = q i := by simp [insertPin, i.property]
    have hlt := pinned_lt_of_localCutoff_ne_zero o hδ z hnz
    have hd := (chord_sq_le_pinned o z i.val).trans_lt (hlt.trans_le hδ')
    change ‖(insertPin o e q i.val : Amb n) - insertPin o e q o‖^2 < 1/16 at hd
    rw [hp, hq] at hd
    exact hi.not_gt (graph_hemisphere_of_close (hd.trans (by norm_num)))
  simp_rw [← insertAmbient_eq]
  change (∫ q, (G ∘ insertAmbient o e) (fun i => (q i : Amb n))
    ∂productUnif (FreeSites o) n) = _
  rw [integral_graph_chart hn e (hG.comp (continuous_insertAmbient o e)) hS]
  simp_rw [Function.comp_apply, insertAmbient_graph]
  let J (z : PinnedField o e) := (∏ x : FreeSites o, chartDensity e (z x)) * G (pinnedGraph o e z)
  have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (PinnedField o e)) J
    (√t) (hR := Real.sqrt_nonneg _)
  have hsc' : (∫ z, J z) = t ^ ((Module.finrank ℝ (PinnedField o e) : ℝ) / 2) *
      ∫ u : PinnedField o e, J (√t • u) := by
    let d := Module.finrank ℝ (PinnedField o e)
    have hpow : √t ^ d = t ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
      congr 1
      ring
    change _ = t ^ ((d : ℝ)/2) * _
    change (∫ u, J (√t • u)) = (√t ^ d)⁻¹ * ∫ z, J z at hsc
    rw [hsc, ← hpow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Real.sqrt_pos_of_pos ht).ne'),
      one_mul]
  change chartMass (FreeSites o) n * (∫ z, J z) = _
  rw [hsc', mul_left_comm]

end

end SigmaModel.DriftFiniteJoint
