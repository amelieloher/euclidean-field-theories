module

public import SigmaModel.Statements.Lift.FlatParts
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Jet estimates for LiftFlatCost and LiftFlatPoly (L3892–L3900)

A bound on a compact parameter set transfers to the chart by a contracting linear
readout and a constant shift. The ambient dimension of the chart may vary.
-/

public section

open Set Filter Function

namespace SigmaModel.LiftFlat

theorem compact_jet_bound {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} (hS : IsCompact S) {F : P → ℝ}
    (hF : ∀ p ∈ S, ContDiffAt ℝ 5 F p) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ 5, ∀ p ∈ S, ‖iteratedFDeriv ℝ j F p‖ ≤ C := by
  classical
  have h j (hj : j ∈ Finset.range 6) :
      ∃ c, ∀ p ∈ S, ‖iteratedFDeriv ℝ j F p‖ ≤ c := by
    have hcont : ContinuousOn (fun p => ‖iteratedFDeriv ℝ j F p‖) S := by
      intro p hp
      have hj' : j ≤ 5 := by have h := Finset.mem_range.mp hj; omega
      exact ((hF p hp).continuousAt_iteratedFDeriv
        (by exact_mod_cast hj')).norm.continuousWithinAt
    obtain ⟨c, hc⟩ := hS.bddAbove_image hcont
    exact ⟨c, fun p hp => hc (mem_image_of_mem _ hp)⟩
  choose c hc using h
  let d (j : ℕ) := if hj : j ∈ Finset.range 6 then c j hj else 0
  refine ⟨1 + ∑ j ∈ Finset.range 6, max 0 (d j), by positivity, ?_⟩
  intro j hj p hp
  have hj' : j ∈ Finset.range 6 := Finset.mem_range.mpr (by omega)
  calc
    _ ≤ c j hj' := hc j hj' p hp
    _ ≤ max 0 (d j) := by rw [show d j = c j hj' from dite_eq_left hj']; exact le_max_right _ _
    _ ≤ ∑ j ∈ Finset.range 6, max 0 (d j) :=
      Finset.single_le_sum (fun _ _ => le_max_left _ _) hj'
    _ ≤ _ := by linarith

theorem jet_affine {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : E →L[ℝ] P) (a : P) (F : P → ℝ) (x : E) (j : ℕ)
    (hf : ContDiffAt ℝ j F (a + L x)) :
    ‖iteratedFDeriv ℝ j (fun y => F (a + L y)) x‖ ≤
      ‖iteratedFDeriv ℝ j F (a + L x)‖ * ‖L‖ ^ j := by
  let f := fun y : P => F (a + y)
  have hd : ContDiffAt ℝ j f (L x) := hf.comp (L x) (contDiffAt_const.add contDiffAt_id)
  have he : iteratedFDeriv ℝ j (f ∘ L) x =
      (iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap (fun _ => L) := by
    obtain ⟨V, hV, h⟩ := hd.contDiffOn le_rfl (by simp)
    obtain ⟨U, hUV, hU, hx⟩ := mem_nhds_iff.mp hV
    have hpre := hU.preimage L.continuous
    have hcomp := L.iteratedFDerivWithin_comp_right (h.mono hUV) hU.uniqueDiffOn
      hpre.uniqueDiffOn hx (i := j) le_rfl
    rwa [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hd hx,
      iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn
        (hd.comp x L.contDiff.contDiffAt) hx] at hcomp
  change ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ _
  rw [he]
  simpa [f, iteratedFDeriv_comp_add_left] using
    (iteratedFDeriv ℝ j f (L x)).norm_compContinuousLinearMap_le (fun _ => L)

