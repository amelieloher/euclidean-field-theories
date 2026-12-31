module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Iterated derivatives under affine pullback, on open domains

General calculus used for CompactLocalJetOperatorBound (P2:L1760) and
CompactPenaltyRegularity (P2:L1186): the iterated derivative of `v ↦ G (a + L v)`
for `G` smooth on an open set only.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.PenaltyJets

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Iterated derivative of an affine pullback of a function smooth on an open set. -/
theorem iteratedFDeriv_comp_affine_of_isOpen {f : F → G} {s : Set F} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (↑(⊤ : ENat)) f s) (L : E →L[ℝ] F) (a : F) (x : E)
    (hx : a + L x ∈ s) (m : ℕ) :
    iteratedFDeriv ℝ m (fun v => f (a + L v)) x =
      (iteratedFDeriv ℝ m f (a + L x)).compContinuousLinearMap (fun _ => L) := by
  let H : F → G := fun y => f (a + y)
  let t : Set F := (fun y => a + y) ⁻¹' s
  have ht : IsOpen t := hs.preimage (by fun_prop)
  have hH : ContDiffOn ℝ (↑(⊤ : ENat)) H t :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hy => hy)
  have hpre : IsOpen (L ⁻¹' t) := ht.preimage L.continuous
  have hxt : L x ∈ t := hx
  have hxp : x ∈ L ⁻¹' t := hx
  have h : iteratedFDeriv ℝ m (H ∘ L) x =
      (iteratedFDeriv ℝ m H (L x)).compContinuousLinearMap (fun _ => L) := by
    rw [← iteratedFDerivWithin_of_isOpen m hpre hxp,
      L.iteratedFDerivWithin_comp_right hH ht.uniqueDiffOn hpre.uniqueDiffOn hxt
        (by exact_mod_cast le_top),
      iteratedFDerivWithin_of_isOpen m ht hxt]
  have hH' : iteratedFDeriv ℝ m H (L x) = iteratedFDeriv ℝ m f (a + L x) :=
    iteratedFDeriv_comp_add_left m a (L x)
  rw [← hH']
  exact h

/-- The jets through order `r` of a function smooth on an open set are bounded on a compact
subset of it. -/
theorem exists_iteratedFDeriv_bound [ProperSpace E] {f : E → F} {s K : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (↑(⊤ : ENat)) f s) (hK : IsCompact K) (hKs : K ⊆ s) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ m ≤ r, ‖iteratedFDeriv ℝ m f x‖ ≤ M := by
  have hb (m : ℕ) : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ m f x‖ ≤ C := by
    apply hK.exists_bound_of_continuousOn
    have h := hf.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top)
      hs.uniqueDiffOn
    exact (h.congr fun x hx => (iteratedFDerivWithin_of_isOpen m hs hx).symm).mono hKs
  choose C hC using hb
  refine ⟨∑ m ∈ Finset.range (r + 1), |C m|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun x hx m hm => ?_⟩
  refine ((hC m x hx).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (by omega))

end SigmaModel.PenaltyJets
