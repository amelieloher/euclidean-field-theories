module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.HsInv.Coercivity
import Phi44.Proofs.S7b.SmoothContCont.ForcedRegularity
import Phi44.Proofs.S7b.SmoothContCont.ForcedClassical

/-! Classical solutions for the differentiated data in paper line 1599. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

/-- The weak inverse has a classical representative for smooth data of
polynomial growth. -/
public theorem exists_smooth_solution (hinv : HSInverse.ExistsUnique.Stmt)
    {X : Type} [Fintype X] [DecidableEq X] {W : (X → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hW : HasBoundedHigherDerivs W) (hH : HessianGE c W)
    {k : ℕ} (hk : 0 < k) {F : (X → ℝ) → (Fin k → X) → ℝ}
    (hF : ∀ I, ContDiff ℝ ∞ fun z => F z I)
    (hL : ∀ I, MemLp (fun z => F z I) 2 (gibbsLaw W)) :
    ∃ u : (X → ℝ) → (Fin k → X) → ℝ, (∀ I, ContDiff ℝ ∞ fun z => u z I) ∧
      (∀ I, MemLp (fun z => u z I) 2 (gibbsLaw W)) ∧ ∀ z I, hsOperator W u z I = F z I := by
  obtain ⟨hρ, hInv⟩ := hinv X W c hc hW.hasPolyHigherDerivs hH
  obtain ⟨u, hu, _, _⟩ := hInv k hk F hL
  obtain ⟨v, hv, he⟩ := hs_smooth_forcing_smooth hρ hW.contDiff hu.memLp hF hu.weak
  refine ⟨v, Phi44.Proofs.smooth_component hv, fun I => (hu.memLp I).ae_eq (he I), ?_⟩
  apply classical_of_smooth_weak hρ hW.contDiff hv (fun I => (hF I).continuous)
  intro w hw hc
  refine (integral_congr_ae ?_).trans (hu.weak w hw hc)
  filter_upwards [ae_all_iff.2 he] with z hz
  exact Finset.sum_congr rfl fun I _ => congrArg (· * hsOperator W w z I) (hz I).symm

end Phi44.Proofs.SmoothContCont
