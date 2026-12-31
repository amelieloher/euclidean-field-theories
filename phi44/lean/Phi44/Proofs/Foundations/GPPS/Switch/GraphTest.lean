module

public import Phi44.Proofs.Foundations.GPPS.Switch.Reader
public import Phi44.Proofs.Foundations.GPPS.Switch.Colour

/-! # Transporting a graph test from microscopic points to ports -/

open scoped ENNReal

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

/-- A bijection of coloured ports with the kept microscopic points transports
the graph test when it preserves sites, adjacency, and the numbered marks.
The second condition is an equivalence, so an exterior port cannot be sent
to an internal mark. -/
public theorem graphTest_microReader {V : Type} {N : ℕ} (U : Set V) (ghost : Bool)
    (A B : Moment V) (n : Current (Option (V × Fin N))) (q : TangledPair V)
    (F : TangledGraph V (Port V) → ℝ≥0∞) (hF : IsGraphTest F)
    (f : (tangledGraph U ghost q A B).vertices ≃ keptPoints U ghost (A + B) n)
    (hsite : ∀ u, blockSite (f u).val = u.val.map Prod.fst)
    (hmark : ∀ u (x : V) (i : ℕ), microLabel (A + B) (f u).val = some (x, .inr i) ↔
      eraseColour q.1.1 A u.val = some (x, .inr i))
    (hadj : ∀ u v, (tangledGraph U ghost q A B).graph.Adj u v ↔
      ((f u).val ≠ (f v).val ∧ Relation.ReflTransGen (microInterior n) (f u).val (f v).val) ∨
        microExterior n (f u).val (f v).val) :
    F (uncolouredGraph U ghost q A B) = F (microReader U ghost (A + B) n) := by
  let e := colourEquiv U ghost q A B
  let m := microReaderEquiv U ghost (A + B) n
  apply hF _ _ (e.symm.trans (f.trans m))
  · intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, m, microReaderEquiv_val,
      microLabel_site, hsite, e, colourEquiv_val]
    cases u.val with
    | none => rfl
    | some a => obtain ⟨x, _, p⟩ := a; cases p <;> rfl
  · intro v x i
    obtain ⟨u, rfl⟩ := e.surjective v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, m, microReaderEquiv_val, e,
      colourEquiv_val, hmark]
  · intro v w
    obtain ⟨u, rfl⟩ := e.surjective v
    obtain ⟨t, rfl⟩ := e.surjective w
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (colourEquiv_adj U ghost q A B u t).symm.trans
      ((hadj u t).trans (microReader_adj U ghost (A + B) n (f u) (f t)).symm)

end Phi44.Proofs.GPPS.Switch
