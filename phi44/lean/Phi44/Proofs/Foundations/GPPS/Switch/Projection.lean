module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The finite sums at a fixed projected total

Restricting the microscopic switching identity to a total projected current
is the finite cutoff used in the proof of GPPS Theorem 3.12, p. 34.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology symmDiff

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

/-- The sum of inter-block counts, with all block-diagonal counts discarded. -/
@[expose] public noncomputable def project {V : Type} {N : ℕ} :
    Current (Option (V × Fin N)) →+ Current (Option V) := by
  classical
  exact (Finsupp.mapDomain.addMonoidHom (Sym2.map blockSite)).comp
    (Finsupp.filterAddHom (fun e => ¬ (e.map blockSite).IsDiag))

/-- The projection is characterized by the defining sum of `ProjectsTo`. -/
public theorem projectsTo_iff_eq {V : Type} {N : ℕ} (a : Current (Option (V × Fin N)))
    (n : Current (Option V)) : ProjectsTo a n ↔ n = project a := by
  classical
  have he (e : Edge (Option V)) :
      project a e = a.sum (fun f k => if ¬ e.IsDiag ∧ f.map blockSite = e then k else 0) := by
    change ((a.filter (fun f => ¬ (f.map blockSite).IsDiag)).mapDomain
      (Sym2.map blockSite)) e = _
    rw [Finsupp.mapDomain_apply, Finsupp.sum_filter_index]
    rw [Finsupp.support_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : f.map blockSite = e <;> simp [h]
  unfold ProjectsTo
  simp only [← he, DFunLike.ext_iff]

/-- At fixed total there are only finitely many decompositions. -/
public theorem finite_current_splits {V : Type} (q : Current V) :
    Finite {p : Current V × Current V // p.1 + p.2 = q} := by
  classical
  let code (p : {p : Current V × Current V // p.1 + p.2 = q}) :
      (e : q.support) → Fin (q e + 1) :=
    fun e => ⟨p.val.1 e, by
      have h := DFunLike.congr_fun p.property e.val
      rw [Finsupp.add_apply] at h
      omega⟩
  apply Finite.of_injective code
  intro p r h
  have hfirst : p.val.1 = r.val.1 := by
    ext e
    by_cases he : e ∈ q.support
    · exact congrArg Fin.val (congrFun h ⟨e, he⟩)
    · have hq := Finsupp.notMem_support_iff.mp he
      have hp := DFunLike.congr_fun p.property e
      have hr := DFunLike.congr_fun r.property e
      rw [Finsupp.add_apply, hq] at hp hr
      omega
  apply Subtype.ext
  exact Prod.ext hfirst (add_left_cancel (p.property.trans (r.property.symm.trans
    (congrArg (· + r.val.2) hfirst.symm))))

/-- Regroup a double nonnegative sum by the total current. -/
public theorem tsum_by_total {V : Type} (F : Current V → Current V → ℝ≥0∞) :
    (∑' (a : Current V) (b : Current V), F a b) =
      ∑' q : Current V, ∑' p : {p : Current V × Current V // p.1 + p.2 = q},
        F p.val.1 p.val.2 := by
  rw [← ENNReal.tsum_prod (f := F)]
  exact (ENNReal.tsum_fiberwise (fun p : Current V × Current V => F p.1 p.2)
    (fun p => p.1 + p.2)).symm

end Phi44.Proofs.GPPS.Switch
