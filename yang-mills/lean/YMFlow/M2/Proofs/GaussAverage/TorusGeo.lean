module

public import YMFlow.M2.Proofs.GaussAverage.Lattice
import YMFlow.Lib.LatticeSym.LatticeSym03

/-!
# l.gaussaverage, helper: links of the torus and their lifts

Distances of the torus are at most those of lifts in `ℤ⁴`, every torus link has a lift, and the sum over
the tuples of torus links of the sums over their lifts is the sum over the tuples of links of `ℤ⁴`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {L : ℕ+}

theorem ldist_proj_le (e f : Link ℤ) : ldist (projLink L e) (projLink L f) ≤ ldist e f :=
  (@Lib.LatticeSym.pdist_proj_le _ e.1 f.1)

theorem tupleDiam_proj_le {l : ℕ} (E : Fin l → Link ℤ) :
    tupleDiam (fun i => projLink L (E i)) ≤ tupleDiam E := by
  unfold tupleDiam
  refine Finset.sup_le fun st _ => ?_
  exact (ldist_proj_le _ _).trans
    (Finset.le_sup (f := fun st : Fin l × Fin l => ldist (E st.1) (E st.2)) (Finset.mem_univ st))

theorem projLink_liftPt (e : Link (Torus L)) : projLink L (liftPt e.1, e.2) = e := by
  refine Prod.ext (funext fun k => ?_) rfl
  simp [projLink, proj, liftPt]

/-- The tuples of torus links with lifts of each link are the tuples of links of `ℤ⁴`. -/
def liftEquiv (L : ℕ+) (j : ℕ) :
    (Σ es : Fin j → Link (Torus L), (i : Fin j) → {f : Link ℤ // projLink L f = es i}) ≃
      (Fin j → Link ℤ) :=
  (Equiv.sigmaCongrRight fun (es : Fin j → Link (Torus L)) => (Equiv.subtypePiEquivPi
    (p := fun i (f : Link ℤ) => projLink L f = es i)).symm.trans
      (Equiv.subtypeEquivRight fun _ => funext_iff.symm)).trans
    (Equiv.sigmaFiberEquiv fun (E : Fin j → Link ℤ) i => projLink L (E i))

theorem tsum_lifts (L : ℕ+) {j : ℕ} (g : (Fin j → Link ℤ) → ℝ≥0∞) :
    ∑' es : Fin j → Link (Torus L), ∑' fs : (i : Fin j) → {f : Link ℤ // projLink L f = es i},
      g (fun i => (fs i).1) = ∑' E : Fin j → Link ℤ, g E := by
  rw [← ENNReal.tsum_sigma' (fun p : (Σ es : Fin j → Link (Torus L),
    (i : Fin j) → {f : Link ℤ // projLink L f = es i}) => g (fun i => (p.2 i).1))]
  exact Eq.trans (tsum_congr fun p => rfl) ((liftEquiv L j).tsum_eq g)

end YMFlow.M2.Proofs.GaussAverage
