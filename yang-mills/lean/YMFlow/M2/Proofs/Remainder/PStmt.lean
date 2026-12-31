module

public import YMFlow.M2.Proofs.Remainder.PHas

/-!
# The clause `Periodisation` of x.remainder (09:23-25)

The torus derivative of `𝓡` is the sum over the fundamental domain of the derivatives of `r_{ι k} ∘ per`
(`hasSum_torus`); each of these is the sum over the tuples of lifts of the derivatives of `r_{ι k}` at the
periodic field (`dirDeriv_periodic`); fixing the lift of the first link (`reindex_periodic`, with the
covariance `remTerm_pBij`) gives the sum over the links of `ℤ⁴` above the others of the sums over all
the terms. The absolute convergence is (e.everyfield) at `R = 0` (`summable_joint`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The clause `Periodisation`. -/
theorem periodisation (hE : Facts.Calc.ExpBoundsStmt N) (hS : Facts.SU.Stmt N) :
    M2.Remainder.Periodisation N ε K := by
  intro q c Cj F m hm W A
  obtain ⟨c0, C0, -, -, hev⟩ := everyFieldRem (K := K) hE hS q c Cj
  have hsm := (hev F m hm W).1
  refine ⟨remainderR_smooth F m hm q W hE hS, ?_⟩
  intro j' hj' e es Xs d
  have hfin : M2.everyFieldSumFam (F.remTerm m hm q W) (periodic (F.side m) A) e 0 j' ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hev F m hm W).2 _ e 0 le_rfl j' hj')
  have hjoint := summable_joint (F.remTerm m hm q W) hsm (periodic (F.side m) A) e hj' hfin es Xs
  have h1 : ∀ fs : (∀ i, Lifts (F.side m) (es i)), Summable fun t =>
      |dirDeriv (F.remTerm m hm q W t) (periodic (F.side m) A) (Fin.cons e fun i => (fs i).1) Xs| :=
    fun fs => hjoint.comp_injective (i := fun t => (t, fs)) fun t t' h => (Prod.mk.inj h).1
  refine ⟨h1, ?_, ?_⟩
  · have hsw : Summable fun p : (∀ i, Lifts (F.side m) (es i)) × F.RemIdx m q =>
        |dirDeriv (F.remTerm m hm q W p.2) (periodic (F.side m) A)
          (Fin.cons e fun i => (p.1 i).1) Xs| :=
      ((Equiv.prodComm _ _).summable_iff (f := fun p : F.RemIdx m q ×
        (∀ i, Lifts (F.side m) (es i)) => |dirDeriv (F.remTerm m hm q W p.1) (periodic (F.side m) A)
          (Fin.cons e fun i => (p.2 i).1) Xs|)).2 hjoint
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun fs => ?_) hsw.prod
    have := norm_tsum_le_tsum_norm (f := fun t => dirDeriv (F.remTerm m hm q W t)
      (periodic (F.side m) A) (Fin.cons e fun i => (fs i).1) Xs) (by simpa only [Real.norm_eq_abs] using h1 fs)
    simpa only [Real.norm_eq_abs] using this
  · have e2 : ∀ k : PDom F m q, dirDeriv (rho F m hm q W k) A
        (Fin.cons (projLink (F.side m) e) es) Xs = ∑' fs : (∀ l, Lifts (F.side m)
          ((Fin.cons (projLink (F.side m) e) es : Fin (j' + 1) → Link (Torus (F.side m))) l)),
          dirDeriv (F.remTerm m hm q W (pIota F m q k)) (periodic (F.side m) A)
            (fun l => (fs l).1) Xs := fun k =>
      (dirDeriv_periodic (F.remTerm m hm q W (pIota F m q k)) (remZ F m q (pIota F m q k))
        (dependsOn_remTerm F m hm q W _) (hsm _) A (Fin.cons (projLink (F.side m) e) es) Xs
        (by omega)).2
    have h := hasSum_torus F m hm q W hE hS (by omega) (by omega) A
      (Fin.cons (projLink (F.side m) e) es) Xs
    rw [show (fun k : PDom F m q => dirDeriv (rho F m hm q W k) A
        (Fin.cons (projLink (F.side m) e) es) Xs) = _ from funext e2] at h
    have := reindex_periodic (F.remTerm m hm q W) (pIota F m q) (pBij F m q)
      (remTerm_pBij F m q hm W) A e es Xs h hjoint
    exact this

end YMFlow.M2.Proofs.Remainder
