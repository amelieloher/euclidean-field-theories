module

public import SigmaModel.Statements.Stiff.ClockSupply
public import SigmaModel.Proofs.Pred.Incoming.ScalarHessian
public import SigmaModel.Proofs.Stiff.ChainEnd.LegalGrid

/-!
# `ChainEnd`: the estimates of one level of a reached chain
P2:L1463–1469, L4573–4582, L5819–5834. The induction hypothesis `Chain.Reached` gives
`ClockRules.Level` at every level. `Predictions`, on an auxiliary legal grid with the same fine
side, gives the precision and the sparse defect also at the last level.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff
open scoped ENNReal Matrix

namespace SigmaModel.ChainEnd

variable {d : ℕ} {r : ClockRules d} {D₀ H β : ℝ} {R : ℕ}
  {hs : (r.schedule D₀ H β R).Valid} {D : Chain (r.schedule D₀ H β R) hs}

/-- The estimates of level `i` of a chain which reaches the last level. -/
theorem level (hR : D.Reached r (r.schedule D₀ H β R).J)
    (i : Fin ((r.schedule D₀ H β R).J+1)) :
    letI := (r.schedule D₀ H β R).levelNeZero hs false i
    letI := (r.schedule D₀ H β R).levelNeZero hs true i
    r.Level i.val (D.b i.val) ((D.laws false).U i) (D.K false i) ((D.laws true).U i)
      (D.K true i) (D.κ i) := by
  have := (r.schedule D₀ H β R).levelNeZero hs false i
  have := (r.schedule D₀ H β R).levelNeZero hs true i
  have hi : i.val ≤ (r.schedule D₀ H β R).J := Nat.le_of_lt_succ i.isLt
  obtain ⟨hreg, ⟨hsym, hpair⟩, hbound, hker, hstrip, haff⟩ := hR.levels i hi
  refine ⟨hreg false, hreg true, hsym, hpair, hbound, hker, hstrip, haff, hR.jets i hi, ?_⟩
  intro h0
  obtain rfl : i = 0 := Fin.ext h0
  exact hR.first

/-- The strip bound on both grids. On the reference grid the difference vanishes. -/
theorem strip (hS : r.Sizes) (hR : D.Reached r (r.schedule D₀ H β R).J) (ref : Bool)
    (i : Fin ((r.schedule D₀ H β R).J+1)) :
    letI := (r.schedule D₀ H β R).levelNeZero hs ref i
    StripBound r.L r.α r.A r.E r.cK (D.K ref i)
      (planeFold ((r.schedule D₀ H β R).sideAt ref i) (convKer (D.κ i))) := by
  have := (r.schedule D₀ H β R).levelNeZero hs false i
  have := (r.schedule D₀ H β R).levelNeZero hs true i
  cases ref
  · exact (level hR i).strip
  · intro x y
    have hA : 0 ≤ r.A := hS.strip.1.le
    have hE : 0 ≤ r.E := hS.strip.2.1.le
    rw [(level hR i).kernel, sub_self, abs_zero]
    unfold stripWeight
    positivity

/-- The incoming kernel of every level is symmetric with zero row sums. -/
theorem kernel_symm (hd : 2 ≤ d) (hL : r.LocalTests)
    (hR : D.Reached r (r.schedule D₀ H β R).J) (ref : Bool)
    (i : Fin ((r.schedule D₀ H β R).J+1)) :
    letI := (r.schedule D₀ H β R).levelNeZero hs ref i
    (D.K ref i).transpose = D.K ref i ∧ ∀ x, ∑ y, D.K ref i x y = 0 := by
  have := (r.schedule D₀ H β R).levelNeZero hs ref i
  have hreg := ((hR.levels i (Nat.le_of_lt_succ i.isLt)).1 ref).1
  exact CutScalarHessian.proof (d+1) ((r.schedule D₀ H β R).sideAt ref i) (by omega)
    (hs.2.2.2.2.2.2.2.2.1 ref i (Nat.le_of_lt_succ i.isLt)) r.t.τ hL.valid.2.2.2.2.1 _ _
    hreg.1 hreg.2.1 hreg.2.2.1

/-- The precision and the sparse defect at every level, also at the last one. -/
theorem plane (hd : 2 ≤ d) (hS : r.Sizes) (hL : r.LocalTests)
    (hR : D.Reached r (r.schedule D₀ H β R).J) {b₁ : ℝ}
    (hP : ∀ b ≥ b₁, ∀ g : Grid, g.Legal → g.L = r.L →
      ∀ (k : ℕ) (κ : Lattice → ℝ) (K : Matrix g.X g.X ℝ),
        ReferenceBound r.F r.h r.CL b κ (r.κ₀ k) → K.transpose = K → (∀ x, ∑ y, K x y = 0) →
        StripBound r.L r.α r.A r.E r.cK K (planeFold g.fine (convKer κ)) →
        IsQuadratic r.c r.B r.csp K ∧
        SparseDefect r.ε r.csp K (planeFold g.fine (convKer κ)))
    (ref : Bool) (i : Fin ((r.schedule D₀ H β R).J+1)) (hb : b₁ ≤ D.b i.val)
    (hn : r.L * r.L + 3 * r.L ≤ (r.schedule D₀ H β R).sideAt ref i) :
    letI := (r.schedule D₀ H β R).levelNeZero hs ref i
    IsQuadratic r.c r.B r.csp (D.K ref i) ∧
    SparseDefect r.ε r.csp (D.K ref i)
      (planeFold ((r.schedule D₀ H β R).sideAt ref i) (convKer (D.κ i))) := by
  have := (r.schedule D₀ H β R).levelNeZero hs ref i
  have hL2 : 2 ≤ r.L := by have := hS.side.1; omega
  obtain ⟨c, hc, hg⟩ := exists_legalGrid r.L _ hL2 hn
  have hsym := kernel_symm hd hL hR ref i
  exact hP (D.b i.val) hb _ hg rfl i.val (D.κ i) (D.K ref i)
    (hR.levels i (Nat.le_of_lt_succ i.isLt)).2.2.1 hsym.1 hsym.2 (strip hS hR ref i)

end SigmaModel.ChainEnd
