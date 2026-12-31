module

public import SigmaModel.Defs.Pred.Matrix

/-!
# u.clk.lift-identities, u.clk.divergence
P2:L2355–2360, L2384–2396. Graph distances, equal splitting at all shortest lifts.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Matrix ENNReal

namespace SigmaModel

/-- Numerical geometry, independent of the period and of the matrix. -/
def CutShortestLift.Stmt : Prop :=
  ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ D : Matrix (Site R R) (Site R R) ℝ,
    (∀ z, 0 < shortestCount R z) ∧
    (∀ x, (Function.support (shortestLift R D x)).Finite) ∧
    planeFold R (shortestLift R D) = D ∧
    (∀ x y z : Lattice,
      shortestLift R D (x + R • z) (y + R • z) = shortestLift R D x y) ∧
    (D.transpose = D → ∀ x y, shortestLift R D x y = shortestLift R D y x) ∧
    ((∀ x, ∑ y, D x y = 0) → ∀ x, HasSum (shortestLift R D x) 0) ∧
    ((∀ x y z, D (x + z) (y + z) = D x y) →
      ∀ x y, shortestLift R D x y = shortestLift R D 0 (y - x)) ∧
    ((∀ x y, D (-x.1, x.2) (-y.1, y.2) = D x y) →
      ∀ x y, shortestLift R D (fun j => if j = 0 then -x j else x j)
        (fun j => if j = 0 then -y j else y j) = shortestLift R D x y) ∧
    ((∀ x y, D (x.2, x.1) (y.2, y.1) = D x y) →
      ∀ x y, shortestLift R D (swapAxes x) (swapAxes y) = shortestLift R D x y)

/-- The amplitude is explicit. C depends on the entry rate alone, uniformly in
the strip amplitudes, width L, period and remainder (P2:L2390). -/
def CutDivergence.Stmt : Prop :=
  ∀ rate : ℝ, 0 < rate →
    ∃ C : ℝ, 0 < C ∧
    ∀ (α A D : ℝ), 0 < α → α < rate / 8 → 0 ≤ A → 0 ≤ D → ∀ (g : Grid), g.Legal →
      ∀ K : Matrix g.X g.X ℝ, K.transpose = K → (∀ x, ∑ y, K x y = 0) →
      StripBound g.L α A D rate K 0 →
      ∃ B : Edge → Edge → ℝ, DivergenceForm (shortestLift g.fine K) B ∧
        (∀ e f, |B e f| ≤ C * A * (1 + D) / g.L *
          Real.exp (-rate * stepNorm (e.1 - f.1) / 4)) ∧
        (∀ e f, B e f = B f e) ∧
        (∀ e f z, B (e.1 + g.fine • z, e.2) (f.1 + g.fine • z, f.2) = B e f) ∧
        ∀ e f, |B e f| ≤ C * A / g.L *
          stripWeight g.L α D ((Periods.square g.fine g.fine).proj e.1) *
          Real.exp (-rate * stepNorm (e.1 - f.1) / 4)

/-- Shortest lift retains entry decay and its smaller strip moment.
Constants depend only on the rate gap, independent of side and amplitudes.
P2:L2355–2360, L2995–3013. -/
def CutShortestLiftMoment.Stmt : Prop :=
  ∀ h rate : ℝ, 0 < h → h < rate →
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ (B : ℝ) (D : Matrix (Site R R) (Site R R) ℝ), 0 ≤ B →
      (∀ x y, |D x y| ≤ B * Real.exp (-rate * siteDist x y)) →
      (∀ x y, |shortestLift R D x y| ≤ B * Real.exp (-rate * stepNorm (x-y))) ∧
      (∀ x, Summable (fun y => |shortestLift R D x y| *
        (1 + stepNorm (x-y) : ℝ)^2 * Real.exp (h * stepNorm (x-y))) ∧
        (∑' y, |shortestLift R D x y| *
          (1 + stepNorm (x-y) : ℝ)^2 * Real.exp (h * stepNorm (x-y))) ≤ C * B) ∧
      driftStripNorm (shortestLift R D 0) h ≤ ENNReal.ofReal (C * B)

/-- Fourier inversion in a smaller strip, including on finite periods.
The constant depends only on h and the rate gap.
P2:L2384, L2400–2402, L2987–2991, L3240. -/
def CutStripEntries.Stmt : Prop :=
  ∀ h rate : ℝ, 0 < rate → rate < h →
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : Lattice → ℝ) (B : ℝ),
      0 ≤ B → (∀ x, κ (-x) = κ x) →
      Summable (fun x => |κ x| * Real.exp (h * stepNorm x)) →
      driftStripNorm κ h ≤ ENNReal.ofReal B →
      (∀ x, |κ x| ≤ C * B * Real.exp (-rate * stepNorm x)) ∧
      ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ x y,
        |planeFold R (convKer κ) x y| ≤ C * B * Real.exp (-rate * siteDist x y)

end SigmaModel
