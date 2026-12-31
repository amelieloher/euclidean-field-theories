module

public import SigmaModel.Defs.Replace.Energy

/-!
# u.cpt.replace/fill-saving (P2:L1406–1436)
Select a boundary with small trace and exterior tail, then route the
quadratic cross term. These estimates have no L-dependent constants.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.Replace

noncomputable section

/-- The square is nonempty even at radius zero. -/
def edgeBoxDistance {R : ℕ} (x : Site R R) (m : ℕ) (e : Bond R) : ℕ :=
  ⨅ y : ball x m, bondDistance y e

def exteriorTail {R : ℕ} [NeZero R] (η : ℝ)
    (q : Config (Site R R) 3) (x : Site R R) (m : ℕ) : ℝ :=
  ∑ e ∈ Finset.univ \ insideBonds (ball x m),
    Real.exp (-η * edgeBoxDistance x m e) * chord q e ^ 2

end
end SigmaModel.Replace

namespace SigmaModel

/-- P2:L1406–1410. Restrict the candidate upper radius to 3 floor(l)
so the integer l.cpt.changes statement can be used without a larger side
threshold; for l≥8 there are still at least l/2 candidates. -/
def CompactReplaceBoundary.Stmt : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B η' : ℝ, 0 < B ∧ 0 < η' ∧
    ∀ R : ℕ, ∀ [NeZero R], ∀ P : Problem R,
      P.Local → P.u ≤ 1 → ∀ l : ℝ, 8/P.u ≤ l → l ≤ P.u^(-5/4:ℝ) →
    ∃ m : ℕ, 2*l ≤ m ∧ m ≤ 3*radius l ∧
      boundaryPower P.q P.x m 2 + lambda P.d * boundaryPower P.q P.x m p +
        exteriorTail η P.q P.x m ≤
          B * scale (lambda P.d) P.u * (P.F (4*l)-P.F l)/l + B*Real.exp (-η'*l)

/-- P2:L1411–1424. Pair routing for the quadratic cross term, with the
unchanged exterior tail. No sign on individual matrix entries is needed. -/
def CompactReplaceQuadraticSaving.Stmt : Prop :=
  ∀ c C rate : ℝ, 0 < c → 0 < C → 0 < rate →
    ∃ a B η : ℝ, 0 < a ∧ 0 < B ∧ 0 < η ∧
    ∀ R : ℕ, ∀ [NeZero R], ∀ K : Matrix (Site R R) (Site R R) ℝ,
      IsQuadratic c C rate K → ∀ x : Site R R, ∀ m : ℕ, 2 ≤ m → 4*m+3 ≤ R →
    ∀ q v : Config (Site R R) 3, (∀ y ∉ ball x (m-1), v y = q y) →
      a * (∑ e ∈ insideBonds (ball x m), chord q e ^ 2) -
        B * (∑ e ∈ insideBonds (ball x m), chord v e ^ 2) -
        B * exteriorTail η q x m ≤ spinQuadratic K q - spinQuadratic K v

end SigmaModel
