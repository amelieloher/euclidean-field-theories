module

public import SigmaModel.Defs.Ends.Selection
public import SigmaModel.Statements.Replace.Replacement
public import SigmaModel.Statements.Replace.Spread
public import SigmaModel.Statements.Moves.Selection
public import SigmaModel.Statements.Compact.Changes

/-!
# u.cpt.mass-fill, u.cpt.ordinary-replace (P2:L1651–1684)
The filling and ordinary search share the same support, chord and energy tests.
The sparse threshold precedes the local regularity constants. The polynomial
bound on the matching margin enters only the final small-δ threshold.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

noncomputable section

/-- P2:L1651–1669. Start either at a high weighted sum or at a square with
mass above the threshold. The search centre is within a fixed radius of that
site, even in the latter case (doubling from the smaller seed).
The two-sided power comparison and the unit energy drop hold for one filling. -/
def CompactMassFill.Stmt : Prop :=
  ∀ (M : ℝ), 10 < M → CompactReplaceFillAt (M/4) → ∀ π : PassProfile 1 2,
    ∃ Mstar : ℝ, 0 < Mstar ∧
    ∀ C cr cstar Cstar csp agr : ℝ,
      0 < C → 0 < cr → 0 < cstar → 0 < Cstar → 0 < csp → 0 < agr →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ 1 → 0 < τ → τ ≤ τ₀ →
    ∀ T : ℝ, 0 < T → M * (8*T) ^ (1/p) < τ/16 →
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1/2 ∧
    ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
    let l := ⌊1/ω⌋₊
    let dstar := Real.exp (-6) * Mstar * (l : ℝ) ^ (2-p) / 4
    ∃ k : ℕ, 3*l ≤ k ∧
    ∀ A : ℝ, 0 < A → ∀ D : ℕ,
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ d : Tests, d.Valid → d.penProfile = π → d.ζ = ζ → d.τ = τ →
      d.T = T → d.rate = ω → d.δ ≤ δ₀ →
    ∀ (s₀ R : ℕ) [NeZero R], (s₀ : ℝ) ≤ A * (1+|Real.log d.δ|)^D →
      (2000 : ℝ) * (d.δ ^ (-5/4:ℝ) + s₀ + 1) ≤ R → 100*(k+1) ≤ R →
    ∀ (U : Config (Site R R) 3 → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C cr U → IsScalarHessian U K →
      IsQuadratic cstar Cstar csp K → IncrementMatch true τ C agr s₀ U U →
    ∀ (q : Config (Site R R) 3), Ecut ω q ≤ 6*T →
    ∀ x : Site R R,
      (3*T < weightedEnergy ω q x ∨ Mstar * (l : ℝ) ^ (2-p) ≤ squarePower q x l) →
    ∃ y ∈ ball x k, ∃ m : ℕ, 2*l ≤ m ∧ m ≤ 3*l ∧
      ∃ q', ReplacementCandidate d U y (m-1) q q' ∧
        spinEnergy d U q' ≤ spinEnergy d U q - 1 ∧
        replacementBalance q q' (ball y (m-1)) ≤ -2*dstar

/-- P2:L1671–1684. Either the doubled-chord search finds a seed for the
preceding filling, or it gives an ordinary endpoint. The latter has either
the small new-chord maximum test or the single-site variation test.
The search starts at either end of the selecting bond in P.central.
Cw is the constant of the exponential bond-weight sum (P2:L1671–1675). -/
def CompactOrdinaryReplace.Stmt : Prop :=
  ∀ M : ℝ, 10 < M → CompactReplacementAt M →
    ∀ cstar Cstar csp : ℝ, 0 < cstar → 0 < Cstar → 0 < csp →
    ∃ ε : ℝ, 0 < ε ∧
    ∀ Mstar Cw : ℝ, 0 < Mstar → 0 < Cw →
    ∀ C cr agr : ℝ, 0 < C → 0 < cr → 0 < agr →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ 1 → 0 < τ → τ ≤ τ₀ →
    ∃ T₀ : ℝ, 0 < T₀ ∧ M * (8*T₀) ^ (1/p) < τ/16 ∧
    ∀ T : ℝ, 0 < T → T ≤ T₀ →
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1/2 ∧
    ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
    let l := ⌊1/ω⌋₊
    ∀ A : ℝ, 0 < A → ∀ D : ℕ,
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ k : ℕ, 0 < k ∧
    ∀ (R : ℕ) [NeZero R], 100*(k+1) ≤ R →
    ∀ P : Problem R,
      P.d.Valid → P.d.ζ = ζ → P.d.τ = τ → P.d.T = T → P.d.rate = ω →
      P.d.δ = δ → P.Quadratic cstar Cstar csp ε → P.Regular C cr agr →
      (2000 : ℝ) * (δ ^ (-5/4:ℝ) + P.s₀ + 1) ≤ R →
      (P.s₀ : ℝ) ≤ A * (1+|Real.log δ|)^D →
      Ecut ω P.q ≤ 6*T → δ ≤ P.u →
    (∃ y ∈ ball P.x k, Mstar * (l : ℝ) ^ (2-p) ≤ squarePower P.q y l) ∨
    ∃ y ∈ ball P.x k, ∃ r ≤ k, ∃ q',
      ReplacementCandidate P.d P.U y r P.q q' ∧
      OrdinaryReplacementTest P.d Cw (T/8) P.q q' (ball y r)

/-- Joint choices at the same local parameters, ready for the switch of P2:L1694–1700.
The common filling constant M comes from compactReplacementWithFill.
The radius k includes the travel of the ordinary search and of the filling search. -/
def CompactReplacementChoices.Stmt : Prop :=
  ∀ M : ℝ, 10 < M → CompactReplaceFillAt (M/4) → CompactReplacementAt M →
    ∀ cstar Cstar csp : ℝ, 0 < cstar → 0 < Cstar → 0 < csp →
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (π : PassProfile 1 2) (Cw : ℝ), 0 < Cw →
    ∃ Mstar : ℝ, 0 < Mstar ∧
    ∀ C cr agr : ℝ, 0 < C → 0 < cr → 0 < agr →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ 1 → 0 < τ → τ ≤ τ₀ →
    ∃ T₀ : ℝ, 0 < T₀ ∧ M*(8*T₀) ^ (1/p) < τ/16 ∧
    ∀ T : ℝ, 0 < T → T ≤ T₀ →
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1/2 ∧
    ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
    let l := ⌊1/ω⌋₊
    let dstar := Real.exp (-6) * Mstar * (l : ℝ) ^ (2-p) / 4
    ∀ A : ℝ, 0 < A → ∀ D : ℕ,
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ d : Tests, d.Valid → d.penProfile = π → d.ζ = ζ → d.τ = τ →
      d.T = T → d.rate = ω → d.δ ≤ δ₀ →
    ∃ k : ℕ, 0 < k ∧
    ∀ (s₀ R : ℕ) [NeZero R],
      (s₀ : ℝ) ≤ A*(1+|Real.log d.δ|)^D →
      (2000 : ℝ) * (d.δ ^ (-5/4:ℝ) + s₀ + 1) ≤ R → 100*(k+1) ≤ R →
    ∀ (U : Config (Site R R) 3 → ℝ)
      (K Kbar : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C cr U → IsScalarHessian U K →
      IncrementMatch true τ C agr s₀ U U →
      IsQuadratic cstar Cstar csp K → IsQuadratic cstar Cstar csp Kbar →
      SparseDefect ε csp K Kbar →
      (∀ a x y, Kbar (x+a) (y+a) = Kbar x y) →
      ReplacementChoices d U Cw dstar l k

end
end SigmaModel
