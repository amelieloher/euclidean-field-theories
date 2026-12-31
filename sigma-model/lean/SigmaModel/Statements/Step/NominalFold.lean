module

public import SigmaModel.Statements.Step.Low

/-! Tested folds of the nominal family (l.step.contract/fold, L1885–L1893, L2081–L2114). -/

@[expose] public section


namespace SigmaModel


/-- On sufficiently long periods gather commutes with folding on tested configurations.
Uses the absolute fibers from FoldTermBound. -/
def FoldGather.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) [Nonempty (Sph n)] (G : Type) [AddCommGroup G]
    (T : Periods G) (r M : ℕ) (u s δ : ℝ) (F : TermFamily 𝕜 n Lattice),
    0 < u → 0 ≤ s → F.IsRegular Periods.plane r M u s δ → T.Long (4 * (M : ℝ) + 4) →
      ∀ Y P E V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
        (T.foldTerms F).gather T M Y P E V =
          T.foldTerms (F.gather Periods.plane M) Y P E V

open Classical in
/-- A tested small lifted key reads the bulk value for a translation-covariant family (V3). -/
def FoldSmallCovariant.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) [Nonempty (Sph n)] (G : Type) [AddCommGroup G]
    (T : Periods G) (r M : ℕ) (u s δ w : ℝ) (F : TermFamily 𝕜 n Lattice),
    0 < u → 0 ≤ s → 2 < w → T.Long w → F.IsRegular Periods.plane r M u s δ →
    (∀ a Y P E V, F (Y + a) (P.image (· + a)) (E.image fun e => (e.1 + a, e.2)) V =
      F Y P E (fun x => V (x + a))) →
    ∀ Y P E (V : Config G n), Y ∈ P → Periods.plane.sites E ⊆ P →
      IsSmallSet w P → Periods.plane.Connected P →
      (∀ e ∈ E, ‖T.diff V (T.projEdge e)‖ < 4 * u) →
      T.foldTerms F (T.proj Y) (P.image T.proj) (E.image T.projEdge) V =
        F Y P E (fun x => V (T.proj x))

/-- The full nominal family, including the ball constant. Uses EnergyTerms,
NominalTerms and nominalStrengthDomain. -/
def NominalRegularity.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s →
    Uniformly n Cl fun m K X₀ =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (e v : Amb n) (h : IsFrame e v),
        let F := (X₀.restoration D h).nominal ((X₀.drop n : ℝ) : 𝕜)
          ((X₀.increment n : ℝ) : 𝕜)
        F.IsRegular Periods.plane 8 X₀.M' X₀.u' s (K * X₀.eps ^ 2 * X₀.big ^ m)

open Classical in
/-- The nominal fiber is absolutely summable on tested image graphs.
Uses NominalRegularity and FoldTermBound. -/
def NominalFoldAbsolute.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun {_} _ {_ G'} _ _ _ _ _ _ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
        let F := (X₀.restoration D h).nominal (X₀.drop n) (X₀.increment n)
        ∀ (Y : G') (P : Finset G') (E : Finset (EdgeOf G')) (V : Config G' n),
          (∀ e ∈ E, ‖X.T'.diff V e‖ < 4 * X₀.u') →
            Summable fun p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
              p.1.image X.T'.proj = P ∧ p.2.image X.T'.projEdge = E} =>
              ‖F (X.T'.lift Y) p.1.1 p.1.2 (fun x => V (X.T'.proj x))‖

end SigmaModel
