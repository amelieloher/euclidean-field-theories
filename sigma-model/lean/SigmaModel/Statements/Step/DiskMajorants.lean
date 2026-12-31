module

public import SigmaModel.Statements.Step.RestoredDisk

/-! Local majorants for normalized disk outputs (L7017–L7037). -/

@[expose] public section


namespace SigmaModel


/-- Local uniform convergence before summing the two final cover joins. The underlying raw
cover series are controlled by Exp.LogJoinBounds. The new joins use CoverChangesAbsolute. -/
def RestoredJoinMajorants.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X₀ =>
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T' : Periods G')
        (D : ℂ → BulkPart ℂ n) (X : ℂ → StepOn ℂ n G G') (r : ℕ) (δ κ w : ℝ)
        (U : Set ℂ), IsOpen U → (∀ z, (X z).T' = T') →
        (∀ z ∈ U, (X z).IsOver X₀ (D z) r K δ κ w true) →
        ∀ (e v : Amb n) (h : IsFrame e v) (a : ℂ), a ∈ U →
          (∀ z ∈ U, ‖(X₀.restoration (D z) h).strength - (X₀.b : ℂ)‖ ≤ X₀.b / 4) →
          ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ U ∧
            (∀ P J (V : Config G' n), DiskMajorized (Metric.ball a ε) fun E z =>
              joinCoverSummand (X z).coverOut (fun P : Restoration.ChangeKey T' => P.1)
                (fun P => (X₀.restoration (D z) h).changeOn T' (X z).smoothOut P.1)
                P J E V) ∧
            ∀ P J (V : Config Lattice n), DiskMajorized (Metric.ball a ε) fun E z =>
              let Y := X₀.onPlane (D z)
              joinCoverSummand Y.coverOut
                (fun P : Restoration.ChangeKey Periods.plane => P.1)
                (fun P => (X₀.restoration (D z) h).changeOn Periods.plane Y.smoothOut P.1)
                P J E V

variable {G : Type} [AddCommGroup G] {n : ℕ}

theorem splitRestoredTerms_add (T : Periods G) (w : ℝ) (F : TermFamily ℂ n G) :
    splitRestoredTerms T w true F + splitRestoredTerms T w false F = F := by
  classical
  funext o P E V
  by_cases hp : T.HasSmallLift w P <;> simp [splitRestoredTerms, hp]

theorem splitRestoredCover_add (T : Periods G) (w : ℝ) (W : WeightFamily ℂ n G) :
    splitRestoredCover T w true W + splitRestoredCover T w false W = W := by
  classical
  funext P E V
  by_cases hp : T.HasSmallLift w P <;> simp [splitRestoredCover, hp]

end SigmaModel
