module

public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.Foundations.Fnd.GPPS.Magnetisation
public import Phi44.Statements.S9.ExtremalMeasures

/-!
# The GPPS uniqueness criterion

At zero field, Lemma 9.2 turns vanishing plus-state magnetisation into
uniqueness. The remaining input is the implication from small free-state
two-point functions to vanishing plus-state magnetisation.
-/

public section

namespace Phi44.Proofs

/-- The magnetisation implication suffices for uniqueness by Lemma 9.2. -/
theorem gppsCriterion_of_magnetisation (hExtremal : ExtremalMeasures.Stmt)
    (hMagnetisation : GPPSMagnetisation.Stmt) : GPPSCriterion.Stmt := by
  intro g hg lam ν hFree hSmall
  obtain ⟨_, hLargest, _, hSlope, _, hUnique⟩ := hExtremal g hg lam
  obtain ⟨γ, hγ, _⟩ := hLargest
  have hDeriv := (hSlope γ hγ).2.2
  rw [hMagnetisation g hg lam ν hFree hSmall γ hγ] at hDeriv
  exact hUnique hDeriv

/-- The uniqueness criterion used in `paper/phi44.tex`, line 2898. -/
theorem gppsCriterion_of (h1 : ExtremalMeasures.Stmt) (_h2 : DataGibbsIsProbability.Stmt)
    (h3 : GPPSMagnetisation.Stmt) : GPPSCriterion.Stmt :=
  gppsCriterion_of_magnetisation h1 h3

end Phi44.Proofs
