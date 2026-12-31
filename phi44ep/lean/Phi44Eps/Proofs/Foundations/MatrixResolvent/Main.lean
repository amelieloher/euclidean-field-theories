module

public import Phi44Eps.Statements.Foundations.FndB.SpectralMeasure
public import Phi44Eps.Statements.Foundations.FndB.Stationary
import Phi44Eps.Proofs.Foundations.MatrixResolvent.Abstract
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent

/-!
# Resolvents with matrices

Proofs of `Phi44Eps.MatrixResolvent.Stmt` and `Phi44Eps.SiteMatrixResolvent.Stmt` (paper `paper/phi44eps.tex`, lines 8316–8343). Both are the abstract result `IsSemigroupOf.matrix` for the semigroup of
the closed gradient form. The linearity of the semigroup follows from its symmetry.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Phi44Eps.Proofs

private theorem isSemigroupOf {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} (hB : IsUnit B.det) (hU : ContDiff ℝ 2 U) (hP : IsProbabilityMeasure (gibbsMeasure U)) :
    MatrixResolvent.IsSemigroupOf (diffusionSemigroup B (gibbsMeasure U)) (Semigroup.resolventCLM B (gibbsMeasure U)) := by
  have h := (diffusionSemigroupProperties X B U hB hU (gibbsMeasure U) rfl hP).2
  have hs (f h' : Lp ℝ 2 (gibbsMeasure U)) (t : ℝ) (ht : 0 ≤ t) := (h f).2.2.2.1 t h' ht
  exact
    { family := Semigroup.isResolventFamily_resolventCLM B
      map_add := fun t ht f g => ext_inner_left ℝ fun v => by rw [hs _ _ t ht, inner_add_right, inner_add_right, hs _ _ t ht, hs _ _ t ht]
      map_smul := fun t ht c f => ext_inner_left ℝ fun v => by rw [hs _ _ t ht, real_inner_smul_right, real_inner_smul_right, hs _ _ t ht]
      norm_le := fun t ht f => (h f).2.2.2.2.1 t ht
      cont := fun f => (h f).2.2.2.2.2.1
      laplace := fun κ hκ f => (h f).2.2.2.2.2.2 κ hκ }

/-- The action of `1 - S`. -/
private theorem sum_one_sub {Y E : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup E] [Module ℝ E] (S : Matrix Y Y ℝ) (w : Y → E) (x : Y) :
    ∑ y, (1 - S) x y • w y = w x - ∑ y, S x y • w y := by
  simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem matrixResolvent : Phi44Eps.MatrixResolvent.Stmt := by
  intro X Y _ _ _ _ B U hB hU hP S σ₀ hσ h₀ h₁ g
  obtain ⟨hI, hw, -, hT⟩ := (isSemigroupOf hB hU hP).matrix hσ h₀ h₁ g (Phi44Eps.matrixResolvent B (gibbsMeasure U) S g) fun _ => rfl
  refine ⟨hI, fun w => ?_, ?_⟩
  · rw [← hw w]
    refine forall_congr' fun x => ?_
    rw [sum_one_sub, sub_add_eq_add_sub, add_comm (w x), Semigroup.resolventCLM_apply]
  · simpa only [sum_one_sub, add_sub_assoc] using hT

theorem siteMatrixResolvent : Phi44Eps.SiteMatrixResolvent.Stmt := by
  intro X ι _ _ _ _ B U hB hU hP S a ha h₀ h₁ f
  obtain ⟨hI, hw, hn, hT⟩ := (isSemigroupOf hB hU hP).matrix ha h₀ h₁ f _ fun _ => rfl
  exact ⟨_, hw, fun x => ⟨hI x, rfl⟩, hn, hT⟩

end Phi44Eps.Proofs
