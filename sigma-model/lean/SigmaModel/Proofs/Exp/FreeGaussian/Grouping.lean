module

public import SigmaModel.Statements.Exp.Product
import SigmaModel.Proofs.Loc.Regions.CoverIncidences

/-!
# Matrix terms in `FreeGaussianIntegral` (L1457–L1463, L1499)

Summing the inclusion–exclusion weights over block sets recovers the full-region terms.
-/

public section

namespace SigmaModel.FreeGaussian

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] [Fintype G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem sum_walkSum (f : (R : Finset G') → X.freeIn s R → ℝ) :
    ∑ o, ∑ P, X.walkSum s f o P = ∑ x, f Finset.univ x := by
  classical
  have h (o : G') :
      ∑ P, X.walkSum s f o P =
        ∑ x : X.freeIn s Finset.univ,
          if X.T.blockOf X.g X.T' x = o then f Finset.univ x else 0 := by
    let w (R : Finset G') :=
      ∑ x : X.freeIn s R, if X.T.blockOf X.g X.T' x = o then f R x else 0
    have hw := LocCoverIncidences.proof w ∅ Finset.univ Finset.univ
      (Finset.empty_subset _) (by simp)
    rw [Finset.inter_self, Finset.powerset_univ] at hw
    change _ = w Finset.univ
    rw [hw]
    unfold StepOn.walkSum
    apply Finset.sum_congr rfl
    intro P _
    exact Finset.sum_congr rfl fun R hR => by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hR), Finset.empty_union]
  rw [Finset.sum_congr rfl (fun o _ => h o), Finset.sum_comm]
  simp


open Classical in
theorem total_matrix_eq :
    X.total s {.mat 0, .mat 1, .mat 2, .res} =
      ((∑ x : X.freeIn s Finset.univ,
          (X.matAt s Finset.univ 0 x + X.matAt s Finset.univ 1 x +
            (∑' j, X.matAt s Finset.univ (j + 2) x) + X.resAt s Finset.univ x) : ℝ) : 𝕜) := by
  unfold StepOn.total
  rw [Finset.sum_insert (by decide : TermKind.mat 0 ∉ {TermKind.mat 1, .mat 2, .res}),
    Finset.sum_insert (by decide : TermKind.mat 1 ∉ {TermKind.mat 2, .res}),
    Finset.sum_insert (by decide : TermKind.mat 2 ∉ {TermKind.res}),
    Finset.sum_singleton]
  simp only [StepOn.expo, ← RCLike.ofReal_sum, ← RCLike.ofReal_add]
  unfold StepOn.matExp StepOn.resExp
  rw [sum_walkSum, sum_walkSum, sum_walkSum, sum_walkSum]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    ite_false, ite_true, Fin.val_zero, Fin.val_one, Finset.sum_add_distrib]
  ring

end SigmaModel.FreeGaussian
