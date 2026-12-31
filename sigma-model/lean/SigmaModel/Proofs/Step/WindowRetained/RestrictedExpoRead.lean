module

public import SigmaModel.Proofs.Step.WindowRetained.OriginGrouping

/-! Deterministic local and grouped exponent sums at any origin of the gather ball,
LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

theorem restrictedExpo_eq {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {n : ℕ} (X : StepOn ℝ n G G') (s : StepState n G G') (j : Fin 2)
    (P : Finset G') (o : G') (ho : wide X.g X.T' X.M 20 {o} ⊆ P) :
    let R := P.powerset.filter (fun S => wide X.g X.T' X.M 20 (insert o S) ⊆ P);
    restrictedExpo X s j P o =
      (if j = 0 then X.locExp s o else 0) +
      (∑ S ∈ R, X.matExp s j.castSucc o S) +
      ∑ S ∈ R, X.polyExp s (j.val+1) o S := by
  dsimp only
  let R := P.powerset.filter (fun S => wide X.g X.T' X.M 20 (insert o S) ⊆ P)
  have hR : ∅ ∈ R := by simp [R,ho]
  have hloc : (∑ S ∈ R, X.expo s .loc o S) = X.locExp s o := by
    rw [sum_eq_single ∅]
    · simp [StepOn.expo]
    · intro S _ hS
      simp [StepOn.expo,hS]
    · exact fun h => (h hR).elim
  unfold restrictedExpo
  rw [sum_add_distrib,sum_add_distrib]
  split_ifs
  · rw [hloc]
    simp [StepOn.expo]
  · simp [StepOn.expo]

theorem restrictedExpo_plane_eq {n : ℕ} (X : StepOn ℝ n Lattice Lattice)
    (s : StepState n Lattice Lattice) (j : Fin 2)
    (P : Finset Lattice) (o : Lattice) (ho : wide X.g X.T' X.M 20 {o} ⊆ P) :
    let R := P.powerset.filter (fun S => wide X.g X.T' X.M 20 (insert o S) ⊆ P)
    restrictedExpo X s j P o =
      (if j = 0 then X.locExp s o else 0) +
      (∑ S ∈ R, X.matExp s j.castSucc o S) +
      ∑ S ∈ R, X.polyExp s (j.val+1) o S := by
  dsimp only
  have h := restrictedExpo_eq X s j P o ho
  dsimp only at h
  have hinsert (S : Finset Lattice) :
      @insert Lattice (Finset Lattice) (@Finset.instInsert Lattice
        (Classical.decEq Lattice)) o S = insert o S := by
    ext x
    simp
  rw [h]
  congr 1
  · congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, hinsert]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, hinsert]

end SigmaModel.WindowRetained
