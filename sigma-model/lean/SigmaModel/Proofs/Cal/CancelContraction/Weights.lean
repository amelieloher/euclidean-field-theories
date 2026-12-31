module

public import SigmaModel.Proofs.Cal.CancelRecursion.Weights
public import SigmaModel.Proofs.Cal.CancelContraction.PatchBoundary

/-!
# The three modes of the cancellation recursion as a convex combination, P2:L4939–4944
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Cal Stiff Bg MeasureTheory
open CalCancelRecursion (weight)

variable {s : Schedule} {hs : s.Valid} {r : Rules} {D : Chain s hs} {l : ℕ}
    {i₀ i₁ : Fin (s.J+1)} {m : ℕ} {ε B : ℝ} {mode : Option Bool} {S : SmoothTests s l}
    {child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc}

noncomputable section

/-- Only the designated child or its block contributes to the next test. -/
@[expose] def children (s : Schedule) (hs : s.Valid) (mode : Option Bool)
    (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
    (i : Fin s.J) (y : (s.grid hs true i).Y) : Finset (s.grid hs true i).X :=
  if mode = none then {child i y} else (s.grid hs true i).block y

/-- The three modes have nonnegative weights of mass one on the chosen children. -/
theorem children_weights (i : Fin s.J) (y : (s.grid hs true i).Y)
    (hφ : IsBump r.φ) (hg : (s.grid hs true i).Legal) (hL : 10 ≤ (s.grid hs true i).L)
    (hchild : mode = none → ∀ j y, (s.grid hs true j).index (child j y) = y) :
    let A := children s hs mode child i y
    let W := weight s hs r.φ mode child i y
    (∀ x, 0 ≤ W x) ∧
    (∀ x ∈ A, (s.grid hs true i).index x = y) ∧
    (∀ x ∉ A, W x = 0) ∧ ∑ x ∈ A, W x = 1 := by
  classical
  intro A W
  have hrem : (s.grid hs true i).remainder = 0 := by
    change referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J i -
      s.L * referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J (i+1) = 0
    unfold referenceSide
    rw [show s.J - (i : ℕ) = s.J - (i + 1) + 1 by omega, pow_succ]
    exact Nat.sub_eq_zero_of_le (le_of_eq (by ring))
  have hB := CalCancelRecursion.weight_blocks (mode := mode) i hφ hg hrem hL hchild
    (show 20 ≤ 20 by decide) (fun _ => Finset.univ) (Or.inl rfl)
  have hindex : ∀ x ∈ A, (s.grid hs true i).index x = y := by
    intro x hx
    by_cases hm : mode = none
    · have hA : A = ({child i y} : Finset (s.grid hs true i).X) := ite_eq_left hm
      rw [hA] at hx
      have ht := Finset.mem_singleton.1 hx
      rw [ht]
      exact hchild hm i y
    · exact (CalCancelRecursion.mem_block i y x).1 (by simpa [A, children, hm] using hx)
  have hzero : ∀ x ∉ A, W x = 0 := by
    intro x hx
    rcases mode with _ | _ | _
    · have hA : A = ({child i y} : Finset (s.grid hs true i).X) := ite_eq_left rfl
      rw [hA] at hx
      exact ite_eq_right (fun he => hx (Finset.mem_singleton.2 he))
    · have he : x ∉ (s.grid hs true i).block y := by simpa [A, children] using hx
      exact ite_eq_right he
    · have hi : (s.grid hs true i).index x ≠ y := fun he => hx
        (by simpa [A, children] using (CalCancelRecursion.mem_block i y x).2 he)
      change (s.grid hs true i).Q r.φ y x = 0
      unfold Grid.Q
      rw [show (s.grid hs true i).raw r.φ y x = 0 from ite_eq_right hi, zero_div]
  refine ⟨hB.1 y, hindex, hzero, ?_⟩
  rw [← hB.sum y]
  exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hzero x hx

/-- The unpinned recursion is the same weighted sum on every good coarse patch. -/
theorem recursive_children_sum {F : TensorTests s l} (i : Fin s.J) (y : (s.grid hs true i).Y)
    (χ : PassProfile 1 2) (hrec : S.Recursive D r χ mode child i₀ i₁ m ε F)
    (h₀ : i₀ < i.castSucc) (h₁ : i.succ ≤ i₁)
    (hzero : ∀ x ∉ children s hs mode child i y, weight s hs r.φ mode child i y x = 0)
    (V : Level s true i.succ) (hV : cancelGood i.succ y m ε V) :
    S.f i.succ y V = ∑ x ∈ children s hs mode child i y, weight s hs r.φ mode child i y x •
      ∫ q, S.cutoff hs χ i.castSucc x m ε q ∂residual D r i (V ∘ S.retraction i.succ y) := by
  have h := hrec i h₀.le h₁ y V hV
  dsimp only at h
  simp only [Ne.symm h₀.ne, ite_false] at h
  let f (x : (s.grid hs true i).X) :=
    ∫ q, S.cutoff hs χ i.castSucc x m ε q ∂residual D r i (V ∘ S.retraction i.succ y)
  refine h.trans ((CalCancelRecursion.weight_sum_smul (φ := r.φ) (mode := mode)
    (child := child) i y f).symm.trans ?_)
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [hzero x hx, zero_smul]

end

end SigmaModel.CalCancelContraction

