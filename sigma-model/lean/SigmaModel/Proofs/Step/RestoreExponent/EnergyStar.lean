module

public import SigmaModel.Proofs.Step.ChangeBounds.Graph
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! The diagonal kinetic graph is the unit star (RestoreExponent, L2070–L2080). -/

public section

namespace SigmaModel.RestoreExponentProof

open Classical LocSiteSums ChangeBoundsProof

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem sym_step (γ : Bool × Bool × Bool) (i : Fin 2) :
    ∃ j : Fin 2, sqMap γ (toPlane (unitStep i)) = step 0 0 j ∨
      sqMap γ (toPlane (unitStep i)) = -step 0 0 j := by
  rcases γ with ⟨a,b,c⟩
  fin_cases i <;> cases a <;> cases b <;> cases c <;> decide

private theorem sym_neg_step (γ : Bool × Bool × Bool) (i : Fin 2) :
    ∃ j : Fin 2, sqMap γ (toPlane (-unitStep i)) = step 0 0 j ∨
      sqMap γ (toPlane (-unitStep i)) = -step 0 0 j := by
  rcases γ with ⟨a,b,c⟩
  fin_cases i <;> cases a <;> cases b <;> cases c <;> decide

private theorem path_zero (o : Site 0 0) : pathBonds o 0 = ∅ := by
  simp [pathBonds, coordInt]
  decide

private theorem short_path_subset (o : Site 0 0) (γ : Bool × Bool × Bool)
    (x : Lattice) (hx : x = 0 ∨ ∃ i, x = unitStep i ∨ x = -unitStep i) :
    pathBonds o (sqMap γ (toPlane x)) ⊆
      Finset.univ.biUnion (fun i => pathBonds o (step 0 0 i) ∪ pathBonds o (-step 0 0 i)) := by
  rcases hx with rfl | ⟨i, rfl | rfl⟩
  · have hz : sqMap γ (toPlane 0) = 0 := by rcases γ with ⟨a,b,c⟩; cases a <;>
      cases b <;> cases c <;> decide
    rw [hz, path_zero]
    exact Finset.empty_subset _
  · obtain ⟨j, hj | hj⟩ := sym_step γ i
    · rw [hj]
      intro f hf
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_left _ hf⟩
    · rw [hj]
      intro f hf
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hf⟩
  · obtain ⟨j, hj | hj⟩ := sym_neg_step γ i
    · rw [hj]
      intro f hf
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_left _ hf⟩
    · rw [hj]
      intro f hf
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hf⟩

theorem squareGraph_star (Y : Lattice) (e : EdgeOf Lattice) (he : e ∈ R.star Y) :
    R.squareGraph Y e e = R.star Y := by
  apply Finset.Subset.antisymm _ (star_subset_graph R Y _)
  have h : (e.1 - Y = 0 ∨ ∃ i, e.1 - Y = unitStep i ∨ e.1 - Y = -unitStep i) ∧
      (e.1 + unitStep e.2 - Y = 0 ∨
        ∃ i, e.1 + unitStep e.2 - Y = unitStep i ∨
          e.1 + unitStep e.2 - Y = -unitStep i) := by
    rcases (star_mem R Y e).mp he with hf | hf
    · have h₁ : e.1 - Y = 0 := by rw [hf, sub_self]
      have h₂ : e.1 + unitStep e.2 - Y = unitStep e.2 := by rw [hf]; abel
      exact ⟨Or.inl h₁, Or.inr ⟨e.2, Or.inl h₂⟩⟩
    · change e.1 + unitStep e.2 = Y at hf
      have h₁ : e.1 - Y = -unitStep e.2 := by rw [← hf]; abel
      have h₂ : e.1 + unitStep e.2 - Y = 0 := by rw [hf, sub_self]
      exact ⟨Or.inr ⟨e.2, Or.inr h₁⟩, Or.inl h₂⟩
  unfold Restoration.graph Restoration.star
  apply Finset.image_subset_image
  unfold polyGraphOn
  intro f hf
  rcases Finset.mem_union.mp hf with hf | hf
  · obtain ⟨γ, _, hf⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨j, _, hf⟩ := Finset.mem_biUnion.mp hf
    apply Finset.mem_union_right
    rcases Finset.mem_union.mp hf with hf | hf
    · apply short_path_subset _ γ _ h.1
      fin_cases j <;> exact hf
    · apply short_path_subset _ γ _ h.2
      fin_cases j <;> exact hf
  · exact Finset.mem_union_right _ hf

/-- Summing endpoint weights over the star counts each oriented axial bond with weight one half. -/
theorem star_weight_sum (Y : Lattice) (f : EdgeOf Lattice → ℝ) :
    (∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y * f e) =
      ∑ μ : Fin 2, (f (Y, μ) + f (Y - unitStep μ, μ)) / 2 := by
  have hn (μ : Fin 2) : unitStep μ ≠ 0 := by
    intro h
    have hh := congrFun h μ
    fin_cases μ <;> simp [unitStep] at hh
  have h₁ (μ : Fin 2) : Y + unitStep μ ≠ Y := by
    intro h
    exact hn μ (add_left_cancel (h.trans (add_zero Y).symm))
  have h₂ (μ : Fin 2) : Y - unitStep μ ≠ Y := by
    intro h
    exact hn μ (by have := congrArg (· + unitStep μ) h; simpa using this.symm)
  rw [star_eq, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro μ _
    have hd : (Y, μ) ≠ (Y - unitStep μ, μ) :=
      fun hh => h₂ μ (congrArg Prod.fst hh).symm
    rw [Finset.sum_insert (by simpa using hd), Finset.sum_singleton]
    simp [coarseEndWeight, Periods.tip, Periods.step, Periods.plane, h₁, h₂]
    ring
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro e he hf
    have hμ (i : Fin 2) (hi : e ∈ ({(Y, i), (Y - unitStep i, i)} : Finset _)) :
        e.2 = i := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> rfl
    exact hab ((hμ a he).symm.trans (hμ b hf))

end SigmaModel.RestoreExponentProof

