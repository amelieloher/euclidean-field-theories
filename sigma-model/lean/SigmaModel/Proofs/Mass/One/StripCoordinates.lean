module

public import SigmaModel.Proofs.Mass.One.RowMarginal

/-! # Strip coordinates, L6225–L6232
A reflected pair of adjacent strips is a reindexing of one consecutive strip. -/

public section

open MeasureTheory

namespace SigmaModel.MassOneRows

open ExcessHilbertSchmidt

noncomputable section

variable {X : Type*} {a : ℕ}

/-- Product of the bonds internal to a consecutive strip. -/
@[expose] def internal (k : X × X → ℝ) (q : Fin (a + 1) → X) : ℝ :=
  ∏ i : Fin a, k (q i.castSucc, q i.succ)

/-- The reflected strip followed by the original strip. -/
def joinStrips (z y : Fin (a + 1) → X) : Fin ((a + 1) + (a + 1)) → X :=
  Fin.append (z ∘ Fin.rev) y

private theorem join_left (z y : Fin (a + 1) → X) (i : Fin (a + 1)) :
    joinStrips z y (i.castAdd (a + 1)) = z i.rev := by
  simp [joinStrips, Fin.append_left]

private theorem join_right (z y : Fin (a + 1) → X) (i : Fin (a + 1)) :
    joinStrips z y (Fin.natAdd (a + 1) i) = y i := by
  exact Fin.append_right _ _ i

theorem join_read_reflected (z y : Fin (a + 1) → X) (i : Fin (a + 1)) :
    joinStrips z y (i.rev.castAdd (a + 1)) = z i := by
  rw [join_left, Fin.rev_rev]

theorem join_read_forward (z y : Fin (a + 1) → X) (i : Fin (a + 1)) :
    joinStrips z y (Fin.natAdd (a + 1) i) = y i := join_right z y i

theorem join_first (z y : Fin (a + 1) → X) : joinStrips z y 0 = z (Fin.last a) := by
  rw [show (0 : Fin ((a + 1) + (a + 1))) = (0 : Fin (a + 1)).castAdd (a + 1)
    from rfl, join_left, Fin.rev_zero]

theorem join_last (z y : Fin (a + 1) → X) :
    joinStrips z y (Fin.last ((a + 1) + a)) = y (Fin.last a) := by
  rw [show Fin.last ((a + 1) + a) = Fin.natAdd (a + 1) (Fin.last a) from rfl, join_right]

private theorem join_internal_left {k : X × X → ℝ} (hk : ∀ x y, k (x, y) = k (y, x))
    (z y : Fin (a + 1) → X) :
    (∏ i : Fin a, k (joinStrips z y ((i.castSucc.castAdd a).castSucc),
      joinStrips z y ((i.castSucc.castAdd a).succ))) = internal k z := by
  have he (i : Fin a) : (i.castSucc.castAdd a).castSucc = i.castSucc.castAdd (a + 1) := by
    apply Fin.ext
    rfl
  have he' (i : Fin a) : (i.castSucc.castAdd a).succ = i.succ.castAdd (a + 1) := by
    apply Fin.ext
    rfl
  simp only [he, he', join_left]
  unfold internal
  rw [← Equiv.prod_comp Fin.revPerm (fun i : Fin a => k (z i.castSucc, z i.succ))]
  apply Finset.prod_congr rfl
  intro i _
  rw [hk]
  congr 3 <;> apply Fin.ext <;> simp [Fin.rev, Fin.revPerm]
  omega

theorem join_closedPath {k c : X × X → ℝ} (hk : ∀ x y, k (x, y) = k (y, x))
    (z y : Fin (a + 1) → X) :
    closedPath (a := (a + 1) + a) k c (joinStrips z y) =
      internal k z * internal k y * k (z 0, y 0) * c (y (Fin.last a), z (Fin.last a)) := by
  rw [closedPath, join_first, join_last, Fin.prod_univ_add, Fin.prod_univ_castSucc,
    join_internal_left hk]
  have hbridge₁ : ((Fin.last a).castAdd a).castSucc =
      (Fin.last a).castAdd (a + 1) := by apply Fin.ext; rfl
  have hbridge₂ : ((Fin.last a).castAdd a).succ = Fin.natAdd (a + 1) (0 : Fin (a + 1)) := by
    apply Fin.ext
    rfl
  rw [hbridge₁, hbridge₂, join_left, join_right, Fin.rev_last]
  have hr (i : Fin a) : (Fin.natAdd (a + 1) i).castSucc =
      Fin.natAdd (a + 1) i.castSucc := by apply Fin.ext; rfl
  have hr' (i : Fin a) : (Fin.natAdd (a + 1) i).succ = Fin.natAdd (a + 1) i.succ := by
    apply Fin.ext
    rfl
  simp only [hr, hr', join_right, internal]
  ring

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Joining two strips, one reversed, preserves their product law. -/
theorem measurePreserving_join :
    MeasurePreserving (fun p : (Fin (a + 1) → X) × (Fin (a + 1) → X) =>
      joinStrips p.1 p.2)
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
      (Measure.pi fun _ => μ) := by
  let e : Fin (a + 1) ⊕ Fin (a + 1) ≃ Fin ((a + 1) + (a + 1)) :=
    (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv
  let E := MeasurableEquiv.piCongrLeft (fun _ => X) e
  let S := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (a + 1) ⊕ Fin (a + 1) => X)).symm
  have hE := measurePreserving_piCongrLeft (fun _ => μ) e
  have hS := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin (a + 1) ⊕ Fin (a + 1) => μ)
  have heq : (fun p : (Fin (a + 1) → X) × (Fin (a + 1) → X) => joinStrips p.1 p.2) =
      E ∘ S := by
    funext p i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j with
    | inl j =>
      change joinStrips p.1 p.2 (e (Sum.inl j)) = E (S p) (e (Sum.inl j))
      have h := Equiv.piCongrLeft_apply_apply (fun _ => X) e (S p) (Sum.inl j)
      change _ = Equiv.piCongrLeft (fun _ => X) e (S p) (e (Sum.inl j))
      rw [h]
      change joinStrips p.1 p.2 (j.rev.castAdd (a + 1)) = p.1 j
      exact join_read_reflected p.1 p.2 j
    | inr j =>
      change joinStrips p.1 p.2 (e (Sum.inr j)) = E (S p) (e (Sum.inr j))
      have h := Equiv.piCongrLeft_apply_apply (fun _ => X) e (S p) (Sum.inr j)
      change _ = Equiv.piCongrLeft (fun _ => X) e (S p) (e (Sum.inr j))
      rw [h]
      exact join_read_forward p.1 p.2 j
  rw [heq]
  exact hE.comp hS

end

end SigmaModel.MassOneRows

