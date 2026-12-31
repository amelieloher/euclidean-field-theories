module

public import SigmaModel.Defs.Mob.Residual
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Model.Literal.SquareGeometry

/-! # Embedded square coordinates for the gradient and Gram in L5364–L5372. -/

public section

open scoped InnerProductSpace

namespace SigmaModel.MobResidualProof

open FormCalc CostTuples

noncomputable section

variable {R n L : ℕ} [NeZero L]

theorem cell_site {s : ℕ} (a : Site R R) (hs : s ≤ R) (x : MobOffset s) :
    (squareEquiv a hs x : Site R R) = mobSite a x := rfl

/-- Reindex the ambient spin array from an embedded cell to its lifted offsets. -/
def cellRead {s : ℕ} (a : Site R R) (hs : s ≤ R) :
    (square a s → Amb n) →L[ℝ] (MobOffset s → Amb n) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (squareEquiv a hs x)

theorem boxDirection_eq (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (j : ℕ)
    (a : Site R R) (hs : L ^ j ≤ R) :
    mobBoxDirection (n := n) ρ c B j a =
      mobDirection (L := L) ρ c B j ∘ cellRead a hs := by
  funext u
  unfold mobBoxDirection
  congr 1
  funext x
  have hm : mobSite a x ∈ square a (L ^ j) := cell_site a hs x ▸ (squareEquiv a hs x).property
  rw [dite_eq_left hm]
  rfl

theorem cellRead_ambient {s : ℕ} (a : Site R R) (hs : s ≤ R)
    (η : Config (Site R R) n) (q : Config (square a s) n) :
    cellRead a hs (ambient q) = ambient (mobCellSpins a (glue (square a s) q η)) := by
  funext x
  have h := (squareEquiv a hs x).property
  change (q (squareEquiv a hs x) : Amb n) = (glue (square a s) q η (mobSite a x) : Amb n)
  rw [← cell_site a hs x, glue_of_mem q η h]

theorem cellRead_frame {s : ℕ} (a : Site R R) (hs : s ≤ R)
    (η : Config (Site R R) n) (q : Config (square a s) n)
    (x : MobOffset s) (i : Fin n) :
    cellRead a hs (frame q (squareEquiv a hs x, i)) =
      frame (mobCellSpins a (glue (square a s) q η)) (x, i) := by
  classical
  funext z
  simp only [cellRead, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    frame, ambFrame, ambient]
  have hr := congrFun (cellRead_ambient a hs η q) x
  change (q (squareEquiv a hs x) : Amb n) =
    (mobCellSpins a (glue (square a s) q η) x : Amb n) at hr
  rw [hr]
  by_cases h : z = x
  · subst z
    simp
  · have h' : squareEquiv a hs z ≠ squareEquiv a hs x :=
      fun hh => h ((squareEquiv a hs).injective hh)
    unfold Pi.single Function.update
    split_ifs <;> simp_all

/-- A direction read from the cell is equivariant if its lifted-offset map is. -/
theorem boxDirection_equivariant (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (j : ℕ)
    (a : Site R R) (hs : L ^ j ≤ R)
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (MobOffset (L ^ j)) n),
      mobDirection (L := L) ρ c B j (ambient (rotConfig g q)) =
        g (mobDirection (L := L) ρ c B j (ambient q))) :
    ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (square a (L ^ j)) n),
      mobBoxDirection ρ c B j a (ambient (rotConfig g q)) =
        g (mobBoxDirection ρ c B j a (ambient q)) := by
  intro g q
  rw [boxDirection_eq ρ c B j a hs]
  exact he g (fun x => q (squareEquiv a hs x))

/-- The right neighbour's direction is unchanged by replacement of the interior. -/
theorem rightDir_glue [NeZero R] {s : ℕ} (a : Site R R) (hs : 2 * s ≤ R)
    (η : Config (Site R R) n) (q : Config (square a s) n) :
    mobRightDir a s (glue (square a s) q η) = mobRightDir a s η := by
  have hd := (SquareGeometry.proof R s a (by omega)).2 hs
  have he : (∑ x ∈ square (a + ((s : ZMod R), 0)) s,
      (glue (square a s) q η x : Amb n)) =
      ∑ x ∈ square (a + ((s : ZMod R), 0)) s, (η x : Amb n) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [glue_of_notMem q η (fun h => Finset.disjoint_left.mp hd h hx)]
  unfold mobRightDir meanDir
  rw [he]

end

end SigmaModel.MobResidualProof
