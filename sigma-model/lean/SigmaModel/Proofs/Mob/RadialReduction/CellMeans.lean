module

public import SigmaModel.Proofs.Spin.Means.Geometry

/-! L5192 and L5237. Arithmetic of nested lifted averages.
The finite-offset identities follow this repository's Mob/Radial/Cells.lean. -/

public section

namespace SigmaModel.MobRadialReduction

noncomputable section

/-- A full lifted cell mean is the uniform average over its literal offsets. -/
theorem cellMean_offsets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (o : Lattice) (f : Lattice → E) :
    spinCellMean d o none f =
      ((d : ℝ) ^ 2)⁻¹ • ∑ u : Fin 2 → Fin d,
        f (fun a => (d : ℤ) * o a + u a) := by
  classical
  unfold spinCellMean
  dsimp only
  rw [SpinMeanProof.descendants_card]
  simp only [Option.isNone_none, ↓reduceIte, Nat.cast_pow]
  congr 1
  unfold spinDescendants
  rw [Finset.sum_image]
  · rfl
  · intro x hx y hy hxy
    funext a
    apply Fin.ext
    have h := congrFun hxy a
    change (d : ℤ) * o a + (x a).val = (d : ℤ) * o a + (y a).val at h
    omega

/-- Arithmetic means compose over nested lifted squares. -/
theorem cellMean_nested {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d e : ℕ) (o : Lattice) (f : Lattice → E) :
    spinCellMean e o none (fun y => spinCellMean d y none f) =
      spinCellMean (d * e) o none f := by
  rw [cellMean_offsets, cellMean_offsets]
  simp_rw [cellMean_offsets d]
  rw [← Finset.smul_sum, smul_smul, ← Finset.sum_product']
  have hscalar : ((e : ℝ)^2)⁻¹ * ((d : ℝ)^2)⁻¹ = (((d * e : ℕ) : ℝ)^2)⁻¹ := by
    rw [Nat.cast_mul, mul_pow, mul_inv, mul_comm]
  rw [hscalar]
  congr 1
  let h : Fin e × Fin d ≃ Fin (d * e) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm e d))
  let E₀ : ((Fin 2 → Fin e) × (Fin 2 → Fin d)) ≃ (Fin 2 → Fin (d * e)) :=
    { toFun := fun u a => h (u.1 a, u.2 a)
      invFun := fun u => (fun a => (h.symm (u a)).1, fun a => (h.symm (u a)).2)
      left_inv := by intro u; simp
      right_inv := by intro u; funext a; simp }
  refine Fintype.sum_equiv E₀ _ _ fun u => ?_
  congr 1
  funext a
  simp [E₀, h, finProdFinEquiv, Nat.cast_add, Nat.cast_mul]
  ring

@[simp] theorem cellMean_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : Lattice) (f : Lattice → E) : spinCellMean 1 o none f = f o := by
  rw [cellMean_offsets]
  simp

end

end SigmaModel.MobRadialReduction
