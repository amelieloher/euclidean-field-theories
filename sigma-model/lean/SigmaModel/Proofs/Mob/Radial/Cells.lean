module

public import SigmaModel.Proofs.Spin.Means.Geometry
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Nested lifted cell means
The grouping by ancestors in L5178, L5253 and L5261 takes the mean over
successive rectangular cells on the lifted ordinary grid.
-/

public section

namespace SigmaModel.MobRadialBounds

open scoped BigOperators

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

/-- Translate the corner of a lifted cell without altering its offset count. -/
theorem cellMean_translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (o z : Lattice) (f : Lattice → E) :
    spinCellMean d (o + z) none f =
      spinCellMean d o none (fun x => f (x + (d : ℤ) • z)) := by
  rw [cellMean_offsets, cellMean_offsets]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  funext a
  simp [Pi.add_apply, mul_add]
  ring

@[simp] theorem cellMean_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : Lattice) (f : Lattice → E) : spinCellMean 1 o none f = f o := by
  rw [cellMean_offsets]
  simp

private def cellPoint {d : ℕ} (Y : Lattice) (u : Fin 2 → Fin d) : Lattice :=
  fun v => (d : ℤ)*Y v + u v

/-- At an admitted depth the lifted descendants have distinct projected labels.
Adapted from the counting argument in Spin/Means/Geometry.lean in this repository. -/
theorem proj_inj_descendants {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {X : TorusChain} {j : ℕ} (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) j)
    {k m : ℕ} (hm : k + m ≤ j) (Y : Lattice) (line : Option (Fin 2 × Fin (L ^ m))) :
    Set.InjOn (X.per k).proj (spinDescendants (L ^ m) Y line) := by
  intro x hx z hz he
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
  have hker : (X.per k).proj (cellPoint Y u - cellPoint Y v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact he
  obtain ⟨w, _, hw⟩ := (LiftBandFine.coarse_pow φ L X hX k m hm _).mp hker
  apply congrArg (cellPoint Y)
  funext a
  apply Fin.ext
  have ha := congrFun hw a
  simp only [Pi.sub_apply, DriftSchur.ordinaryMat_apply, cellPoint] at ha
  have hd : (0 : ℤ) < (L ^ m : ℕ) := by exact_mod_cast pow_pos hL m
  have hu : (0 : ℤ) ≤ (u a : ℕ) := by positivity
  have hv : (0 : ℤ) ≤ (v a : ℕ) := by positivity
  have hu' : ((u a : ℕ) : ℤ) < (L ^ m : ℕ) := by exact_mod_cast (u a).isLt
  have hv' : ((v a : ℕ) : ℤ) < (L ^ m : ℕ) := by exact_mod_cast (v a).isLt
  have he' : ((u a : ℕ) : ℤ) = (v a : ℕ) + (L ^ m : ℕ) * w a := by linarith
  have hdiv := congrArg (fun t : ℤ => t / (L ^ m : ℕ)) he'
  rw [Int.add_mul_ediv_left _ _ hd.ne',
    Int.ediv_eq_zero_of_lt_abs hu (by rwa [abs_of_pos hd]),
    Int.ediv_eq_zero_of_lt_abs hv (by rwa [abs_of_pos hd]), zero_add] at hdiv
  have hw0 : w a = 0 := hdiv.symm
  rw [hw0, mul_zero, add_zero] at he'
  exact_mod_cast he'

end SigmaModel.MobRadialBounds
