module

public import SigmaModel.Defs.Drift.Tensors
import SigmaModel.Proofs.Drift.FiniteJoint.Chart
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Scalar Hessian moments from ray tests, L2304–L2308

Express the row sum and the affine displacement-square test of a local
vertex in terms of its quadratic diagonal.
-/

public section

namespace SigmaModel.DriftMapMatching

noncomputable section

/-- The second derivative along a straight line at the common chart origin. -/
@[expose] def rayTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (u : E) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ => f (t • u)) 0

theorem rayTwo_diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (u : E) :
    rayTwo f u = iteratedFDeriv ℝ 2 f 0 ![u,u] := by
  have h := (DriftFiniteJoint.ray_derivative hf u).symm
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h
  have he : (![u,u] : Fin 2 → E) = fun _ => u := by
    funext i
    fin_cases i <;> rfl
  simpa [rayTwo, he] using h.symm

theorem hessian_polarize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (u v : E) :
    2 * iteratedFDeriv ℝ 2 f 0 ![u,v] =
      rayTwo f (u+v) - rayTwo f u - rayTwo f v := by
  let A := iteratedFDeriv ℝ 2 f 0
  have hSym : A ![v,u] = A ![u,v] := by
    exact (hf.isSymmSndFDerivAt (by simp)).iteratedFDeriv_cons
  have hadd₁ (x y z : E) : A ![x+y,z] = A ![x,z] + A ![y,z] := by
    have h := A.toMultilinearMap.cons_add (fun _ : Fin 1 => z) x y
    have he (a : E) : (Fin.cons a (fun _ : Fin 1 => z)) = ![a,z] := by
      funext i
      fin_cases i <;> rfl
    simpa only [he, ContinuousMultilinearMap.coe_coe] using h
  have hadd₂ (x y z : E) : A ![z,x+y] = A ![z,x] + A ![z,y] := by
    have h := A.toMultilinearMap.snoc_add (fun _ : Fin 1 => z) x y
    have he (a : E) : (Fin.snoc (fun _ : Fin 1 => z) a) = ![z,a] := by
      funext i
      fin_cases i <;> rfl
    simpa only [he, ContinuousMultilinearMap.coe_coe] using h
  simp only [rayTwo_diagonal hf]
  change 2 * A ![u,v] = A ![u+v,u+v] - A ![u,u] - A ![v,v]
  rw [hadd₁, hadd₂, hadd₂, hSym]
  ring

variable {J : Type} [Fintype J] [DecidableEq J]

private theorem scalar_field_sum {d : ℕ} (v : Amb d) (b : J → ℝ) :
    (∑ j : J, b j • (Pi.single j v : J → Amb d)) = fun j => b j • v := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply, smul_ite]

theorem hessian_slot_pair {d : ℕ} (f : (J → Amb d) → ℝ) (v : Amb d) (b c : J → ℝ) :
    (∑ U : Fin 2 → J, b (U 0) * c (U 1) * driftDerivative f U (fun _ => v)) =
      iteratedFDeriv ℝ 2 f 0 ![(fun j => b j • v),(fun j => c j • v)] := by
  classical
  let A := iteratedFDeriv ℝ 2 f 0
  let a (i : Fin 2) := ![b,c] i
  have he : (![fun j => b j • v, fun j => c j • v] : Fin 2 → J → Amb d) =
      fun i => ∑ j : J, a i j • (Pi.single j v : J → Amb d) := by
    funext i
    fin_cases i
    · exact (scalar_field_sum v b).symm
    · exact (scalar_field_sum v c).symm
  change _ = A _
  rw [he, A.map_sum]
  apply Finset.sum_congr rfl
  intro U _
  rw [A.map_smul_univ]
  simp only [Fin.prod_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rfl

/-- If the quadratic diagonal is invariant under common translations of
all chart directions, the Hessian vanishes with one constant argument. -/
theorem hessian_slot_constant {d : ℕ} (f : (J → Amb d) → ℝ)
    (hf : ContDiffAt ℝ 2 f 0) (v : Amb d)
    (hconst : ∀ (u : J → Amb d), rayTwo f (u + fun _ => v) = rayTwo f u)
    (b : J → ℝ) :
    (∑ U : Fin 2 → J, b (U 0) * driftDerivative f U (fun _ => v)) = 0 := by
  have h := hessian_slot_pair f v b (fun _ => 1)
  simp only [mul_one, one_smul] at h
  rw [h]
  have hp := hessian_polarize hf (fun j => b j • v) (fun _ => v)
  rw [hconst] at hp
  have hzero : rayTwo f (fun _ => v) = 0 := by
    have h' := hconst 0
    rw [zero_add] at h'
    rw [h', rayTwo]
    norm_num [iteratedDeriv_const]
  linarith

theorem hessian_slot_row_sum {d : ℕ} (f : (J → Amb d) → ℝ)
    (hf : ContDiffAt ℝ 2 f 0) (v : Amb d)
    (hconst : ∀ (u : J → Amb d), rayTwo f (u + fun _ => v) = rayTwo f u) :
    (∑ U : Fin 2 → J, driftDerivative f U (fun _ => v)) = 0 := by
  simpa only [one_mul] using hessian_slot_constant f hf v hconst (fun _ => 1)

theorem hessian_slot_affine {d : ℕ} (f : (J → Amb d) → ℝ)
    (hf : ContDiffAt ℝ 2 f 0) (v : Amb d)
    (hconst : ∀ (u : J → Amb d), rayTwo f (u + fun _ => v) = rayTwo f u)
    (b : J → ℝ) :
    -(∑ U : Fin 2 → J, (b (U 1)-b (U 0))^2 * driftDerivative f U (fun _ => v))/2 =
      rayTwo f (fun j => b j • v) := by
  let D (U : Fin 2 → J) := driftDerivative f U (fun _ => v)
  have h₀ := hessian_slot_constant f hf v hconst (fun j => b j ^ 2)
  have h₁ : (∑ U : Fin 2 → J, b (U 1)^2 * D U) = 0 := by
    have he := hessian_slot_pair f v (fun _ => 1) (fun j => b j ^ 2)
    simp only [one_mul, one_smul] at he
    change ∑ U, b (U 1)^2 * D U = _ at he
    rw [he, (hf.isSymmSndFDerivAt (by simp)).iteratedFDeriv_cons]
    have he' := hessian_slot_pair f v (fun j => b j^2) (fun _ => 1)
    simp only [mul_one, one_smul] at he'
    rw [← he']
    exact h₀
  have h₂ := hessian_slot_pair f v b b
  rw [← rayTwo_diagonal hf] at h₂
  have hsum : (∑ U, (b (U 1)-b (U 0))^2 * D U) =
      (∑ U, b (U 1)^2 * D U) + (∑ U, b (U 0)^2 * D U) -
        2 * ∑ U, b (U 0)*b (U 1)*D U := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun U _ => by ring
  change -(∑ U, (b (U 1)-b (U 0))^2 * D U)/2 = _
  rw [hsum, h₁, show (∑ U, b (U 0)^2 * D U) = 0 from h₀, h₂]
  ring

end
end SigmaModel.DriftMapMatching

