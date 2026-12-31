import SpecialUnitary
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
Path connectedness in the actual topology of the matrix gauge group.
We use Mathlib's path to the exponential of a self-adjoint element.
For finite spectra the argument is continuous on the spectrum even
at a negative eigenvalue. A diagonal retraction fixes the determinant.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.SU

open Matrix

section Exponential

open scoped Matrix.Norms.L2Operator
local instance (n : ℕ) : CStarAlgebra (Mat n) where

private theorem unitary_path {n : ℕ} (u : unitary (Mat n)) : Joined 1 u := by
  let x := Unitary.argSelfAdjoint u
  suffices he : selfAdjoint.expUnitary x = u by
    exact he ▸ selfAdjoint.joined_one_expUnitary x
  have ha : ContinuousOn (fun z : ℂ => (z.arg:ℂ)) (spectrum ℂ (u.val)) :=
    (Matrix.finite_spectrum u.val).continuousOn _
  apply Subtype.ext
  change (selfAdjoint.expUnitary (Unitary.argSelfAdjoint u)).val = u.val
  rw [selfAdjoint.expUnitary_coe,Unitary.argSelfAdjoint_coe,
      ← CFC.exp_eq_normedSpace_exp (𝕜:=ℂ), ← cfc_comp_smul .., ← cfc_comp' _ _ _ (hf:=ha)]
  refine (cfc_congr ?_).trans (cfc_id' ℂ u.val)
  intro z hz
  have hm := spectrum.norm_eq_one_of_unitary u.2 hz
  have he := Complex.norm_mul_exp_arg_mul_I z
  rw [hm,Complex.ofReal_one,one_mul,mul_comm,Complex.exp_eq_exp_ℂ] at he
  exact he

end Exponential

variable {n : ℕ}

private def corr (u : unitary (Mat n)) : Idx n → ℂ :=
  fun i => if i=0 then star u.val.det else 1

private theorem cancel (u : unitary (Mat n)) : star u.val.det * u.val.det = 1 := by
  rw [← det_conjTranspose, ← det_mul, ← star_eq_conjTranspose,u.property.1,det_one]

private theorem unimodular (u : unitary (Mat n)) :
    diagonal (corr u) * u.val ∈ unitaryGroup (Idx n) ℂ := by
  rw [mem_unitaryGroup_iff,star_mul,mul_assoc,← mul_assoc u.val,u.property.2,one_mul,
      star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  change corr u i * star (corr u i) = 1
  by_cases h : i=0 <;> simp [corr,h]
  exact cancel u

private def retract (u : unitary (Mat n)) : (group n).El :=
  ⟨⟨diagonal (corr u) * u.val,unimodular u⟩,by
    change (diagonal (corr u) * u.val).det = 1
    rw [det_mul,det_diagonal]
    simp [corr]
    exact cancel u⟩

private lemma continuous_retract (n : ℕ) :
    Continuous (retract (n:=n)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  change Continuous (fun u : unitary (Mat n) => diagonal (corr u) * u.val)
  apply Continuous.mul _ continuous_subtype_val
  apply continuous_matrix
  intro i j
  simp only [diagonal_apply,corr]
  split_ifs <;> fun_prop

private lemma fixes (u : (group n).El) :
    retract (n:=n) u.val = u := by
  apply (group n).mat_injective
  let v : Mat n := (group n).mat u
  change diagonal (corr (n:=n) u.val) * v = v
  have e : ((group n).mat u).det = 1 := u.property
  have h : corr (n:=n) u.val = fun _ => 1 := by
    change (fun i : Idx n => if i=0 then star ((group n).mat u).det else 1) = _
    simp [e]
  rw [h,diagonal_one,one_mul]

theorem connected (n : ℕ) : PathConnectedSpace (group n).El := by
  have join (u : (group n).El) : Joined 1 u := by
    have path := (unitary_path (n:=n) u.val).somePath.map (continuous_retract n)
    have h : Joined (retract (n:=n) (1 : (group n).El).val) (retract (n:=n) u.val) := ⟨path⟩
    rwa [fixes,fixes] at h
  exact ⟨⟨1⟩,fun x y => (join x).symm.trans (join y)⟩

#print axioms connected

end YM.HS.SU
