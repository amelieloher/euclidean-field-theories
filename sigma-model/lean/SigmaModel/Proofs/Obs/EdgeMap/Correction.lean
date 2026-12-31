module

public import SigmaModel.Proofs.Obs.EdgeMap.Gradient
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-! The curl correction in the second term of T, L975–L980 and L6733–L6736. -/

public section

namespace SigmaModel.ObsEdgeMap

/-- The adjoint lattice curl applied to each column of a scalar kernel. -/
@[expose] def curlAdj {I : Type} (J : Lattice → I → ℝ) (e : EdgeOf Lattice) (y : I) : ℝ :=
  if e.2 = 0 then J e.1 y - J (e.1 - unitStep 1) y
  else J (e.1 - unitStep 0) y - J e.1 y

/-- A curl is divergence free. -/
theorem curlAdj_div_zero {I : Type} (J : Lattice → I → ℝ) :
    kerMul (kerT (gradKer unitStep)) (curlAdj J) = 0 := by
  funext x y
  rw [kerMul_gradT_left, Fin.sum_univ_two]
  simp only [curlAdj, Fin.zero_ne_one.symm, ite_true, ite_false, Pi.zero_apply]
  rw [show x - unitStep 0 - unitStep 1 = x - unitStep 1 - unitStep 0 by abel]
  ring

/-- Fine curl and coarse gradient commute since they differentiate separate indices. -/
theorem curlAdj_mul_grad (J : Lattice → EdgeOf Lattice → ℝ) :
    kerMul (curlAdj J) (gradKer unitStep) =
      curlAdj (kerMul J (gradKer unitStep)) := by
  funext e y
  rw [kerMul_grad_right]
  simp only [curlAdj, kerMul_grad_right, Fin.sum_univ_two]
  split_ifs <;> ring

open ObsFold in
/-- Adding the curl correction preserves the first identity and inserts precisely the
missing lifted gradient in the second identity. -/
theorem correction_identities
    (T₀ B I : EdgeOf Lattice → EdgeOf Lattice → ℝ)
    (J : Lattice → EdgeOf Lattice → ℝ) (Q : Lattice → Lattice → ℝ)
    (W : EdgeOf Lattice → Lattice → ℝ)
    (hT : AbsBound T₀) (hB : AbsBound B) (hI : AbsBound I)
    (hJ : AbsBound (curlAdj J)) (hInv : kerMul I B = kerOne)
    (hfirst : kerMul (kerT T₀) (gradKer unitStep) = kerMul (gradKer unitStep) Q)
    (hres : curlAdj (kerMul J (gradKer unitStep)) =
      fun e y => W e y - kerMul T₀ (kerMul B (gradKer unitStep)) e y) :
    let T := fun e f => T₀ e f + kerMul (curlAdj J) I e f
    kerMul (kerT T) (gradKer unitStep) = kerMul (gradKer unitStep) Q ∧
      kerMul (kerMul T B) (gradKer unitStep) = W := by
  let D := gradKer unitStep
  let L := kerMul (curlAdj J) I
  have hD : AbsBound D := ObsTorus.grad_abs
  have hL : AbsBound L := (hJ.mul hI).2
  have hzero : kerMul (kerT D) L = 0 := by
    change kerMul (kerT D) (kerMul (curlAdj J) I) = _
    rw [← kerMul_assoc hD.transpose hJ hI]
    have he : kerMul (kerT D) (curlAdj J) = 0 := curlAdj_div_zero J
    rw [he]
    funext x y
    simp [kerMul]
  have hzero' : kerMul (kerT L) D = 0 := by
    funext e x
    have hh := congrFun (congrFun hzero x) e
    have he : kerMul (kerT L) D e x = kerMul (kerT D) L x e :=
      tsum_congr fun _ => mul_comm _ _
    exact he.trans hh
  have hLB : kerMul L B = curlAdj J := by
    change kerMul (kerMul (curlAdj J) I) B = _
    rw [kerMul_assoc hJ hI hB, hInv, kerMul_one_right]
  dsimp only
  constructor
  · change kerMul (fun f e => kerT T₀ f e + kerT L f e) D = _
    rw [kerMul_add_left hT.transpose hL.transpose hD, hzero', hfirst]
    funext x y
    simp
  · change kerMul (kerMul (fun e f => T₀ e f + L e f) B) D = W
    rw [kerMul_add_left hT hL hB,
      kerMul_add_left (hT.mul hB).2 (hL.mul hB).2 hD,
      kerMul_assoc hT hB hD, hLB, curlAdj_mul_grad, hres]
    funext e y
    ring

end SigmaModel.ObsEdgeMap
