module

public import SigmaModel.Proofs.Obs.EdgeMap.Bounds
public import SigmaModel.Proofs.Obs.Difference.KernelDifference

/-! Inverse of the output lift, used in L978 and L6804. -/

public section

namespace SigmaModel.ObsEdgeMap

open ObsFold

/-- An absolutely bounded symmetric kernel with a right inverse also has that
inverse on its left. -/
theorem inverse_left_of_symmetric {X : Type} {K I : X → X → ℝ}
    (hK : AbsBound K) (hI : AbsBound I) (hs : ∀ x y, K x y = K y x)
    (hi : kerMul K I = kerOne) : kerMul I K = kerOne := by
  have hl : kerMul (kerT I) K = kerOne := by
    funext x y
    calc
      _ = kerMul K I y x := by
        apply tsum_congr
        intro z
        change I z x * K z y = K y z * I z x
        rw [hs z y, mul_comm]
      _ = kerOne y x := congrFun (congrFun hi y) x
      _ = _ := by
        by_cases h : x = y
        · subst y; simp [kerOne]
        · simp [kerOne, h, Ne.symm h]
  have he : kerT I = I := calc
    _ = kerMul (kerT I) kerOne := (kerMul_one_right _).symm
    _ = kerMul (kerT I) (kerMul K I) := by rw [hi]
    _ = kerMul (kerMul (kerT I) K) I := (kerMul_assoc hI.transpose hK hI).symm
    _ = I := by rw [hl, kerMul_one_left]
  rw [he] at hl
  exact hl

/-- Symmetry of the edge coefficients gives symmetry of the kernel. -/
theorem lift_symmetric {β : EdgeCoef} {κ : Lattice → ℝ} {c B : ℝ}
    (h : β.IsLift κ c B) (e f : EdgeOf Lattice) : edgeKer β e f = edgeKer β f e := by
  simp only [edgeKer]
  rw [show e.1 - f.1 = -(f.1 - e.1) by abel, h.symm]

end SigmaModel.ObsEdgeMap
