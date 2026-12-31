module

public import SigmaModel.Proofs.Obs.EdgeMap.Correction
public import SigmaModel.Proofs.Obs.EdgeMap.SumDiff
public import SigmaModel.Proofs.Obs.EdgeMap.ProductDiff

/-! The fine curl takes one fine difference of the coarse path kernel, L978–L982. -/

public section

namespace SigmaModel.ObsEdgeMap

/-- The curl components are signed, shifted forward differences. -/
theorem curlAdj_as_diff {I : Type} (J : Lattice → I → ℝ)
    (x : Lattice) (i : Fin 2) (y : I) :
    curlAdj J (x,i) y =
      latticeDiff [1-i] (fun z => J z y) (x-unitStep (1-i))*turnSign i := by
  by_cases h : i = 0
  · subst i
    simp only [curlAdj, ite_true, latticeDiff, sub_zero, sub_add_cancel, turnSign, mul_one]
  · have h' : i = 1 := by omega
    subst i
    simp only [curlAdj, Fin.zero_ne_one.symm, ite_false, latticeDiff, sub_self,
      sub_add_cancel, turnSign]
    ring

/-- Iterated differences of the curl are one higher derivative, with a unit translation. -/
theorem curlAdj_diff_abs {I : Type} (J : Lattice → I → ℝ) (ds : List (Fin 2))
    (x : Lattice) (i : Fin 2) (y : I) :
    |latticeDiff ds (fun z => curlAdj J (z,i) y) x| =
      |latticeDiff ((1-i)::ds) (fun z => J z y) (x-unitStep (1-i))| := by
  simp_rw [curlAdj_as_diff, latticeDiff_mul_const, abs_mul]
  have hs : |turnSign i| = 1 := by fin_cases i <;> norm_num [turnSign]
  rw [hs, mul_one]
  have he : (fun z => latticeDiff [1-i] (fun t => J t y) (z-unitStep (1-i))) =
      fun z => latticeDiff [1-i] (fun t => J t y) (-unitStep (1-i)+z) := by
    funext z
    congr 1
    abel
  rw [he]
  have h := PredictionArray.latticeDiff_translate ds
    (latticeDiff [1-i] (fun t => J t y)) x (-unitStep (1-i))
  rw [h, show -unitStep (1-i)+x = x-unitStep (1-i) by abel]
  rfl

end SigmaModel.ObsEdgeMap
