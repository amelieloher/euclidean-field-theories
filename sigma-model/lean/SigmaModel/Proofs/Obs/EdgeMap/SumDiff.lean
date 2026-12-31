module

public import SigmaModel.Proofs.Obs.EdgeMap.Differences

/-! Fine differences of absolutely convergent path sums in L975–L980. -/

public section

namespace SigmaModel.ObsEdgeMap

/-- A finite difference commutes with sums when each sampled section is summable. -/
theorem latticeDiff_tsum_real {I : Type} (ds : List (Fin 2)) (f : Lattice → I → ℝ)
    (hf : ∀ x, Summable (f x)) (x : Lattice) :
    latticeDiff ds (fun z => ∑' i, f z i) x =
      ∑' i, latticeDiff ds (fun z => f z i) x := by
  induction ds generalizing f with
  | nil => rfl
  | cons μ ds ih =>
    simp only [latticeDiff]
    have he : (fun z => (∑' i, f (z+unitStep μ) i)-(∑' i, f z i)) =
        fun z => ∑' i, (f (z+unitStep μ) i-f z i) := by
      funext z; exact ((hf (z+unitStep μ)).tsum_sub (hf z)).symm
    rw [he]
    exact ih _ (fun z => (hf (z+unitStep μ)).sub (hf z))

/-- Differences commute with multiplication by a constant. -/
theorem latticeDiff_mul_const (ds : List (Fin 2)) (f : Lattice → ℝ) (k : ℝ)
    (x : Lattice) : latticeDiff ds (fun z => f z*k) x = latticeDiff ds f x*k := by
  induction ds generalizing f with
  | nil => rfl
  | cons i ds ih =>
    simp only [latticeDiff, ← sub_mul]
    exact ih _

end SigmaModel.ObsEdgeMap
