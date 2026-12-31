module

public import YMFlow.M1.Proofs.Data.Slice
public import YMFlow.M1.Statements.OneStep
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Torus.Torus06

/-!
# Statement 6.4(e): coordinate derivatives

`slice_sub` of `Data/Slice.lean` with `τ = id`, `X = {e_1, …, e_j}`; the unit vectors of `ℝ^j` have
norm one.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Data

open YMFlow

theorem partE {N : ℕ} (hE : Facts.Calc.ExpBoundsStmt N) (hS : Facts.SU.Stmt N) : Data.PartE N := by
  obtain ⟨Cm, hCm1, hCm⟩ := Lib.OneStep.exists_Cm hE 6
  refine ⟨∑ j ∈ Finset.Icc (1 : ℕ) 6, (j.factorial : ℝ) * (Cm * j) ^ j, ?_⟩
  intro R _ _ j hj1 hj6 G es Xs hG hXs lam hlam0 hlam1 A
  have hf : ContDiffAt ℝ j (chart G (Finset.univ.image es) (expField (lam • A))) 0 :=
    hG (expField (lam • A))
  obtain ⟨h1, h2⟩ := slice_sub hS hCm1 hCm G (Finset.univ.image es) hj1 hj6 hlam0 hlam1 A es
    (fun i => Finset.mem_image_of_mem es (Finset.mem_univ i)) Xs zero_le_one hXs hf
  refine ⟨h1, ?_⟩
  have h3 : |dirDeriv (fun A' : Field R (Lie N) => G (expField (lam • A'))) A es Xs| ≤
      ‖iteratedFDeriv ℝ j (Lib.Misc.sliceFn G id lam A es Xs) 0‖ := Lib.Torus.abs_units_le _
  refine h3.trans (h2.trans ?_)
  have hM : 0 ≤ ∑ i ∈ Finset.Icc 1 j, ‖derivX G (Finset.univ.image es) (expField (lam • A)) i‖ :=
    Finset.sum_nonneg fun _ _ => ContinuousMultilinearMap.opNorm_nonneg _
  have hC : (j.factorial : ℝ) * (Cm * j) ^ j ≤ ∑ j ∈ Finset.Icc (1 : ℕ) 6, (j.factorial : ℝ) * (Cm * j) ^ j :=
    Finset.single_le_sum (f := fun j : ℕ => (j.factorial : ℝ) * (Cm * j) ^ j)
      (fun i _ => by positivity) (Finset.mem_Icc.mpr ⟨hj1, hj6⟩)
  calc (j.factorial : ℝ) * _ * (Cm * (j * 1) * lam) ^ j
      = ((j.factorial : ℝ) * (Cm * j) ^ j) * lam ^ j * ∑ i ∈ Finset.Icc 1 j,
          ‖derivX G (Finset.univ.image es) (expField (lam • A)) i‖ := by
        rw [mul_one, mul_pow]; ring
    _ ≤ _ := by gcongr

end YMFlow.M1.Data
