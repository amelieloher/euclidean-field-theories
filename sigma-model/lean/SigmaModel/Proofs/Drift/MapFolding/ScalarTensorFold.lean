module

public import SigmaModel.Proofs.Drift.MapFolding.TensorFoldEstimate
public import SigmaModel.Proofs.Drift.MapFolding.ScalarLimit
public import SigmaModel.Proofs.Drift.MapFolding.FoldEntries

/-!
# The exact quadratic part of the finite map

L2435. The pointwise plane limit is the Schur convolution. Its
periodization is exact and its outer lift sum is absolute.
-/

public section

open Filter
open scoped Matrix ENNReal Topology

namespace SigmaModel.DriftMapFold

theorem scalar_square_folding {d L : ℕ} [NeZero L] {φ : ℝ → ℝ} {ag : ℕ → ℝ}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular ag) (hκ : Summable (fun x => |κ x|))
    (hC : (ordinaryGrid φ L).IsCovariance κ C)
    (hEven : ∀ x, (ordinaryGrid φ L).nextForm C (-x) = (ordinaryGrid φ L).nextForm C x)
    (hNext : Summable fun x => |(ordinaryGrid φ L).nextForm C x|)
    (T : DriftTensors d Lattice) (hT : T.K = convKer κ) (c : ℝ) :
    let g := ordinaryGrid φ L
    let U : DriftTensor d Lattice 2 := fun I w =>
      g.nextForm C (I 1 - I 0) * inner ℝ (w 0) (w 1)
    TensorFoldEstimate c 0 (fun s _ => driftSquareMap φ L s T 0 2) U := by
  intro g U
  constructor
  · intro I w
    simp_rw [square_zero_time_schur hg hκ hC hEven T hT]
    exact (tendsto_fold_conv hNext (I 0) (I 1)).mul tendsto_const_nhds
  · intro s _ P I w
    let e (z : (i : Fin 1) → {z : Lattice // P.proj z = I i.succ}) :=
      (z 0).val - P.lift (I 0)
    have he : Function.Injective e := by
      intro z z' h
      funext i
      apply Subtype.ext
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact sub_left_inj.mp h
    have h := (hNext.comp_injective he).mul_right |inner ℝ (w 0) (w 1)|
    change Summable (fun z : (i : Fin 1) → {z : Lattice // P.proj z = I i.succ} =>
      |g.nextForm C ((z 0).val - P.lift (I 0)) * inner ℝ (w 0) (w 1)|)
    simpa only [e, Function.comp_apply, abs_mul] using h
  · intro s _ P
    let M : DriftTensors d Lattice := ⟨convKer (g.nextForm C), 0, 0⟩
    have hU : U = M.entry 2 := rfl
    unfold driftTensorNorm
    refine iSup_le fun I => iSup_le fun w => iSup_le fun _ => ?_
    change ENNReal.ofReal (_ * |driftSquareMap φ L s T 0 2 I w - driftFoldTensor P U I w|) ≤ _
    rw [hU, fold_quadratic_entry P M, square_zero_time_schur hg hκ hC hEven T hT]
    change ENNReal.ofReal (_ * |(M.fold P).entry 2 I w - (M.fold P).entry 2 I w|) ≤ _
    simp

end SigmaModel.DriftMapFold

