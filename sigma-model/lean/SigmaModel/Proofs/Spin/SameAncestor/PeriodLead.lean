module

public import SigmaModel.Proofs.Obs.Trace.Folding
public import SigmaModel.Statements.Spin.Variance
public import SigmaModel.Proofs.Exp.BondTerms.Fold

/-! L3688–L3691: the periodized microscopic leading covariance is the
quadratic form of the folded signed row at the current level. -/

public section

namespace SigmaModel.SpinSameAncestor

open ObsTrace ObsTorus ObsFold PeriodQuotient
open scoped Matrix

/-- Evaluate a folded tower row at an arbitrary microscopic representative. -/
theorem folded_row_read (D : TraceTower) (X : TorusChain) {j i : ℕ}
    (hX : X.IsCompatible D.grid j) (hi : i ≤ j) (x : Lattice) (f : X.Grp (0+i) → ℝ) :
    (∑ y, D.foldedRow X 0 i ((X.per 0).proj x) y * f y) =
      ∑' y, D.row 0 i x y * f ((X.per (0+i)).proj y) := by
  let P := fineSites (X.per 0) (X.per (0+i)) (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos i))
    (LiftBandFine.coarse_pow D.φ D.L X hX 0 i (by simpa using hi))
  let Q := coarseSites (X.per (0+i))
  have hInv : P.Invariant Q (D.row 0 i) := D.row_invariant X hX (by simpa using hi)
  have hA : BondTerms.RowLe (D.row 0 i) D.B := by
    intro z
    obtain ⟨hs,hB⟩ := D.weighted_row 0 i z
    have hle (y : Lattice) : ‖D.row 0 i z y‖ ≤
        Real.exp (D.a*euclNorm (y-D.anc 0 i z))*‖D.row 0 i z y‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
        (mul_nonneg D.rate_pos.le (euclNorm_nonneg _)))
    have h := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    exact ⟨h,(h.tsum_le_tsum hle hs).trans hB⟩
  let B := ∑ y, ‖f y‖
  have hB : 0 ≤ B := by positivity
  have hf (y) : ‖f y‖ ≤ B :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ y)
  have h := BondTerms.fold_action_at P Q hA hInv f hB hf x
  unfold TraceTower.foldedRow
  change (∑ y, P.fold Q (D.row 0 i) (P.proj x) y * f y) =
    ∑' y, D.row 0 i x y * f (Q.proj y)
  simpa only [BondTerms.action,smul_eq_mul,tsum_fintype,Function.comp_apply] using h

/-- A folded variance is the contracted product of the two folded rows. -/
theorem folded_pair_lead (D : TraceTower) (X : TorusChain) {j i : ℕ}
    (hX : X.IsCompatible D.grid j) (hi : i < j) (x y : Lattice) :
    spinPeriodCov (X.per 0) D.grid D.C i x y =
      ∑ u, ∑ v, D.foldedRow X 0 i ((X.per 0).proj x) u *
        D.foldedCov X (0+i) u v * D.foldedRow X 0 i ((X.per 0).proj y) v := by
  have he : spinPeriodCov (X.per 0) D.grid D.C i x y =
      D.foldedVariance X 0 i ((X.per 0).proj x) ((X.per 0).proj y) := by
    unfold spinPeriodCov spinPlanarCov TraceTower.foldedVariance TraceTower.varianceKernel
    simp only [Nat.zero_add]
  rw [he]
  rw [D.foldedVariance_eq X hX (by simpa using hi)]
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_mul]

/-- The signed sum of the periodized microscopic covariances is the
periodic covariance applied to the infinite signed plane row. -/
theorem signed_period_lead (D : TraceTower) (X : TorusChain) {j i : ℕ}
    (hX : X.IsCompatible D.grid j) (hi : i < j) (s : Finset Lattice) (a : Lattice → ℝ) :
    let p := fun z => ∑ x ∈ s, a x*D.row 0 i x z
    let K := fun u v => D.foldedCov X (0+i) ((X.per (0+i)).proj u) ((X.per (0+i)).proj v)
    (∑ x ∈ s, ∑ y ∈ s, a x*a y*spinPeriodCov (X.per 0) D.grid D.C i x y) =
      ∑' u, ∑' v, p u*K u v*p v := by
  intro p K
  let q := fun z => ∑ x ∈ s, a x*D.foldedRow X 0 i ((X.per 0).proj x) z
  have hRead (f : X.Grp (0+i) → ℝ) :
      (∑ z, q z*f z) = ∑' z, p z*f ((X.per (0+i)).proj z) := by
    let B := ∑ z : X.Grp (0+i), |f z|
    have hb (z : X.Grp (0+i)) : |f z| ≤ B :=
      Finset.single_le_sum (f := fun z => |f z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z)
    have hs (x : Lattice) :
        Summable fun z => a x*D.row 0 i x z*f ((X.per (0+i)).proj z) := by
      apply Summable.of_norm
      have h := (D.chain_abs 0 i).row x
      refine ((h.mul_left |a x|).mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      intro z
      simp only [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
    calc
      _ = ∑ x ∈ s, a x*(∑ z, D.foldedRow X 0 i ((X.per 0).proj x) z*f z) := by
        simp only [q,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ x ∈ s, a x*(∑' z, D.row 0 i x z*f ((X.per (0+i)).proj z)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [folded_row_read D X hX hi.le]
      _ = _ := by
        simp only [← tsum_mul_left,← mul_assoc]
        rw [← Summable.tsum_finsetSum (fun x _ => hs x)]
        apply tsum_congr
        intro z
        simp only [p,Finset.sum_mul]
  have hQuad :
      (∑ x ∈ s, ∑ y ∈ s, a x*a y*spinPeriodCov (X.per 0) D.grid D.C i x y) =
        ∑ u, ∑ v, q u*D.foldedCov X (0+i) u v*q v := by
    let H (x y : Lattice) (u v : X.Grp (0+i)) :=
      a x*a y*(D.foldedRow X 0 i ((X.per 0).proj x) u * D.foldedCov X (0+i) u v *
        D.foldedRow X 0 i ((X.per 0).proj y) v)
    simp_rw [folded_pair_lead D X hX hi]
    simp only [q,Finset.sum_mul,Finset.mul_sum]
    change (∑ x ∈ s, ∑ y ∈ s, ∑ u, ∑ v, H x y u v) = _
    calc
      _ = ∑ x ∈ s, ∑ u, ∑ y ∈ s, ∑ v, H x y u v :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ u, ∑ x ∈ s, ∑ y ∈ s, ∑ v, H x y u v := Finset.sum_comm
      _ = ∑ u, ∑ y ∈ s, ∑ x ∈ s, ∑ v, H x y u v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u, ∑ y ∈ s, ∑ v, ∑ x ∈ s, H x y u v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ y ∈ s, ∑ x ∈ s, H x y u v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro y _
        exact Finset.sum_congr rfl fun x _ => by dsimp [H]; ring
  rw [hQuad]
  have h (u : X.Grp (0+i)) : (∑ v, q u*D.foldedCov X (0+i) u v*q v) =
      q u*∑ v, q v*D.foldedCov X (0+i) u v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  simp_rw [h]
  rw [hRead]
  apply tsum_congr
  intro z
  rw [hRead (D.foldedCov X (0+i) ((X.per (0+i)).proj z)),← tsum_mul_left]
  apply tsum_congr
  intro w
  dsimp [K]
  ring

end SigmaModel.SpinSameAncestor

