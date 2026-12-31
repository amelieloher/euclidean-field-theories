module

public import SigmaModel.Proofs.Spin.Accumulation.Common
public import SigmaModel.Proofs.Spin.Covariance.LevelGeometry
public import SigmaModel.Proofs.Obs.Trace.Tower

/-! Periodized row covariances for the variance sum, L3668 and L3774. -/

public section

namespace SigmaModel.SpinAccumulation

open ObsTrace ObsFold SpinCovarianceProof

noncomputable section

@[expose] def periodRow (T : TraceTower) (X : TorusChain) (i : ℕ)
    (x : Lattice) (v : X.Grp i) : ℝ :=
  ∑' z : {z // (X.per i).proj z = v}, T.row 0 i x z.1

@[expose] def periodKernel (T : TraceTower) (X : TorusChain) (i : ℕ)
    (u v : X.Grp i) : ℝ :=
  foldKernel (X.per i).lift (X.per i).proj (T.C i) u v

theorem period_covariance_eq (T : TraceTower) [NeZero T.L] (t m i : ℕ) [NeZero t]
    (hi : i < m) (x y : Lattice) :
    let X := rectChain (towerSide T.L t m) (towerSide T.L t m)
    spinPeriodCov (X.per 0) T.grid T.C i x y =
      rowBilin (periodKernel T X i) (periodRow T X i x) (periodRow T X i y) := by
  intro X
  have hC (k : ℕ) (Z x y : Lattice) := ObsFold.cov_translate T.regular
    (T.form k) (T.tower.cov k) Z x y
  have hp (z x y : Lattice) :
      T.C i (x+rectangleShift (towerSide T.L t m i) (towerSide T.L t m i) z)
        (y+rectangleShift (towerSide T.L t m i) (towerSide T.L t m i) z) = T.C i x y := by
    rw [rectangle_block_shift T.φ T.L t t m i hi]
    exact hC i _ _ _
  exact rectangle_covariance_bilinear T.φ T.L t t m i hi.le T.C hC (T.chain_abs 0 i)
    (cov_abs (T.tower.cov i)) hp x y

theorem period_row_mass (T : TraceTower) (X : TorusChain) (i : ℕ) (x : Lattice) :
    ∑ v, |periodRow T X i x v| ≤ T.B := by
  simpa only [periodRow,zero_mul,Real.exp_zero,mul_one] using
    folded_star_row (X.per i) (T.row 0 i x) (T.anc 0 i x)
      (a := 0) (c := T.a) le_rfl T.rate_pos.le (T.rows 0 i x)

theorem period_row_difference (T : TraceTower) (X : TorusChain) (i : ℕ)
    (x y : Lattice) {a R : ℝ} (ha : 0 ≤ a)
    (h : StarLe a (T.anc 0 i x) (fun z => T.row 0 i x z-T.row 0 i y z) R) :
    ∑ v, |periodRow T X i x v-periodRow T X i y v| ≤ R := by
  have he (v : X.Grp i) : periodRow T X i x v-periodRow T X i y v =
      ∑' z : {z // (X.per i).proj z = v}, (T.row 0 i x z.1-T.row 0 i y z.1) := by
    unfold periodRow
    exact (Summable.tsum_sub ((T.chain_mass 0 i x).summable.subtype
      (fun z => (X.per i).proj z = v))
      ((T.chain_mass 0 i y).summable.subtype (fun z => (X.per i).proj z = v))).symm
  simp_rw [he]
  simpa only [zero_mul,Real.exp_zero,mul_one] using folded_star_row (X.per i)
    (fun z => T.row 0 i x z-T.row 0 i y z) (T.anc 0 i x) (a := 0) (c := a)
      le_rfl ha h

theorem period_kernel_bound (T : TraceTower) (X : TorusChain) (i : ℕ) (u v : X.Grp i) :
    |periodKernel T X i u v| ≤ T.M :=
  folded_entry_bound (X.per i) T.a T.M T.rate_pos.le (T.C i) (T.cov i) _ _

theorem period_covariance_decay (T : TraceTower) [NeZero T.L] (t m i : ℕ) [NeZero t]
    (hi : i < m) (x y : Lattice) :
    let X := rectChain (towerSide T.L t m) (towerSide T.L t m)
    |spinPeriodCov (X.per 0) T.grid T.C i x y| ≤
      T.M*T.B^2*Real.exp (-T.a*(X.per i).dist
        ((X.per i).proj (T.anc 0 i x)) ((X.per i).proj (T.anc 0 i y))) := by
  intro X
  rw [period_covariance_eq T t m i hi x y]
  exact folded_leading_decay (X.per i) (T.row 0 i x) (T.row 0 i y)
    (T.anc 0 i x) (T.anc 0 i y) T.a T.a T.B T.M T.rate_pos.le le_rfl
    T.row_pos.le T.cov_pos.le (T.rows 0 i x) (T.rows 0 i y) (T.C i) (T.cov i)

end

end SigmaModel.SpinAccumulation
