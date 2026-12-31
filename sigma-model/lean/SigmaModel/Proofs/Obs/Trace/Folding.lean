module

public import SigmaModel.Proofs.Obs.Trace.VarianceKernel
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients
public import SigmaModel.Proofs.Tools.Kernels.Folding
import SigmaModel.Proofs.Obs.Fold.Periodisation
import SigmaModel.Proofs.Drift.HighPrediction.PredictionKernel

/-! Folding the chain and propagated covariance into any compatible torus (L905-L918). -/

public section

open scoped Matrix

namespace SigmaModel.ObsTrace
open ObsTorus ObsFold PeriodQuotient

theorem kerMul_matrix {X Y Z : Type} [Fintype Y]
    (A : Matrix X Y ℝ) (B : Matrix Y Z ℝ) : kerMul A B = A * B := by
  funext x z
  exact tsum_fintype _

theorem kerOne_matrix {X : Type} [DecidableEq X] :
    (kerOne : Matrix X X ℝ) = (1 : Matrix X X ℝ) := by
  ext x y
  rw [Matrix.one_apply]
  by_cases h : x = y <;> simp [kerOne, h]

/-- A folded covariant kernel can be evaluated at any lift of its first argument. -/
theorem fold_at_lift {Γ X Y U V : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V)
    {K : X → Y → ℝ} (hK : P.Invariant Q K) (x : X) (y : V) :
    P.fold Q K (P.proj x) y = ∑' z : {z // Q.proj z = y}, K x z.val := by
  obtain ⟨γ,hγ⟩ := (P.orbit (P.lift (P.proj x)) x).mp (P.proj_lift _)
  let e : {z // Q.proj z = y} ≃ {z // Q.proj z = y} :=
    { toFun := fun z => ⟨Q.shift γ z.val, (Q.proj_shift γ z.val).trans z.property⟩
      invFun := fun z => ⟨Q.shift (-γ) z.val, (Q.proj_shift (-γ) z.val).trans z.property⟩
      left_inv z := Subtype.ext (by
        change Q.shift (-γ) (Q.shift γ z.val) = z.val
        rw [← Q.add_shift, neg_add_cancel, Q.zero_shift])
      right_inv z := Subtype.ext (by
        change Q.shift γ (Q.shift (-γ) z.val) = z.val
        rw [← Q.add_shift, add_neg_cancel, Q.zero_shift]) }
  change (∑' z : {z // Q.proj z = y}, K (P.lift (P.proj x)) z.val) = _
  rw [← e.tsum_eq (fun z => K x z.val)]
  apply tsum_congr
  intro z
  change K (P.lift (P.proj x)) z.val = K x (Q.shift γ z.val)
  exact (hK γ (P.lift (P.proj x)) z.val).symm.trans
    (congrArg (fun u => K u (Q.shift γ z.val)) hγ)

namespace TraceTower

variable (D : TraceTower) (X : TorusChain)

@[expose] noncomputable def foldedRow (k h : ℕ) : Matrix (X.Grp k) (X.Grp (k + h)) ℝ :=
  foldKernel (X.per k).lift (X.per (k + h)).proj (D.row k h)

@[expose] noncomputable def foldedCov (i : ℕ) : Matrix (X.Grp i) (X.Grp i) ℝ :=
  foldKernel (X.per i).lift (X.per i).proj (D.C i)

@[expose] noncomputable def foldedPred (i : ℕ) : Matrix (X.Grp i) (X.Grp (i + 1)) ℝ :=
  foldKernel (X.per i).lift (X.per (i + 1)).proj ((D.grid i).pred (D.C i))

@[expose] noncomputable def foldedVariance (k h : ℕ) : Matrix (X.Grp k) (X.Grp k) ℝ :=
  foldKernel (X.per k).lift (X.per k).proj (D.varianceKernel k h)

theorem foldedRow_mass (k h : ℕ) (x : X.Grp k) :
    ∑ y, D.foldedRow X k h x y = 1 := by
  have hh := Tools.fold_row_hasSum (X.per k).lift (X.per (k + h)).proj (D.row k h) x
    ((D.chain_abs k h).row ((X.per k).lift x))
  rw [(D.chain_mass k h ((X.per k).lift x)).tsum_eq] at hh
  have he := hh.tsum_eq
  rw [tsum_fintype] at he
  exact he

theorem foldedRow_zero (k : ℕ) [DecidableEq (X.Grp k)] :
    D.foldedRow X k 0 = 1 := by
  rw [foldedRow]
  change foldKernel (X.per k).lift (X.per k).proj kerOne = _
  rw [ObsFold.fold_one]
  exact kerOne_matrix

theorem foldedRow_succ {j k h : ℕ} (hX : X.IsCompatible D.grid j) (hh : k + h < j) :
    D.foldedRow X k (h + 1) = D.foldedRow X k h * D.foldedPred X (k + h) := by
  let P := fineSites (X.per k) (X.per (k + (h + 1)))
    (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos (h + 1)))
    (LiftBandFine.coarse_pow D.φ D.L X hX k (h + 1) (by omega))
  let Q := fineSites (X.per (k + h)) (X.per (k + h + 1)) D.regular.lawful (hX _ hh)
  let R := coarseSites (X.per (k + h + 1))
  have hInv : Q.Invariant R ((D.grid (k + h)).pred (D.C (k + h))) := by
    intro γ x Y
    change (D.grid (k + h)).pred (D.C (k + h))
      ((D.grid (k + h)).mat *ᵥ γ.val + x) (γ.val + Y) = _
    rw [add_comm _ x, add_comm _ Y]
    have hs : Summable (fun u => |D.κ (k + h) u|) := by
      simpa only [convKer, sub_zero, Real.norm_eq_abs] using (conv_abs (D.form (k + h))).row 0
    exact DriftHighPrediction.prediction_translate D.regular hs (D.tower.cov (k + h)) x Y γ.val
  have he := P.fold_mul Q R (D.chain_abs k h) (D.pred_abs (k + h)) hInv
  change (D.foldedRow X k (h + 1) : X.Grp k → X.Grp (k + (h + 1)) → ℝ) =
    kerMul (D.foldedRow X k h) (D.foldedPred X (k + h)) at he
  rw [kerMul_matrix] at he
  exact he

theorem row_invariant {j k h : ℕ} (hX : X.IsCompatible D.grid j) (hh : k + h ≤ j) :
    (fineSites (X.per k) (X.per (k + h)) (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos h))
      (LiftBandFine.coarse_pow D.φ D.L X hX k h hh)).Invariant
      (coarseSites (X.per (k + h))) (D.row k h) := by
  intro γ x Y
  change D.row k h ((ordinaryGrid D.φ (D.L ^ h)).mat *ᵥ γ.val + x) (γ.val + Y) = _
  rw [add_comm _ x, add_comm _ Y, LiftBandFine.ordinary_mat, D.chain_shift]

theorem cov_invariant {j i : ℕ} (hX : X.IsCompatible D.grid j) (hi : i < j) :
    (coarseSites (X.per i)).Invariant (coarseSites (X.per i)) (D.C i) := by
  intro γ x y
  obtain ⟨Z,_,hZ⟩ := (hX i hi γ.val).mp γ.property
  change D.C i (γ.val + x) (γ.val + y) = _
  rw [hZ, add_comm _ x, add_comm _ y]
  exact cov_translate D.regular (D.form i) (D.tower.cov i) Z x y

theorem variance_invariant {j k h : ℕ} (hX : X.IsCompatible D.grid j) (hh : k + h < j) :
    (fineSites (X.per k) (X.per (k + h)) (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos h))
      (LiftBandFine.coarse_pow D.φ D.L X hX k h hh.le)).Invariant
    (fineSites (X.per k) (X.per (k + h)) (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos h))
      (LiftBandFine.coarse_pow D.φ D.L X hX k h hh.le)) (D.varianceKernel k h) :=
  ((D.row_invariant X hX hh.le).mul (D.cov_invariant X hX hh)).mul
    (D.row_invariant X hX hh.le).transpose

theorem foldedVariance_eq {j k h : ℕ} (hX : X.IsCompatible D.grid j) (hh : k + h < j) :
    D.foldedVariance X k h =
      D.foldedRow X k h * D.foldedCov X (k + h) * (D.foldedRow X k h)ᵀ := by
  let P := fineSites (X.per k) (X.per (k + h)) (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos h))
    (LiftBandFine.coarse_pow D.φ D.L X hX k h hh.le)
  let Q := coarseSites (X.per (k + h))
  have ht := D.row_invariant X hX hh.le
  have hc := D.cov_invariant X hX hh
  have hA := D.chain_abs k h
  have hC := cov_abs (D.tower.cov (k + h))
  change P.fold P (kerMul (kerMul (D.row k h) (D.C (k + h))) (kerT (D.row k h))) = _
  rw [P.fold_mul Q P (hA.mul hC).2 hA.transpose ht.transpose,
    P.fold_mul Q Q hA hC hc, P.fold_transpose Q ht]
  change kerMul (kerMul (D.foldedRow X k h) (D.foldedCov X (k + h)))
    (kerT (D.foldedRow X k h)) = _
  rw [kerMul_matrix]
  change kerMul (D.foldedRow X k h * D.foldedCov X (k + h)) (D.foldedRow X k h)ᵀ = _
  exact kerMul_matrix _ _

theorem foldedVariance_at_lift {j k h : ℕ} (hX : X.IsCompatible D.grid j)
    (hh : k + h < j) (x : Lattice) (y : X.Grp k) :
    D.foldedVariance X k h ((X.per k).proj x) y =
      ∑' z : {z // (X.per k).proj z = y}, D.varianceKernel k h x z.val := by
  let P := fineSites (X.per k) (X.per (k + h)) (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos h))
    (LiftBandFine.coarse_pow D.φ D.L X hX k h hh.le)
  exact fold_at_lift P P (D.variance_invariant X hX hh) x y

end TraceTower
end SigmaModel.ObsTrace
