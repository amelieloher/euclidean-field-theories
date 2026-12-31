module

public import SigmaModel.Proofs.Grad.ReferenceWeights.Folding
public import SigmaModel.Proofs.Obs.Trace.Sums
public import SigmaModel.Proofs.Drift.HighPrediction.PredictionKernel
public import SigmaModel.Proofs.Obs.Fold.Periodisation

/-! Identifying the finite free trace with Paper 1's propagated variance, P2:L3247. -/

public section

namespace SigmaModel.GradReferenceWeights

open Compact Grad SigmaModel.Pred ObsFold ObsTrace Finset
open scoped Matrix

noncomputable section

private theorem reference_neZero (s : Schedule) (hs : s.Valid) (i : ℕ) :
    NeZero (s.sideAt true i) := by
  by_cases h : i ≤ s.J
  · exact s.levelNeZero hs true ⟨i, by omega⟩
  · have hz := s.levelNeZero hs true (Fin.last s.J)
    change NeZero (referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J i)
    have he : referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J i =
        s.sideAt true s.J := by
      simp [Schedule.sideAt, referenceSide, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]
    rwa [he]

private theorem card_site (R : ℕ) [NeZero R] : (Fintype.card (Site R R) : ℝ) = (R : ℝ)^2 := by
  simp [Site, Fintype.card_prod, ZMod.card, pow_two]

private theorem trace_scaled_gram {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (T : Matrix X Y ℝ) (C : Matrix Y Y ℝ) (u v : ℝ) (hu : u ≠ 0)
    (hv : v ≠ 0) :
    ((u/v) • (T.transpose*T) * C).trace / u = (T*C*T.transpose).trace / v := by
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm T.transpose]
  rw [smul_eq_mul]
  field_simp

private theorem push_gram {X Y Z : Type*} [Fintype Y] [Fintype Z] [Fintype X]
    (L : ℕ) (T : Matrix X Y ℝ) (P : Matrix Y Z ℝ) (u v w : ℝ)
    (hL : (L : ℝ) ≠ 0) (h : u = (L : ℝ)^2*w) :
    pushWeight L P ((u/v) • (T.transpose*T)) = (w/v) • ((T*P).transpose*(T*P)) := by
  rw [pushWeight, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.transpose_mul]
  congr 1
  · rw [h]
    field_simp
  · simp only [Matrix.mul_assoc]

private def rowFromZero (D : TraceTower) (X : TorusChain) (j : ℕ) :
    Matrix (X.Grp 0) (X.Grp j) ℝ := foldKernel (X.per 0).lift (X.per j).proj (D.row 0 j)

private theorem coarseFromZero (D : TraceTower) (X : TorusChain) {m j : ℕ}
    (hX : X.IsCompatible D.grid m) (hj : j ≤ m) :
    (X.per 0).IsCoarse (ordinaryGrid D.φ (D.L^j)) (X.per j) :=
  Eq.mp (congrArg (fun t => (X.per 0).IsCoarse (ordinaryGrid D.φ (D.L^j)) (X.per t))
    (Nat.zero_add j)) (LiftBandFine.coarse_pow D.φ D.L X hX 0 j (by omega))

private theorem rowFromZero_succ (D : TraceTower) (X : TorusChain)
    [∀ i, Fintype (X.Grp i)] {m j : ℕ} (hX : X.IsCompatible D.grid m) (hj : j < m) :
    rowFromZero D X (j+1) = rowFromZero D X j * D.foldedPred X j := by
  let P := ObsTorus.fineSites (X.per 0) (X.per (j+1))
    (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos (j+1)))
    (coarseFromZero D X hX (by omega : j+1 ≤ m))
  let Q := ObsTorus.fineSites (X.per j) (X.per (j+1)) D.regular.lawful (hX j hj)
  let R := ObsTorus.coarseSites (X.per (j+1))
  have hInv : Q.Invariant R ((D.grid j).pred (D.C j)) := by
    intro γ x Y
    change (D.grid j).pred (D.C j) ((D.grid j).mat *ᵥ γ.val + x) (γ.val + Y) = _
    rw [add_comm _ x, add_comm _ Y]
    have hs : Summable (fun u => |D.κ j u|) := by
      simpa only [convKer, sub_zero, Real.norm_eq_abs] using (conv_abs (D.form j)).row 0
    exact DriftHighPrediction.prediction_translate D.regular hs (D.tower.cov j) x Y γ.val
  have he := P.fold_mul Q R (D.chain_abs 0 j) (D.pred_abs j) hInv
  change foldKernel (X.per 0).lift (X.per (j+1)).proj
      (kerMul (D.row 0 j) ((D.grid j).pred (D.C j))) =
    kerMul (rowFromZero D X j) (D.foldedPred X j) at he
  rw [ObsTrace.kerMul_matrix] at he
  have hrow : D.row 0 (j+1) = kerMul (D.row 0 j) ((D.grid j).pred (D.C j)) := by
    change predChain D.grid D.C 0 (j+1) = _
    rw [predChain, Nat.zero_add]
  unfold rowFromZero
  rw [hrow]
  exact he

private theorem varianceFromZero (D : TraceTower) (X : TorusChain)
    [∀ i, Fintype (X.Grp i)] {m j : ℕ} (hX : X.IsCompatible D.grid m) (hj : j < m) :
    D.foldedVariance X 0 j =
      rowFromZero D X j * D.foldedCov X j * (rowFromZero D X j).transpose := by
  let P := ObsTorus.fineSites (X.per 0) (X.per j)
    (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos j))
    (coarseFromZero D X hX hj.le)
  let Q := ObsTorus.coarseSites (X.per j)
  have hRow : P.Invariant Q (D.row 0 j) := by
    intro γ x Y
    change D.row 0 j ((ordinaryGrid D.φ (D.L^j)).mat *ᵥ γ.val + x) (γ.val + Y) = _
    rw [add_comm _ x, add_comm _ Y, LiftBandFine.ordinary_mat, D.chain_shift]
  have hCov := D.cov_invariant X hX hj
  have hA := D.chain_abs 0 j
  have hC := cov_abs (D.tower.cov j)
  have hv : (D.foldedVariance X 0 j : Matrix (X.Grp 0) (X.Grp 0) ℝ) =
      P.fold P (kerMul (kerMul (D.row 0 j) (D.C j)) (kerT (D.row 0 j))) := by
    simp only [TraceTower.foldedVariance, TraceTower.varianceKernel, Nat.zero_add]
    rfl
  rw [hv, P.fold_mul Q P (hA.mul hC).2 hA.transpose hRow.transpose,
    P.fold_mul Q Q hA hC hCov, P.fold_transpose Q hRow]
  change kerMul (kerMul (rowFromZero D X j) (D.foldedCov X j))
    (rowFromZero D X j).transpose = _
  rw [ObsTrace.kerMul_matrix, ObsTrace.kerMul_matrix]

theorem free_trace (D : TraceTower) (s : Schedule) (hs : s.Valid) (hL : s.L = D.L)
    (a B q : ℝ) (ha : 0 ≤ a)
    (hT : ∀ i : Fin s.J, let g := s.grid hs true i
      Transport g (g.liftP D.φ (D.C i.val)) a B q)
    (hW : ∀ i : Fin (s.J+1), let W := referencePlaneWeights s hs D.φ (fun j => D.C j.val) i
      AbsBound W ∧ ∀ x y z, W (x+z) (y+z) = W x y)
    (hpred : ∀ i : Fin s.J, ∀ x Y,
      (s.grid hs true i).liftP D.φ (D.C i.val) x Y = (D.grid i.val).pred (D.C i.val) x Y)
    (i : Fin s.J) :
    let R := s.sideAt true 0
    let : NeZero R := s.levelNeZero hs true 0
    let : NeZero (s.sideAt true i.val) := s.levelNeZero hs true i.castSucc
    traceMean (planeFold (s.sideAt true i.val)
      (referencePlaneWeights s hs D.φ (fun j => D.C j.val) i.castSucc))
      (planeFold (s.sideAt true i.val) (D.C i.val)) =
      (∑ x : Site R R, torusPredVar D.grid D.C 0 i.val (Periods.square R R) x) / (R : ℝ)^2 := by
  let : ∀ j : ℕ, NeZero (s.sideAt true j) := reference_neZero s hs
  let X := rectChain (s.sideAt true) (s.sideAt true)
  let qcard (j : ℕ) : ℝ := (s.sideAt true j : ℝ)^2
  have hcard (j : ℕ) : (Fintype.card (X.Grp j) : ℝ) = qcard j :=
    card_site (s.sideAt true j)
  have hpos (j : ℕ) : 0 < qcard j := by
    have hp : 0 < s.sideAt true j := Nat.pos_of_ne_zero (NeZero.ne _)
    dsimp [qcard]
    positivity
  have hcomp : X.IsCompatible D.grid s.J := by
    apply rectChain_isCompatible
    all_goals
      intro j hj
      have he := schedule_side_eq s ⟨j, hj⟩
      change s.sideAt true j = s.L * s.sideAt true (j+1) at he
      rwa [hL] at he
  have hGram (j : Fin (s.J+1)) :
      planeFold (s.sideAt true j) (referencePlaneWeights s hs D.φ (fun k => D.C k.val) j) =
        ((qcard j / qcard 0) •
          ((rowFromZero D X j.val).transpose * rowFromZero D X j.val) :
          Matrix (X.Grp j) (X.Grp j) ℝ) := by
    induction j using Fin.induction with
    | zero =>
      have hz : rowFromZero D X 0 = 1 := by
        change foldKernel (X.per 0).lift (X.per 0).proj kerOne = _
        rw [ObsFold.fold_one]
        exact ObsTrace.kerOne_matrix
      simp only [referencePlaneWeights, Fin.induction_zero, planeFold, ObsFold.fold_one]
      change (kerOne : Matrix (X.Grp 0) (X.Grp 0) ℝ) =
        (qcard 0 / qcard 0) • ((rowFromZero D X 0).transpose * rowFromZero D X 0)
      rw [hz, div_self (hpos 0).ne', Matrix.transpose_one, Matrix.one_mul, one_smul]
      exact ObsTrace.kerOne_matrix
    | succ j ih =>
      let g := s.grid hs true j
      let W := referencePlaneWeights s hs D.φ (fun k => D.C k.val) j.castSucc
      have hf := fold_push (hT j).legal (hT j).exactSide
        (AbsBound.of_weighted ha (fun _ _ => by positivity) (hT j).bound)
        (hW j.castSucc).1 (hT j).covariant (hW j.castSucc).2
      have hP : foldKernel (Periods.square g.fine g.fine).lift
          (Periods.square g.coarse g.coarse).proj (g.liftP D.φ (D.C j.val)) =
          D.foldedPred X j.val := by
        unfold TraceTower.foldedPred
        rw [show g.liftP D.φ (D.C j.val) = (D.grid j.val).pred (D.C j.val) from
          funext fun x => funext fun Y => hpred j x Y]
        rfl
      have hj := j.isLt
      have hh := rowFromZero_succ D X hcomp hj
      change planeFold g.coarse (planeWeightPush g.L (g.liftP D.φ (D.C j.val)) W) =
        ((qcard (j.val + 1) / qcard 0) •
          ((rowFromZero D X (j.val+1)).transpose * rowFromZero D X (j.val+1)) :
          Matrix (X.Grp (j.val+1)) (X.Grp (j.val+1)) ℝ)
      rw [hf, hP, hh]
      have hq : qcard j.val = (g.L : ℝ)^2 * qcard (j.val+1) := by
        dsimp [qcard, g, Schedule.grid]
        rw [schedule_side_eq s j, Nat.cast_mul, mul_pow]
      have ih' : planeFold g.fine W =
          ((qcard j.val / qcard 0) • ((rowFromZero D X j.val).transpose * rowFromZero D X j.val) :
            Matrix (X.Grp j.val) (X.Grp j.val) ℝ) := ih
      rw [ih']
      exact push_gram g.L (rowFromZero D X j.val) (D.foldedPred X j.val) _ _ _
        (by change (s.L : ℝ) ≠ 0; rw [hL]; exact_mod_cast D.side_pos.ne') hq
  have hv := varianceFromZero D X hcomp i.isLt
  dsimp only
  have hg := hGram i.castSucc
  change planeFold (s.sideAt true i.val)
    (referencePlaneWeights s hs D.φ (fun j => D.C j.val) i.castSucc) = _ at hg
  rw [hg]
  change (_ * D.foldedCov X i.val).trace / (Fintype.card (X.Grp i.val) : ℝ) =
    (D.foldedVariance X 0 i.val).trace / qcard 0
  rw [hcard, hv]
  exact trace_scaled_gram (rowFromZero D X i.val) (D.foldedCov X i.val)
    _ _ (hpos i.val).ne' (hpos 0).ne'

end
end SigmaModel.GradReferenceWeights
