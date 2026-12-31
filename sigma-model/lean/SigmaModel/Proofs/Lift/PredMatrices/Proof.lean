module

public import SigmaModel.Statements.Lift.SquareMatrices
public import SigmaModel.Proofs.Obs.Trace.Tower
import SigmaModel.Proofs.Lift.PredMatrices.Paths
import SigmaModel.Proofs.Lift.PredMatrices.FoldRows
import SigmaModel.Proofs.Obs.Trace.Folding
import SigmaModel.Proofs.Obs.Trace.Rows
import SigmaModel.Proofs.Obs.Covariance.Covariance
import SigmaModel.Proofs.Obs.Covariance.Prediction
import SigmaModel.Proofs.Lift.BandFine.Plane
import SigmaModel.Proofs.Step.FormalContraction.KernelBounds
import SigmaModel.Proofs.Tools.Kernels.BlockColumns

/-!
LiftPredMatrices, L4184–L4194. Fold the uniform bulk rows and their differences,
factor the latter along translated paths, and count descendants for the column bounds.
-/

public section

namespace SigmaModel

open scoped Matrix
open ObsTrace ObsTorus ObsFold LiftBandFine LiftPredMatricesAux

noncomputable section

namespace LiftPredMatricesAux

variable (D : TraceTower) (X : TorusChain) (i m : ℕ)
  (hX : X.IsCompatible D.grid (i + m))

private def P (D : TraceTower) (X : TorusChain) (i m : ℕ) :
    Matrix (X.Grp i) (X.Grp (i+m)) ℝ := X.liftPred D.grid D.C i m
private def Q (D : TraceTower) (X : TorusChain) (i m : ℕ) :
    Matrix (EdgeOf (X.Grp i)) (X.Grp (i+m)) ℝ := X.liftGradPred D.grid D.C i m
private def a (D : TraceTower) (X : TorusChain) (i m : ℕ) :
    X.Grp i → X.Grp (i+m) := X.liftAncestor D.grid i m
private def s (D : TraceTower) (m : ℕ) : ℝ := (D.L : ℝ) ^ m

private theorem scale_pos : 0 < s D m := by
  dsimp [s]
  exact pow_pos (by exact_mod_cast D.side_pos) _

include hX in
private theorem coarse : (X.per i).IsCoarse (ordinaryGrid D.φ (D.L ^ m))
    (X.per (i + m)) := coarse_pow D.φ D.L X hX i m le_rfl

private theorem pred_row (x : X.Grp i) : ∑ Y, |P D X i m x Y| ≤ D.B := by
  have h := star_abs_bound D.rate_pos.le (D.rows i m ((X.per i).lift x))
  have hh := Tools.fold_abs_row_bound (X.per i).lift (X.per (i + m)).proj
    (D.row i m) x (by simpa only [Real.norm_eq_abs] using h)
  simpa only [P, TorusChain.liftPred, Matrix.of_apply, tsum_fintype, Real.norm_eq_abs] using hh.2

include hX in
private theorem pred_cov (x : X.Grp i) (Y : X.Grp (i+m)) (z : Lattice) :
    P D X i m (x + (X.per i).proj (D.L ^ m • z))
      (Y + (X.per (i+m)).proj z) = P D X i m x Y := by
  have h := Tools.foldKernel_covariant (coarse D X i m hX) (D.row i m)
    (fun u v t => by rw [ordinary_mat, D.chain_shift]) x Y z
  simpa only [P, TorusChain.liftPred, Matrix.of_apply, ordinary_mat] using h

include hX in
private theorem pred_columns (Y : X.Grp (i+m)) :
    ∑ x, |P D X i m x Y| ≤ D.B * (s D m)^2 := by
  have h := Tools.ordinary_column_sum_le_of_covariant
    (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos m)) (coarse D X i m hX)
    (fun x y => |P D X i m x y|) (fun _ _ => abs_nonneg _)
    (fun x y z => by rw [ordinary_mat, pred_cov D X i m hX])
    (fun x => ⟨(hasSum_fintype _).summable, by simpa only [tsum_fintype] using pred_row D X i m x⟩)
    Y
  simpa only [tsum_fintype, Nat.cast_pow, mul_comm, s] using h.2

private theorem grad_apply (e : EdgeOf (X.Grp i)) (Y : X.Grp (i+m)) :
    Q D X i m e Y = P D X i m (e.1 + (X.per i).step e.2) Y - P D X i m e.1 Y := by
  classical
  simp [P, Q, TorusChain.liftGradPred, Matrix.mul_apply, gradKer, sub_mul,
    Finset.sum_sub_distrib, ite_mul]

include hX in
private theorem pred_at_lift (x : Lattice) (Y : X.Grp (i+m)) :
    P D X i m ((X.per i).proj x) Y =
      ∑' y : {y // (X.per (i+m)).proj y = Y}, D.row i m x y.val := by
  let U := fineSites (X.per i) (X.per (i+m))
    (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos m)) (coarse D X i m hX)
  let V := coarseSites (X.per (i+m))
  exact fold_at_lift U V (D.row_invariant X hX le_rfl) x Y

include hX in
private theorem grad_at_lift (x : Lattice) (μ : Fin 2) (Y : X.Grp (i+m)) :
    Q D X i m ((X.per i).proj x, μ) Y =
      ∑' y : {y // (X.per (i+m)).proj y = Y},
        latticeDiff [μ] (fun u => D.row i m u y.val) x := by
  rw [grad_apply, ← show (X.per i).proj (x + unitStep μ) =
    (X.per i).proj x + (X.per i).step μ by simp [Periods.step]]
  rw [pred_at_lift D X i m hX, pred_at_lift D X i m hX]
  have h (u : Lattice) : Summable (fun y : {y // (X.per (i+m)).proj y = Y} =>
      D.row i m u y.val) := ((D.chain_abs i m).row u).of_norm.subtype _
  rw [← (h _).tsum_sub (h _)]
  rfl

private theorem grad_mass (e : EdgeOf (X.Grp i)) : ∑ Y, Q D X i m e Y = 0 := by
  simp only [grad_apply, Finset.sum_sub_distrib]
  change (∑ Y, D.foldedRow X i m (e.1 + (X.per i).step e.2) Y) -
    (∑ Y, D.foldedRow X i m e.1 Y) = 0
  rw [D.foldedRow_mass, D.foldedRow_mass, sub_self]

include hX in
private theorem grad_moment {c B : ℝ} (hc : 0 ≤ c)
    (hgrad : ∀ x μ, StarLe c (D.anc i m x)
      (fun Y => latticeDiff [μ] (fun u => D.row i m u Y) x) (B / s D m))
    (e : EdgeOf (X.Grp i)) :
    ∑ Y, |Q D X i m e Y| * ((X.per (i+m)).graphDist (a D X i m e.1) Y : ℝ)
      ≤ 2 * (B / s D m) := by
  let x := (X.per i).lift e.1
  have h := fold_star_moment (X.per (i+m)) hc (hgrad x e.2)
  have he : (X.per i).proj x = e.1 := (X.per i).proj_lift _
  simp only [← grad_at_lift D X i m hX, he] at h
  simpa only [mul_comm, a, TorusChain.liftAncestor, TraceTower.anc, x] using h

include hX in
private theorem grad_cov (e : EdgeOf (X.Grp i)) (Y : X.Grp (i+m)) (z : Lattice) :
    Q D X i m (e.1 + (X.per i).proj (D.L^m • z), e.2)
        (Y + (X.per (i+m)).proj z) = Q D X i m e Y := by
  simp only [grad_apply]
  rw [show e.1 + (X.per i).proj (D.L^m • z) + (X.per i).step e.2 =
    (e.1 + (X.per i).step e.2) + (X.per i).proj (D.L^m • z) by abel,
    pred_cov D X i m hX, pred_cov D X i m hX]

include hX in
private theorem anc_cov (x : X.Grp i) (z : Lattice) :
    a D X i m (x + (X.per i).proj (D.L^m • z)) =
      a D X i m x + (X.per (i+m)).proj z := by
  rw [show x + (X.per i).proj (D.L^m • z) =
    (X.per i).proj ((X.per i).lift x + D.L^m • z) by
      simp only [map_add, (X.per i).proj_lift]]
  rw [a, ancestor_project D.side_pos hX i m le_rfl]
  change (X.per (i+m)).proj (D.anc i m ((X.per i).lift x + D.L^m • z)) = _
  rw [D.anc_shift, map_add]
  rfl

include hX in
private theorem edge_factor {c B : ℝ} (hc : 0 ≤ c)
    (hgrad : ∀ x μ, StarLe c (D.anc i m x)
      (fun Y => latticeDiff [μ] (fun u => D.row i m u Y) x) (B / s D m)) :
    ∃ R : Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp (i+m))) ℝ,
      Q D X i m = R * Matrix.of (gradKer (X.per (i+m)).step) ∧
      KernelLe (fun _ _ => 0) 0 R (2 * (B / s D m)) (4 * B * s D m) := by
  classical
  let T := X.per (i+m)
  obtain ⟨W, hw, hcov, hd⟩ := exists_signed_paths T
  let R : Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp (i+m))) ℝ :=
    Matrix.of fun e f => ∑ Y, Q D X i m e Y * W (a D X i m e.1) Y f
  have hf (e : EdgeOf (X.Grp i)) := path_factor_row T W hw hd
    (a D X i m e.1) (Q D X i m e) (grad_mass D X i m e)
  have hr (e : EdgeOf (X.Grp i)) : ∑ f, |R e f| ≤ 2 * (B / s D m) :=
    (hf e).2.trans (grad_moment D X i m hX hc hgrad e)
  have hR (e : EdgeOf (X.Grp i)) (f : EdgeOf (X.Grp (i+m))) (z : Lattice) :
      R (e.1 + (X.per i).proj (D.L^m • z), e.2) (f.1 + T.proj z, f.2) = R e f := by
    change (∑ Y, Q D X i m (e.1 + (X.per i).proj (D.L^m • z), e.2) Y *
      W (a D X i m (e.1 + (X.per i).proj (D.L^m • z))) Y (f.1 + T.proj z, f.2)) = _
    rw [← Equiv.sum_comp (Equiv.addRight (T.proj z))
      (fun Y => Q D X i m (e.1 + (X.per i).proj (D.L^m • z), e.2) Y *
        W (a D X i m (e.1 + (X.per i).proj (D.L^m • z))) Y (f.1 + T.proj z, f.2))]
    simp only [Equiv.coe_addRight, T, anc_cov D X i m hX, grad_cov D X i m hX, hcov, R,
      Matrix.of_apply]
  refine ⟨R, ?_, ?_⟩
  · ext e Y
    exact ((hf e).1 Y).symm
  · have hcol (f : EdgeOf (X.Grp (i+m))) :=
      Tools.ordinary_column_sum_le_of_covariant_tagged
        (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos m)) (coarse D X i m hX)
        (fun e f => |R e f|) (fun _ _ => abs_nonneg _)
        (fun e f z => by rw [ordinary_mat, hR e f z])
        (fun e => ⟨(hasSum_fintype _).summable, by simpa only [tsum_fintype] using hr e⟩) f
    constructor
    · intro e
      simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs, tsum_fintype] using
        And.intro (hasSum_fintype (fun f => |R e f|)).summable (hr e)
    · intro f
      have hh := hcol f
      simp only [Nat.cast_pow, Fintype.card_fin, Nat.cast_ofNat] at hh
      have he : (s D m)^2 * 2 * (2 * (B / s D m)) = 4 * B * s D m := by
        field_simp [ne_of_gt (scale_pos D m)]
        ring
      rw [← he]
      simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs, s] using hh

end LiftPredMatricesAux

theorem LiftPredMatrices.proof_of (hGrad : LiftGradRows.Stmt) : LiftPredMatrices.Stmt := by
  intro A F
  obtain ⟨aR, BR, NR, haR, hBR, _, hrows⟩ := TraceRows.proof A F
  obtain ⟨_, _, NP, _, _, hpred⟩ := Prediction.proof A F
  obtain ⟨c, BG, NG, hc, hBG, hgrad⟩ := hGrad A F
  let B := max BR (4 * BG)
  refine ⟨B, max 4 (max NR (max NP NG)), lt_of_lt_of_le hBR (le_max_left _ _), ?_⟩
  intro φ L hφ hL hN g hg κ C hf ht
  have h4 : 4 ≤ L := by omega
  have hNR : NR ≤ L := by omega
  have hNP : NP ≤ L := by omega
  have hNG : NG ≤ L := by omega
  obtain ⟨aC, M, haC, hM, hcov⟩ := Covariance.proof A F L
  let a := min aR aC
  have ha : 0 < a := lt_min haR haC
  have hCov (j : ℕ) : KernelLe (fun x y => euclNorm (x-y)) a (C j) M M ∧
      (∀ x y, C j x y = C j y x) := by
    obtain ⟨_, C', hC', hu, hDecay, hSym, _⟩ :=
      hcov (ordinaryGrid φ L) hg rfl (κ j) (hf j)
    have he := hu (C j) (ht.cov j)
    rw [← he] at hDecay hSym
    exact ⟨FormalContraction.kernel_rate_mono hDecay (min_le_right _ _)
      (fun _ _ => euclNorm_nonneg _), hSym⟩
  let D : TraceTower :=
    { φ := φ, L := L, large := h4, A := A, F := F, κ := κ, C := C
      regular := hg, form := hf, tower := ht
      a := a, B := BR, M := M, rate_pos := ha, row_pos := hBR, cov_pos := hM
      rows := fun i m x => star_rate
        (hrows g κ C (fun j => ⟨hg,hNR,hf j⟩) ht i m x) (min_le_left _ _)
      mass := fun j => (hpred (ordinaryGrid φ L) hg hNP (κ j) (C j) (hf j) (ht.cov j)).2.1
      cov := fun j => (hCov j).1
      symmetric := fun j => (hCov j).2 }
  intro i m X hX
  change KernelLe (fun _ _ => 0) 0 (P D X i m) B (B * (s D m)^2) ∧
    ∃ R : Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp (i+m))) ℝ,
      Q D X i m = R * Matrix.of (gradKer (X.per (i+m)).step) ∧
      KernelLe (fun _ _ => 0) 0 R (B / s D m) (B * s D m)
  have hB : BR ≤ B := le_max_left _ _
  have hG : 4 * BG ≤ B := le_max_right _ _
  constructor
  · constructor
    · intro x
      simp only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs, tsum_fintype]
      exact ⟨(hasSum_fintype _).summable, (pred_row D X i m x).trans hB⟩
    · intro Y
      simp only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs, tsum_fintype]
      exact ⟨(hasSum_fintype _).summable, (pred_columns D X i m hX Y).trans
        (mul_le_mul_of_nonneg_right hB (sq_nonneg _))⟩
  · obtain ⟨R, he, hk⟩ := edge_factor D X i m hX hc.le
      (fun x μ => hgrad φ L hφ hL hNG hg κ C hf ht i m x μ)
    refine ⟨R, he, ?_⟩
    have hs := scale_pos D m
    constructor
    · intro e
      exact ⟨(hk.1 e).1, (hk.1 e).2.trans (by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hs.le)⟩
    · intro f
      exact ⟨(hk.2 f).1, (hk.2 f).2.trans (mul_le_mul_of_nonneg_right hG hs.le)⟩

end

end SigmaModel
