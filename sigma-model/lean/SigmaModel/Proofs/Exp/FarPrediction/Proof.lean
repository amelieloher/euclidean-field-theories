module

public import SigmaModel.Proofs.Exp.FarPrediction.Quantitative
public import SigmaModel.Proofs.Exp.FarPrediction.PolynomialJets
public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Obs.Window.Bounds
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist
public import SigmaModel.Statements.Obs.Scalar
import SigmaModel.Proofs.Exp.CentreMean.Kernels
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! Predictor comparison away from marks, `FarPrediction` (L1345–L1350, L1378–L1402). -/

public section

namespace SigmaModel

open FarPrediction ExpCentreMean LiftFlatProof ObsFold
open scoped Matrix

private theorem row_budget_enlarge {I J : Type} {A : I → J → ℝ} {B R : ℝ}
    (h : RowBudget A B) (hle : B ≤ R) : RowBudget A R :=
  fun x => ⟨(h x).1, (h x).2.trans hle⟩

private theorem step_budget_enlarge {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {O : StepOps G G'} {B R : ℝ} (h : StepRowBudgets B O) (hle : B ≤ R) :
    StepRowBudgets R O :=
  ⟨row_budget_enlarge h.root hle, row_budget_enlarge h.root' hle,
    row_budget_enlarge h.isoM hle⟩

theorem FarPrediction.proof_of (hPred : Prediction.Stmt) (hLarge : LargeStep.Stmt) :
    FarPrediction.Stmt := by
  intro n Cl hn hCl
  obtain ⟨aP, BP, Lp, haP, hBP, hpred⟩ := hPred Cl.A Cl.F
  obtain ⟨C, hC, hspin⟩ := rotated_spin_bound n 8
  obtain ⟨Dtail, hDtail, htail⟩ := predictor_exterior_moment haP 64
  obtain ⟨Cchart, hCchart, hchart⟩ := chart_error.{0}
  obtain ⟨Kdist, hKd, hdist⟩ := TorusSiteDist.proof
  obtain ⟨_, Lprec, Pprec, hprec⟩ := PrecisionAt.proof n Cl hn hCl
  obtain ⟨Pscale, hscale⟩ := hLarge n 20 Cl hn
  refine ⟨16, max 2 (max Lp Lprec), max Pprec Pscale, fun L hL σ a => ?_⟩
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have hLp : Lp ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLprec : Lprec ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨W₀, hW₀, hprec⟩ := hprec L hLprec σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hprec⟩ := hprec W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨Kprec, hKprec, hprec⟩ := hprec Kc hKc
  have hKpos : 0 < Kprec := by linarith
  obtain ⟨aw, cw, Cw, r₀, haw, hcw, hCw, hwindow⟩ :=
    WindowBounds.proof Kprec⁻¹ Kprec Kprec⁻¹ Kdist
      (inv_pos.mpr hKpos) hKpos (inv_pos.mpr hKpos) hKd
  let B0 := 5 + 4 * (1 + Cl.B)
  let R := 1 + BP + Cw + Cl.B + B0
  have hR : 1 ≤ R := by dsimp [R, B0]; linarith [hCl.B_pos]
  have hBR : Cl.B ≤ R := by dsimp [R, B0]; linarith [hCl.B_pos]
  have hBPR : BP ≤ R := by dsimp [R, B0]; linarith [hCl.B_pos]
  have hCwR : Cw ≤ R := by dsimp [R, B0]; linarith [hCl.B_pos]
  have hB0R : B0 ≤ R := by dsimp [R, B0]; linarith [hCl.B_pos]
  have hμR : 0 ≤ muConstant R := by unfold muConstant meanConstant; positivity
  let T := 2 * (8 * C)^8 * (Dtail * BP)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨Kscale, hKscale, hSc⟩ := comparison_scales L R C (muConstant R) Cl.c Cl.B
    cw Cw aP T r₀ hR hC hμR hCl.c_pos hCl.B_pos.le hcw hCw.le haP hT
  let Kfinal := max Kscale (comparisonConstant R C Cchart)
  refine ⟨Kfinal, hKscale.trans (le_max_left _ _), fun P hP => ?_⟩
  obtain ⟨Hprec, hprec⟩ := hprec P ((le_max_left _ _).trans hP)
  obtain ⟨Hscale, hscale⟩ := hscale P ((le_max_right _ _).trans hP) L hL₂ Kscale hKscale
  refine ⟨max Hprec Hscale, fun H hH k hk X₀ hData 𝕜 _ G G' _ _ X r δ κ hX hReg => ?_⟩
  subst X₀
  classical
  have hLargeX := hscale H ((le_max_right _ _).trans hH) σ a W Kc k hk X.toStepData hData
  obtain ⟨ε, κform, Ccov, hS, hO, _⟩ := hData.kernels
  have hc₀ : X.S.c₀ = Cl.c₀ := by
    rw [hS]
    rfl
  have hside : 1 ≤ X.g.side := hO.grid.lawful.side_pos
  have hsideL : X.g.side ≤ 5 * L := by rcases hData.side with h | h <;> omega
  have hsideP : Lp ≤ X.g.side := by rcases hData.side with h | h <;> omega
  have hScX := hSc X.toStepData hside hsideL hLargeX
  have hPrecX : IsWindowPrecision X.prec X.T.dist Kprec⁻¹ Kprec Kprec⁻¹ X.range :=
    hprec H ((le_max_left _ _).trans hH) k hk X.toStepData hData G G' X.T X.T' hReg.coarse
  have hW := hwindow G X.prec X.T.dist X.range (hdist G X.T) hScX.window hPrecX
  have halg := folded_algebra X.T X.T' X.g hCl hO hReg.coarse
  rw [← hc₀] at halg
  have hcutRoot : ObsFold.AbsBound X.ker.root :=
    cut_root_abs X.T X.T' X.g hO.step.2.2.2.1
      (AbsBound.of_weighted hCl.c_pos.le
        (fun _ _ => ObsTorus.euclNorm_nonneg _) hO.bounded.root) (cutRange X.M)
  obtain ⟨hF, hCut, hErr⟩ := step_cut_budgets X.T X.T' X.g X.O hO.grid.lawful
    (s := cutRange X.M) hCl.c_pos hCl.B_pos.le (Nat.cast_nonneg _) hO.bounded
  have hFullR := step_budget_enlarge hF hBR
  have hCutR := step_budget_enlarge hCut hBR
  have hKB := kernelBudgets X hCl hO hc₀ hReg.coarse
  have hPredVal := hpred X.g hO.grid hsideP κform Ccov hO.form hO.cov
  have hpExp (x : Lattice) :
      Summable (fun Y => Real.exp (aP * (X.g.centreDist x Y / X.g.side)) * |X.O.pred x Y|) ∧
      (∑' Y, Real.exp (aP * (X.g.centreDist x Y / X.g.side)) * |X.O.pred x Y|) ≤ BP := by
    have hp := (hPredVal.1 [] (by simp)).1 x
    simpa only [hO.step.2.1, latticeDiff, List.length_nil, pow_zero, div_one, Real.norm_eq_abs]
      using hp
  have hBase := rowBudget_of_exp haP.le
    (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hpExp
  have hFold := rowBudget_fold X.T.lift X.T'.proj hBase
  have hP : RowBudget X.ker.pred R := row_budget_enlarge hFold hBPR
  have hMass (x : G) : (∑' Y, X.ker.pred x Y) = 1 := by
    change (∑' Y : G', ∑' Z : {z : Lattice // X.T'.proj z = Y},
      X.O.pred (X.T.lift x) Z) = 1
    rw [fold_mass X.T'.proj (show Summable (X.O.pred (X.T.lift x)) from
      (show Summable (fun Y => ‖X.O.pred (X.T.lift x) Y‖) by
        simpa only [Real.norm_eq_abs] using (hBase (X.T.lift x)).1).of_norm)]
    rw [hO.step.2.1]
    exact (hPredVal.2.1 _).tsum_eq
  intro s o hB hgood hf ρ x hx
  have ho : X.T.blockOf X.g X.T' x = o := site_parent hO.grid.lawful hReg.coarse hx
  have hclose := site_parent_within hO.grid.lawful hReg.coarse x
  rw [ho] at hclose
  have hsideM : (X.g.side : ℝ) ≤ X.M / 2 := by linarith [hScX.geometry]
  have hxFree := free_of_close X s o hO.grid.lawful hReg.coarse hB hf hsideM
    (hclose.symm.mono hsideM)
  have hWin0 := (hW (X.free s.B s.m)).1 0 le_rfl
  simp only [add_zero, div_one] at hWin0
  have hCov := (sum_abs_le (X.free s.B s.m) _
    (absBudget_row (absBudget_of_weighted (by positivity : 0 ≤ 2 * aw)
      (fun y j => ObsEnergy.dist_nonneg X.T y j) hWin0.1) x)).trans hCwR
  have hDef := sum_abs_le (X.free s.B s.m) _
    (absBudget_col (absBudget_of_weighted (by positivity : 0 ≤ 2 * aw)
      (fun y j => ObsEnergy.dist_nonneg X.T y j) hWin0.2) x)
  have hDr (h : RowOf G ⊕ G') (_ : h ∈ X.rows s.B s.m) :=
    (hKB.row h (X.free s.B s.m)).trans hB0R
  have hDc (y : G) (_ : y ∈ X.free s.B s.m) :=
    (hKB.col y (X.rows s.B s.m)).trans hB0R
  have hTailMom := htail 𝕜 n G G' X o x hO.grid.lawful hReg.coarse ho X.O.pred BP
    (hpExp _).1 (hpExp _).2
  have hTailSmall : 2 * (8 * C)^8 * (Dtail * BP *
      Real.exp (-(aP / 2) * (X.M / (4 * (X.g.side : ℝ)) - 1))) ≤
      T * Real.exp (-(aP / 2) * (X.M / (4 * (X.g.side : ℝ)) - 1)) := by
    dsimp [T]
    ring_nf
    exact le_rfl
  have hQuant (m : ℕ) (hm : m ≤ 8) (A : Fin m → G' → Skew n)
      (hA : ∀ j Y v, ‖Matrix.toEuclideanLin (A j Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * (1 + (X.T'.graphDist Y o : ℝ)) ^ 8 * ‖v‖) :=
    quantitative X s o x hO.grid hReg.coarse hO.step.2.2.1
      (by rw [hc₀]; exact hCl.c₀_lt.le) hB hgood hf hxFree ho hR hC hCchart hCl.B_pos.le
      hLargeX hScX halg hcutRoot hFullR hCutR hErr hP hMass hPrecX.symm hCov hDef hDr hDc
      hTailMom.1 hTailMom.2 hTailSmall hm A hA (fun A V i => hspin A V i)
      (fun hb he hw ht => hchart hb he hw ht)
  refine ⟨(hP x).1, ?_⟩
  have hμ := (hQuant 0 (by omega) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)).2
  have hmom (d : ℕ) : Summable fun Y =>
      |X.ker.pred x Y| * (1 + (X.T'.graphDist Y o : ℝ)) ^ d := by
    obtain ⟨D, _, h⟩ := predictor_moment (g := X.g) (T := X.T) (T' := X.T') haP d
    exact (h hO.grid.lawful x o ho (hpExp _).1 (hpExp _).2).1
  apply polynomial_jets X s o x hO.grid hReg.coarse hxFree (hμ.trans_lt (by norm_num))
    (hLargeX.ratioU.1.le.trans hLargeX.ratioU.2.1) hmom
  intro m hm A hA
  apply (hQuant m hm A hA).1.weaken
  have hK : comparisonConstant R C Cchart ≤ Kfinal := le_max_right _ _
  have hK₀ : 0 ≤ Kfinal := (zero_le_one.trans hKscale).trans (le_max_left _ _)
  calc
    _ ≤ Kfinal * X.big ^ 16 * X.u ^ 2 := by gcongr
    _ ≤ ρ := by
      dsimp only [ρ]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_nonneg _))
        (mul_nonneg hK₀ (pow_nonneg (zero_le_one.trans hLargeX.normal.big) _))

end SigmaModel
