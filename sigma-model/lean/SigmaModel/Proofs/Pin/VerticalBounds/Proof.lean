module

public import SigmaModel.Proofs.Pin.VerticalBounds.Majorants
public import SigmaModel.Proofs.Pin.VerticalBounds.Scales
public import SigmaModel.Proofs.Pin.Vertical.Transport
public import SigmaModel.Proofs.Pin.WedgeDivergence.Diagonal

/-! PinVerticalBounds, L4626–L4641. The chord and transport estimates combine with the
local tensor majorants. The row budgets are uniform before the two inverse orders. -/

public section

namespace SigmaModel

open PinVerticalProof

/-- The three pointwise vertical transport bounds, using the local tensor inputs. -/
theorem PinVerticalBounds.proof_of (hLocal : PinLocalBounds.Stmt)
    (hPatch : PinPatchTensor.Stmt) : PinVerticalBounds.Stmt := by
  classical
  intro n L instL hn hL φ Ag F σ Bpoly d c C hσ hpoly hc hcC
  obtain ⟨Cv, hCv, hVert⟩ := PinVerticalTransport.proof n
  obtain ⟨Cd, hCd, hDiag⟩ := PinDiagonal.proof n
  obtain ⟨Bl, hBl, hlocal⟩ := hLocal n L hn hL φ Ag F σ Bpoly d c C hσ hpoly hc hcC
  obtain ⟨b, B, hb, hB, hpred⟩ := LiftSource.fixed_side_prediction Ag F L
  let a := b / 8
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨Be, hBe, hedge⟩ := Tools.sum_exp_dist (show 0 < a * L by positivity)
  let Bf := (1 + Real.exp (b * L)) * B
  have hBf : 0 < Bf := by dsimp [Bf]; positivity
  let Br := ((L : ℝ)^2 + 1) * Bf
  have hBr : 0 < Br := by dsimp [Br]; positivity
  let Bp := (4 * ((2 : ℕ).factorial : ℝ) / (b/2)^2 * Real.exp (b/2) *
    Real.exp (8 * a * L)) * Br
  have hBp : 0 < Bp := by dsimp [Bp]; positivity
  refine ⟨9, a, by norm_num, ha, ?_⟩
  intro K hK
  refine ⟨transportBudget n K Cv Cd Bp Be Bl,
    transportBudget_pos (by linarith) hCd.le hBp.le hBe.le hBl.le, ?_⟩
  obtain ⟨bs, hbs, hscales⟩ := transport_scales L K hK
  intro J J' Cjet
  obtain ⟨bl, hbl, hl⟩ := hlocal J J' Cjet
  obtain ⟨bt, hbt, ht⟩ := hPatch n L hn hL φ Ag F σ Bpoly d c C hpoly hc hcC J J' Cjet
  refine ⟨max bs (max bl bt), hbs.trans_le (le_max_left _ _), ?_⟩
  intro D hD hJ hC hloc hspec X i hperiod hnext hnext'
  obtain ⟨hs, hside, hside', hscale, hg, hcap⟩ := hscales D.strength
    ((le_max_left _ _).trans hD)
  have hgrid := hloc.1
  have hreg := hloc.2.1
  have hform := hloc.2.2.1
  have hcov := hloc.2.2.2.1
  let M : TransportGeometry D X i K a :=
    { patch :=
        { phi := φ
          grid := hgrid
          period := hperiod
          side := by exact_mod_cast (show 1 ≤ L by omega)
          log := hs
          next := hnext
          scale := hscale }
      side := hside
      multiplier := hK
      rate := ha
      cap := hcap }
  have hpred' := hpred hreg (M.patch.side_eq) hform hcov
  have hfold : KernelLe (X.liftParentDist D.grid i) b (P M) Bf ((L : ℝ)^2 * Bf) := by
    change KernelLe (X.liftParentDist D.grid i) b
      (foldKernel (X.per i).lift (X.per (i+1)).proj
        (liftTruncatedPred D.grid D.covariance (Real.log D.strength))) _ _
    rw [hgrid]
    rw [hgrid] at hreg hcov hpred'
    have hcoarse := hperiod.1
    rw [hgrid] at hcoarse
    exact (LiftSource.folded_compensated_prediction hreg hform hcov hb.le hpred'
      X i hcoarse (Real.log D.strength)).1
  have hP : KernelLe (X.liftParentDist D.grid i) b (P M) Br Br :=
    ObsEnergy.kernel_mono hfold (by dsimp [Br]; nlinarith [sq_nonneg (L : ℝ), hBf.le])
      (by dsimp [Br]; linarith)
  have hrows (x : X.Grp i) : ∑ Y, rowWeight M x Y ≤ Bp :=
    rowWeight_budget M hb rfl hP x
  have he (x : X.Grp i) : ∑ e, edgeWeight M x e ≤ 2 * Be :=
    edgeWeight_budget M hedge x
  have hm (x : X.Grp i) : ∑ Y, P M x Y = 1 := pred_row_one M hloc.2.1 hloc.2.2.2.1 x
  have hl' := hl D ((le_max_left bl bt).trans ((le_max_right bs _).trans hD))
    hJ hC hloc hspec X i hperiod hnext hnext'
  have ht' := ht D ((le_max_right bl bt).trans ((le_max_right bs _).trans hD))
    hJ hC hloc hspec X i hperiod hnext hnext'
  exact majorants_of_pointwise M hCv hCd.le hBp.le hBe.le hBl.le hL hside' hg
    hVert (hDiag (X.Grp i)) hrows he hm J' ht' hl'

end SigmaModel
