module

public import SigmaModel.Proofs.Point.HeatCells.Geometry
public import SigmaModel.Proofs.Point.HeatCells.FinalScale
public import SigmaModel.Proofs.Mob.DirectionGram.Proof
public import SigmaModel.Proofs.Mob.Telescope.Proof

/-! PointHeatCellMoments, L7680–L7704. Select a cell at the first scale at least
four times the separation, then use the common smooth local direction. -/

public section

namespace SigmaModel

open MeasureTheory

open PointHeatCells

private theorem grid_strengths {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {H β : ℝ} (hH : 2 ≤ H) (hβ : H ≤ β) :
    ∃ B : ℕ → ℝ, ∀ i ≤ gridTop n L H β, IsRemaining n β ((L : ℝ) ^ i) (B i) := by
  classical
  have hbranch : (2 * Real.pi)⁻¹ ≤ H := by
    have h := inv_le_one_of_one_le₀ (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    linarith
  have hall (i : ℕ) : ∃ b : ℝ, i ≤ gridTop n L H β →
      IsRemaining n β ((L : ℝ) ^ i) b := by
    by_cases hi : i ≤ gridTop n L H β
    · obtain ⟨b, hb, _⟩ := GridRemaining.proof n hn L (by omega) H β hbranch hβ i hi
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose B hB using hall
  exact ⟨B, hB⟩

theorem PointHeatCellMoments.proof_of (hclose : MobDirectionCloseness.Stmt)
    (hwindow : CountWindow.Stmt) : PointHeatCellMoments.Stmt := by
  have hgram := MobDirectionGram.proof_of
    (MobDerivativeTelescope.proof_of hclose MobProjectionGram.proof)
  intro n hn a ha l hl
  obtain ⟨L₀, hL₀, uniform⟩ := uniform_cell hclose hgram hwindow n hn a ha l hl
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL hdy
  have hL2 : 2 ≤ L := by omega
  obtain ⟨H, K, C₁, Bmin, hH, hK, hC₁, hBmin, uniform⟩ := uniform L hL hdy
  obtain ⟨D, hD, cell⟩ := select_cell_scale hn hL2 hH
  let M := max 1 (spinNu n l) * D
  let Cl := 2 * C₁ + M
  let Cd := 2 * C₁ + M * (1 + 2 * K)
  let Cg := 2 * C₁
  let C := 1 + D + (2 * Cl + Cl ^ 2) + Cd ^ 2 + K ^ 2 * Cg ^ 2
  let B₀ := max (H + D) (max (Bmin + D) (max (2 * D) 1))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hCl : 0 ≤ Cl := by dsimp [Cl]; positivity
  have hCd : 0 ≤ Cd := by dsimp [Cd]; positivity
  have hCg : 0 ≤ Cg := by dsimp [Cg]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, B₀, hC, (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)), ?_⟩
  intro β r B hrem hlarge R _ hR haR x y hdist
  have hbig : H + D ≤ B := (le_max_left ..).trans hlarge
  have hBmin' : Bmin + D ≤ B := ((le_max_left ..).trans (le_max_right ..)).trans hlarge
  have hhalf' : 2 * D ≤ B :=
    ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hlarge
  have hB : 1 ≤ B := by linarith
  have hβ : H ≤ β := by linarith [hrem.le hn]
  obtain ⟨j, hj, hscale, hscale', b, hb, hbl, hbu⟩ := cell hrem hbig
  have hBcell : Bmin ≤ b := by linarith
  have hb' : 1 ≤ b := hBmin.trans hBcell
  have hhalf : B / 2 ≤ b := by linarith
  obtain ⟨Bseq, hBseq⟩ := grid_strengths hn hL2 hH hβ
  have hBj : Bseq j = b := isRemaining_unique hn (hBseq j hj) hb
  have hgrid : MassGridData n L H β Bseq j := ⟨hβ, hj, hBseq⟩
  obtain ⟨hfit, witness⟩ := uniform β Bseq j R hgrid (by rwa [hBj]) hR haR
  have hdist' : siteDist x y < L ^ j := by
    have h : (siteDist x y : ℝ) < (L : ℝ) ^ j := by linarith [hrem.1]
    exact_mod_cast h
  obtain ⟨o, hx, hy⟩ := containing_square x y hdist'
  have hEll : 0 < L ^ j := pow_pos (by omega) _
  have hw : Nonempty (CellWitness n l R (L ^ j) β b K C₁ o) := by
    have h := witness o
    rwa [hBj] at h
  obtain ⟨w⟩ := hw
  have hβpos : 0 < β := by linarith
  obtain ⟨hlen, hdiff, hgrad⟩ := rescaled_cell hn hβpos hB hb' hhalf hbu
    (by linarith : B - b ≤ D) hD.le hC₁.le hK.le o hEll w
  have hscaleR : 4 * r ≤ (L ^ j : ℕ) := by exact_mod_cast hscale
  obtain ⟨Y, g, dg, hgraph, hnorm, herr, henergy⟩ :=
    finish_cell hn o hfit hβpos hB hrem.1 hscaleR w.y w.smooth_y w.unit_y
      w.H w.smooth_H hK.le hCl hCd hCg w.deriv_H hlen hdiff hgrad
  refine ⟨o, j, b, ?_, ?_, hx, hy, hscaleR, ?_, Y, g, dg, hgraph, ?_, ?_, ?_⟩
  · exact_mod_cast hb
  · rw [abs_of_nonpos (sub_nonpos.mpr hbu)]
    dsimp [C]
    have hn₁ : 0 ≤ 2 * Cl + Cl ^ 2 := by positivity
    have hn₂ : 0 ≤ K ^ 2 * Cg ^ 2 := by positivity
    linarith only [hbl, hn₁, hn₂, sq_nonneg Cd]
  · exact_mod_cast hscale'
  · exact hnorm.trans (div_le_div_of_nonneg_right (by
      dsimp [C]; nlinarith only [hD, sq_nonneg Cd, sq_nonneg (K * Cg)]) (by linarith))
  · exact herr.trans (div_le_div_of_nonneg_right (by
      dsimp [C]; nlinarith only [hD, hCl, sq_nonneg Cl, sq_nonneg (K * Cg)]) (by linarith))
  · exact henergy.trans (div_le_div_of_nonneg_right (by
      dsimp [C]; nlinarith only [hD, hCl, sq_nonneg Cl, sq_nonneg Cd]) (by linarith))

end SigmaModel
