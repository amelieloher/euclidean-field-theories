module

public import SigmaModel.Statements.Moves.Transport
public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# CompactChartMeanMargin (P2:L1714, L1724, L1798)

On the chart of all short chords every block mean is longer than `3/4`. Two sites of one
block are joined by a path of at most `2L` bonds (block paths, P2:L1162–1164), so the block
mean is within `2Lτ₀` of the spin at any site of the block. The choice `τ₀ = 1/(10L)` does
not depend on the grid, the dimension or the bump.
-/

public section

namespace SigmaModel

open Compact CompactMargins

theorem CompactChartMeanMargin.proof : CompactChartMeanMargin.Stmt := by
  intro φ hφ L hL
  have hLr : (10 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  refine ⟨1 / (10 * L), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  intro g hg hgL n _ q hq Y
  obtain ⟨f, hf, -⟩ := block_cross g hg (Y, 0)
  change g.index f.1 = Y at hf
  have hchord : ∀ e, chord q e ≤ 1 / (10 * (L : ℝ)) := fun e => (hq e).le
  have hnear : ‖g.mean φ q Y - (q f.1 : Amb n)‖ ≤ 2 * (L : ℝ) * (1 / (10 * L)) := by
    apply mean_sub_le hg (by omega) hφ
    intro x hx
    have hd : siteDist x f.1 ≤ 2 * L := hgL ▸ block_diameter g hg (hx.trans hf.symm)
    calc
      _ ≤ (siteDist x f.1 : ℝ) * (1 / (10 * L)) := chord_path q hchord x f.1
      _ ≤ _ := by gcongr; exact_mod_cast hd
  have h15 : 2 * (L : ℝ) * (1 / (10 * L)) = 1 / 5 := by
    field_simp
    norm_num
  have hn : ‖(q f.1 : Amb n)‖ = 1 := by simp
  have htri := norm_sub_norm_le (q f.1 : Amb n) (g.mean φ q Y)
  rw [norm_sub_rev] at htri
  linarith

end SigmaModel
