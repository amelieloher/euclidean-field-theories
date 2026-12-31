module

public import Phi44Eps.Defs.S16.Setting

/-!
# The constants of Section 16

Two statements with constants of Section 16 imply a third one, whose constant may depend on `c₁` and on the two given constants (`forObsSettings_of`). The model is admissible, and `s₀ ≥ 2` since `R_*` is
large (paper `paper/phi44eps.tex`, lines 5975–5985).
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.MobilityBounds

theorem forObsSettings_of {P P' Q : (c₁ C : ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop} (hP : ForObsSettings P) (hP' : ForObsSettings P')
    (h : ∀ c₁ C C' : ℝ, 0 < c₁ → c₁ ≤ 1 / 8 → 0 < C → 0 < C' → ∃ D : ℝ, 0 < D ∧ ∀ (M : ObsModel) (gbar Rmax : ℝ), M.IsAdmissible → 2 ≤ M.s₀ → 4 * M.s₀ < Rmax →
      P c₁ C M gbar Rmax → P' c₁ C' M gbar Rmax → Q c₁ D M gbar Rmax) : ForObsSettings Q := fun K => by
  filter_upwards [hP K, hP' K, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with c₁ ⟨C, hC, g₀, hg₀, H⟩ ⟨C', hC', g₀', hg₀', H'⟩ hc₁
  obtain ⟨D, hD, hQ⟩ := h c₁ C C' hc₁.1 hc₁.2.le hC hC'
  refine ⟨D, hD, min g₀ g₀', lt_min hg₀ hg₀', ?_⟩
  filter_upwards [H, H', eventually_ge_atTop 2] with Rs ⟨ε₀, hε₀, H⟩ ⟨ε₀', hε₀', H'⟩ hRs
  refine ⟨min (min ε₀ ε₀') (1 / 5), lt_min (lt_min hε₀ hε₀') (by norm_num), fun M gb Rm h1 h2 => ?_⟩
  have h3 (e : ℝ) (he : min (min ε₀ ε₀') (1 / 5) ≤ e) : ObsSetting K Rs e gb Rm M :=
    ⟨h2.ε_pos, h2.ε_le.trans he, h2.good, h2.Rstar_le, h2.gbar_pos, h2.coupling_le, h2.lt_Rmax⟩
  exact hQ M gb Rm (h2.isAdmissible (min_le_right _ _) (by linarith)) (hRs.trans h2.Rstar_le) h2.lt_Rmax
    (H M gb Rm (h1.trans (min_le_left _ _)) (h3 _ ((min_le_left _ _).trans (min_le_left _ _))))
    (H' M gb Rm (h1.trans (min_le_right _ _)) (h3 _ ((min_le_left _ _).trans (min_le_right _ _))))

end Phi44Eps.Proofs.MobilityBounds
