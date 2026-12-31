module

public import Phi44Eps.Defs.S16.Setting

/-!
# The constants for the cost

Three statements with constants of Section 16 imply a fourth one (`costSettings_of`). Its constant depends on `K`, `c₁` and the given constants, and after it one may still choose an upper bound for `ḡ`, as in
Proposition 16.8 (paper `paper/phi44eps.tex`, line 6486: "Let `ḡ` be smaller than an absolute constant"). The model is admissible, and `s₀ ≥ R_* ≥ 2`. A statement with moments gives one with a fixed exponent
(`forObsSettings_moment`).
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.CostBounds

theorem costSettings_of {P₁ P₂ P₃ Q : (c₁ C : ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop} (h₁ : ForObsSettings P₁) (h₂ : ForObsSettings P₂) (h₃ : ForObsSettings P₃)
    (h : ∀ (K : GoodTorusConstants) (c₁ C₁ C₂ C₃ : ℝ), 0 < c₁ → c₁ ≤ 1 / 8 → 0 < C₁ → 0 < C₂ → 0 < C₃ → ∃ D : ℝ, 0 < D ∧ ∃ g₀ : ℝ, 0 < g₀ ∧
      ∀ (M : ObsModel) (gbar Rmax Rstar εstar : ℝ), M.IsAdmissible → 2 ≤ Rstar → gbar ≤ g₀ → ObsSetting K Rstar εstar gbar Rmax M →
        P₁ c₁ C₁ M gbar Rmax → P₂ c₁ C₂ M gbar Rmax → P₃ c₁ C₃ M gbar Rmax → Q c₁ D M gbar Rmax) : ForObsSettings Q := fun K => by
  filter_upwards [h₁ K, h₂ K, h₃ K, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with c₁ ⟨C₁, hC₁, g₁, hg₁, H₁⟩ ⟨C₂, hC₂, g₂, hg₂, H₂⟩ ⟨C₃, hC₃, g₃, hg₃, H₃⟩ hc₁
  obtain ⟨D, hD, g₀, hg₀, hQ⟩ := h K c₁ C₁ C₂ C₃ hc₁.1 hc₁.2.le hC₁ hC₂ hC₃
  refine ⟨D, hD, min g₀ (min g₁ (min g₂ g₃)), by positivity, ?_⟩
  filter_upwards [H₁, H₂, H₃, eventually_ge_atTop 2] with Rs ⟨ε₁, hε₁, H₁⟩ ⟨ε₂, hε₂, H₂⟩ ⟨ε₃, hε₃, H₃⟩ hRs
  refine ⟨min (1 / 5) (min ε₁ (min ε₂ ε₃)), by positivity, fun M gb Rm hg hM => ?_⟩
  simp only [le_min_iff] at hg
  have hs (e : ℝ) (he : min (1 / 5) (min ε₁ (min ε₂ ε₃)) ≤ e) : ObsSetting K Rs e gb Rm M :=
    ⟨hM.ε_pos, hM.ε_le.trans he, hM.good, hM.Rstar_le, hM.gbar_pos, hM.coupling_le, hM.lt_Rmax⟩
  exact hQ M gb Rm Rs _ (hM.isAdmissible (min_le_left _ _) (by linarith)) hRs hg.1 hM (H₁ M gb Rm hg.2.1 (hs _ (by simp))) (H₂ M gb Rm hg.2.2.1 (hs _ (by simp)))
    (H₃ M gb Rm hg.2.2.2 (hs _ (by simp)))

theorem forObsSettings_moment {P : (c₁ : ℝ) → (C : ℝ → ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop} {Q : (c₁ C : ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop} (h : ForObsSettingsMoments P)
    (m : ℝ) (hPQ : ∀ c₁ C M gbar Rmax, P c₁ C M gbar Rmax → Q c₁ (C m) M gbar Rmax) : ForObsSettings Q := fun K => by
  filter_upwards [h K] with c₁ ⟨C, hC, g₀, hg₀, H⟩
  refine ⟨C m, hC m, g₀, hg₀, ?_⟩
  filter_upwards [H] with Rs ⟨ε₀, hε₀, H⟩
  exact ⟨ε₀, hε₀, fun M gb Rm h1 h2 => hPQ _ _ _ _ _ (H M gb Rm h1 h2)⟩

end Phi44Eps.Proofs.CostBounds
