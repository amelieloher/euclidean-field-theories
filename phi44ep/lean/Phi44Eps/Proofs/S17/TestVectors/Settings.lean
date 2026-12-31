module

public import Phi44Eps.Defs.S17.Definitions

/-!
# From the constants of Section 16 to those of Section 17

Five statements with constants of Section 16 imply a statement of Section 17 (`forJunctionSettings_of`; paper `paper/phi44eps.tex`, table of line 6825). The constant of the result is chosen before `k` and `Λ`. Since
`ḡ = Λ^{-k²}` is small for large `k` and `Λ`, the bound `ḡ ≤ ḡ₀` of Section 16 holds, and the threshold of `R_*` depends on neither `k` nor `Λ`.
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.TestVector

theorem forJunctionSettings_of {P₁ P₂ P₃ P₄ P₅ : (c₁ C : ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop} {Q : ℝ → JunctionConstants → ObsModel → ℝ → Prop} (h₁ : ForObsSettings P₁)
    (h₂ : ForObsSettings P₂) (h₃ : ForObsSettings P₃) (h₄ : ForObsSettings P₄) (h₅ : ForObsSettings P₅)
    (h : ∀ c₁ C₁ C₂ C₃ C₄ C₅ : ℝ, 0 < c₁ → c₁ ≤ 1 / 8 → 0 < C₁ → 0 < C₂ → 0 < C₃ → 0 < C₄ → 0 < C₅ → ∃ D : ℝ, 0 < D ∧ ∀ (J : JunctionConstants) (M : ObsModel) (Rmax : ℝ),
      M.IsAdmissible → 2 ≤ M.s₀ → 1 ≤ J.Λ → P₁ c₁ C₁ M J.gbar Rmax → P₂ c₁ C₂ M J.gbar Rmax → P₃ c₁ C₃ M J.gbar Rmax → P₄ c₁ C₄ M J.gbar Rmax → P₅ c₁ C₅ M J.gbar Rmax → Q D J M Rmax)
    (K : GoodTorusConstants) : ∃ D : ℝ, 0 < D ∧ ForJunctionSettings K (Q D) := by
  obtain ⟨c₁, ⟨C₁, hC₁, g₁, hg₁, H₁⟩, ⟨C₂, hC₂, g₂, hg₂, H₂⟩, ⟨C₃, hC₃, g₃, hg₃, H₃⟩, ⟨C₄, hC₄, g₄, hg₄, H₄⟩, ⟨C₅, hC₅, g₅, hg₅, H₅⟩, hc, hc'⟩ :=
    ((h₁ K).and ((h₂ K).and ((h₃ K).and ((h₄ K).and ((h₅ K).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))))))).exists
  obtain ⟨D, hD, hQ⟩ := h c₁ C₁ C₂ C₃ C₄ C₅ hc hc'.le hC₁ hC₂ hC₃ hC₄ hC₅
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (H₁.and (H₂.and (H₃.and (H₄.and (H₅.and (eventually_ge_atTop (2 : ℝ)))))))
  have hg : 0 < min g₁ (min g₂ (min g₃ (min g₄ g₅))) := by positivity
  have hsmall := forJunctionConstants_small hg
  unfold ForJunctionConstants at hsmall
  refine ⟨D, hD, r₀, ?_⟩
  filter_upwards [hsmall] with k hk
  filter_upwards [hk, eventually_ge_atTop (1 : ℝ)] with Λ hΛ hΛ1 Rs hRs
  obtain ⟨⟨e₁, he₁, H₁⟩, ⟨e₂, he₂, H₂⟩, ⟨e₃, he₃, H₃⟩, ⟨e₄, he₄, H₄⟩, ⟨e₅, he₅, H₅⟩, hRs2⟩ := hr₀ Rs hRs
  refine ⟨min (1 / 5) (min e₁ (min e₂ (min e₃ (min e₄ e₅)))), by positivity, fun M Rm hM => ?_⟩
  have hs (e : ℝ) (he : min (1 / 5) (min e₁ (min e₂ (min e₃ (min e₄ e₅)))) ≤ e) : ObsSetting K Rs e (JunctionConstants.gbar ⟨k, Λ, M.s₀⟩) Rm M :=
    ⟨hM.ε_pos, hM.ε_le.trans he, hM.good, hM.Rstar_le, hM.gbar_pos, hM.coupling_le, hM.lt_Rmax⟩
  have hgb : JunctionConstants.gbar ⟨k, Λ, M.s₀⟩ ≤ min g₁ (min g₂ (min g₃ (min g₄ g₅))) := by
    obtain ⟨s₀, H⟩ := hΛ.exists
    exact H.1.2
  simp only [le_min_iff] at hgb
  exact hQ ⟨k, Λ, M.s₀⟩ M Rm (hM.isAdmissible (min_le_left _ _) (by linarith)) (hRs2.trans hM.Rstar_le) hΛ1 (H₁ M _ Rm hgb.1 (hs _ (by simp))) (H₂ M _ Rm hgb.2.1 (hs _ (by simp)))
    (H₃ M _ Rm hgb.2.2.1 (hs _ (by simp))) (H₄ M _ Rm hgb.2.2.2.1 (hs _ (by simp))) (H₅ M _ Rm hgb.2.2.2.2 (hs _ (by simp)))

end Phi44Eps.Proofs.TestVector
