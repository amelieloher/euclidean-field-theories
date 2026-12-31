module

public import Phi44Eps.Statements.S17.Induction
import Phi44Eps.Proofs.S16.Cost.Start
import Phi44Eps.Proofs.S16.Cost.Growth
import Phi44Eps.Proofs.S16.Cost.InvMobility
import Phi44Eps.Proofs.S16.SmoothGradient.ZeroWave

/-! Combining the absolute constants in the estimates preceding the junction. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Induction

/-- Transfer a bound from the observation setting to the junction setting. -/
theorem obs_to_junction {K : GoodTorusConstants} {P : ObsModel → ℝ → ℝ → Prop} {g₀ : ℝ} (hg : 0 < g₀)
    (H : ∀ᶠ Rstar in atTop, ∃ εstar : ℝ, 0 < εstar ∧ ∀ (M : ObsModel) (gbar Rmax : ℝ),
      gbar ≤ g₀ → ObsSetting K Rstar εstar gbar Rmax M → P M gbar Rmax) :
    ForJunctionSettings K fun J M Rmax => M.IsAdmissible ∧ 0 ≤ J.gbar ∧ P M J.gbar Rmax := by
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 H
  refine ⟨max 1 r₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  filter_upwards [eventually_ge_atTop (max 1 g₀⁻¹)] with Λ hΛ Rs hRs
  have hΛ₁ : 1 ≤ Λ := (le_max_left _ _).trans hΛ
  have hg' : Λ ^ (-(k ^ 2)) ≤ g₀ := by
    calc Λ ^ (-(k ^ 2)) ≤ Λ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ₁ (by nlinarith)
      _ = Λ⁻¹ := Real.rpow_neg_one _
      _ ≤ g₀ := inv_le_of_inv_le₀ hg ((le_max_right _ _).trans hΛ)
  obtain ⟨ε, hε, h⟩ := hr₀ Rs ((le_max_right _ _).trans hRs)
  refine ⟨min ε (1 / 5), lt_min hε (by norm_num), fun M Rm hM => ⟨?_, hM.gbar_pos.le, ?_⟩⟩
  · exact hM.isAdmissible (min_le_right _ _) (by linarith [le_max_left (1 : ℝ) r₀])
  · exact h M _ Rm hg' { hM with ε_le := hM.ε_le.trans (min_le_left _ _) }

/-- Common absolute constant for the start, growth, inverse mobility and variance bounds. -/
theorem cost_settings (K : GoodTorusConstants) : ∃ D : ℝ, 2 ≤ D ∧ ForJunctionSettings K fun J M Rmax =>
    M.IsAdmissible ∧ M.cost (4 * M.s₀) ≤ .ofReal D ∧
    (∀ r R : ℝ, 4 * M.s₀ ≤ r → r ≤ R → R ≤ Rmax →
      M.cost R ≤ .ofReal (D * (R / r) ^ (D * J.gbar)) * M.cost r ∧ M.cost r < ⊤) ∧
    (∀ r T l : ℝ, 4 * M.s₀ ≤ r → r ≤ T → T ≤ Rmax → 0 < l → D * l ≤ r →
      0 < M.rateAt (.ofReal T) l ∧ M.length (.ofReal T) (M.rateAt (.ofReal T) l) = l ∧
      .ofReal (M.invMobAt (.ofReal T) l) ≤ .ofReal D * M.cost r) ∧
    (∀ R : ℝ, 4 * M.s₀ ≤ R → R ≤ Rmax → Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal R) 0] ≤ D * R ^ M.α) := by
  have h : ∀ᶠ c₁ in 𝓝[>] (0 : ℝ),
      (∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ᶠ Rstar in atTop, ∃ εstar : ℝ, 0 < εstar ∧
        ∀ (M : ObsModel) (gbar Rmax : ℝ), gbar ≤ g₀ → ObsSetting K Rstar εstar gbar Rmax M →
          M.cost (4 * M.s₀) ≤ .ofReal C) := by
    filter_upwards [costStart K] with c₁ ⟨C, hC, g₀, hg₀, H⟩
    refine ⟨C, hC, g₀, hg₀, ?_⟩
    filter_upwards [H] with Rs ⟨ε, hε, H⟩
    exact ⟨ε, hε, fun M gb Rm hg hM => (H M gb Rm hg hM).2⟩
  have he := h.and ((costGrowth K).and ((invMobilityLeCost K).and (zeroWaveVariance.2 K)))
  obtain ⟨_, ⟨Cs, hCs, gs, hgs, Hs⟩, ⟨Cg, hCg, gg, hgg, Hg⟩, ⟨Ca, hCa, ga, hga, Ha⟩, ⟨Cv, hCv, gv, hgv, Hv⟩⟩ := he.exists
  let D := max 2 (max Cs (max Cg (max Ca Cv)))
  have hD : 2 ≤ D := le_max_left _ _
  have hDs : Cs ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDg : Cg ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDa : Ca ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hDv : Cv ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨D, hD, ?_⟩
  have hs := obs_to_junction hgs Hs
  have hg := obs_to_junction hgg Hg
  have ha := obs_to_junction hga Ha
  have hv := obs_to_junction hgv Hv
  refine (hs.and (hg.and (ha.and hv))).mono fun J M Rm ⟨⟨hM, hgb, hs⟩, ⟨_, _, hg⟩, ⟨_, _, ha⟩, ⟨_, _, hv⟩⟩ => ?_
  refine ⟨hM, hs.trans (ENNReal.ofReal_le_ofReal hDs), ?_, ?_, ?_⟩
  · intro r R hr hrR hR
    obtain ⟨_, h, hf⟩ := hg r R hr hrR hR
    have hr' : 0 < r := by linarith [hM.s₀_pos]
    have hpow : (R / r) ^ (Cg * J.gbar) ≤ (R / r) ^ (D * J.gbar) :=
      Real.rpow_le_rpow_of_exponent_le ((one_le_div hr').2 hrR) (mul_le_mul_of_nonneg_right hDg hgb)
    refine ⟨h.trans ?_, hf⟩
    gcongr
    exact Real.rpow_nonneg (div_nonneg (hr'.le.trans hrR) hr'.le) _
  · intro r T l hr hrT hT hl hDl
    obtain ⟨h₁, h₂, h₃⟩ := ha r T l hr hrT hT hl ((mul_le_mul_of_nonneg_right hDa hl.le).trans hDl)
    exact ⟨h₁, h₂, h₃.trans (by gcongr)⟩
  · intro R hr hR
    have hR' : 0 < R := by linarith [hM.s₀_pos]
    exact (hv R hr hR).2.trans (mul_le_mul_of_nonneg_right hDv (Real.rpow_nonneg hR'.le _))

end Phi44Eps.Proofs.Induction
