module

public import Phi44Eps.Statements.S17.Induction
public import Phi44Eps.Statements.S18A.BlockStatements
import Phi44Eps.Proofs.S16.Cost.Growth
import Phi44Eps.Proofs.S16.Slopes.Bijection

/-!
# The cost grows slowly, on tori (e.exist.slow, paper `paper/phi44eps.tex`, line 7829)

`costComparison_of`: for `4s₀ ≤ r ≤ R` on a torus that is good up to `CR`, `c N_r ≤ N_R ≤ C (R/r)^{C₀ḡ} N_r` and `c ≤ N_r < ∞`. The upper bound is Proposition 16.8(ii). For the lower bounds Theorem 17.9 is
used with the cutoff `T = R_max`, where the function `ā_T` is nondecreasing with values at least `1`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace CostCompare

/-- `ḡ = Λ^{-k²}` is as small as one likes, for large `k` and then large `Λ`. -/
theorem eventually_gbar_le {η : ℝ} (hη : 0 < η) : ∀ᶠ k : ℝ in atTop, ∀ᶠ Λ : ℝ in atTop, ∀ s₀ : ℝ, JunctionConstants.gbar ⟨k, Λ, s₀⟩ ≤ η :=
  Eventually.mono (forJunctionConstants_small hη) fun _ h => h.mono fun _ h => by
    obtain ⟨_, h⟩ := h.exists
    exact fun _ => h.1.2

/-- The inverse mobility `ā_T` is nondecreasing on the lengths of `E_T`, with values at least `1` (line 6278). -/
theorem invMobAt_bounds {M : ObsModel} (hM : M.IsAdmissible) {T : ℝ} (hT : 4 * M.s₀ ≤ T) {r R : ℝ} (hr : M.IsLength (.ofReal T) r) (hR : M.IsLength (.ofReal T) R) (h : r ≤ R) :
    1 ≤ M.invMobAt (.ofReal T) r ∧ M.invMobAt (.ofReal T) r ≤ M.invMobAt (.ofReal T) R := by
  obtain ⟨hb, -, -, -, hmono, hone, -⟩ := lengthBijection M hM (.ofReal T) (ENNReal.ofReal_le_ofReal hT)
  obtain ⟨-, κ, hκ, rfl⟩ := hr
  obtain ⟨-, κ', hκ', rfl⟩ := hR
  exact ⟨hone _ (hb.mapsTo hκ), hmono (hb.mapsTo hκ) (hb.mapsTo hκ') h⟩

end CostCompare

open CostCompare

/-- **The cost grows slowly** (e.exist.slow, line 7829), from Theorem 17.9. -/
theorem costComparison_of (h : Phi44Eps.CostInverseMobility.Stmt) : Phi44Eps.CostComparison.Stmt := by
  intro K
  obtain ⟨c₁, C₁, hC₁, g₀, hg₀, hgrow⟩ := (costGrowth K).exists
  obtain ⟨C₂, hC₂, r₂, hind⟩ := h K
  obtain ⟨r₁, hgrow⟩ := eventually_atTop.1 hgrow
  refine ⟨C₁, hC₁, ?_⟩
  filter_upwards [hind, eventually_gbar_le hg₀] with k h1 h2
  filter_upwards [h1, h2] with Λ hind hgb
  have hS : 0 < Real.exp (Λ / 2) := Real.exp_pos _
  obtain ⟨C, hC⟩ : ∃ C, C = max (max 1 C₁) (max C₂ (Real.exp (Λ / 2) * C₂)) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hC ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hCC₁ : C₁ ≤ C := hC ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hCC₂ : C₂ ≤ C := hC ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hCS : Real.exp (Λ / 2) * C₂ ≤ C := hC ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 < C := one_pos.trans_le hC1
  refine ⟨C, hC0, max 1 (max r₁ r₂), fun Rs hRs => ?_⟩
  simp only [max_le_iff] at hRs
  obtain ⟨ε₁, hε₁, hgrow⟩ := hgrow Rs hRs.2.1
  obtain ⟨ε₂, hε₂, hind⟩ := hind Rs hRs.2.2
  refine ⟨min (1 / 5) (min ε₁ ε₂), by positivity, fun M Rmax hM r R hr hrR hR => ?_⟩
  have hadm := hM.isAdmissible (min_le_left _ _) (by linarith)
  have h0 := hadm.s₀_pos
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hRm : R ≤ Rmax := (le_mul_of_one_le_left hR0.le hC1).trans hR
  have hC₂R : C₂ * R ≤ Rmax := (mul_le_mul_of_nonneg_right hCC₂ hR0.le).trans hR
  have hC₂r : C₂ * r ≤ Rmax := (mul_le_mul_of_nonneg_left hrR hC₂.le).trans hC₂R
  obtain ⟨-, hup, hfin⟩ := hgrow M _ Rmax (hgb M.s₀) { hM with ε_le := hM.ε_le.trans ((min_le_right _ _).trans (min_le_left _ _)) } r R hr hrR hRm
  have hind := hind M Rmax { hM with ε_le := hM.ε_le.trans ((min_le_right _ _).trans (min_le_right _ _)) }
  obtain ⟨hLr, hr1, hr2⟩ := (hind r Rmax hr (hrR.trans hRm) le_rfl).2 hC₂r
  obtain ⟨hLR, -, hR2⟩ := (hind R Rmax (hr.trans hrR) hRm le_rfl).2 hC₂R
  obtain ⟨hone, hmono⟩ := invMobAt_bounds hadm hM.lt_Rmax.le hLr hLR hrR
  refine ⟨?_, hup.trans ?_, ?_, hfin⟩
  · calc M.cost r ≤ .ofReal (Real.exp (Λ / 2) * M.invMobAt (.ofReal Rmax) r) := hr1
      _ ≤ .ofReal (Real.exp (Λ / 2)) * .ofReal (M.invMobAt (.ofReal Rmax) R) := by
        rw [← ENNReal.ofReal_mul hS.le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmono hS.le)
      _ ≤ .ofReal (Real.exp (Λ / 2)) * (.ofReal C₂ * M.cost R) := by gcongr
      _ = .ofReal (Real.exp (Λ / 2) * C₂) * M.cost R := by rw [ENNReal.ofReal_mul hS.le, mul_assoc]
      _ ≤ .ofReal C * M.cost R := by gcongr
  · have : 0 ≤ (R / r) ^ (C₁ * JunctionConstants.gbar ⟨k, Λ, M.s₀⟩) := Real.rpow_nonneg (div_nonneg hR0.le hr0.le) _
    gcongr
  · have h1 : 1 ≤ ENNReal.ofReal C * M.cost r :=
      calc (1 : ℝ≥0∞) = .ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ .ofReal (M.invMobAt (.ofReal Rmax) r) := ENNReal.ofReal_le_ofReal hone
        _ ≤ .ofReal C₂ * M.cost r := hr2
        _ ≤ .ofReal C * M.cost r := by gcongr
    rw [ENNReal.ofReal_inv_of_pos hC0]
    exact ENNReal.inv_le_iff_le_mul (fun _ => (ENNReal.ofReal_pos.2 hC0).ne') (fun h => absurd h ENNReal.ofReal_ne_top) |>.2 h1

end Phi44Eps.Proofs
