module

public import Phi44Eps.Statements.S17.Induction
public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.S15.GoodTori.Main
import Phi44Eps.Proofs.S16.Cost.Start
import Phi44Eps.Proofs.S18A.CostComparison.Torus

/-!
# The critical cost grows slowly (e.exist.slow, paper `paper/phi44eps.tex`, line 7829)

`criticalCostComparison_of`: the bounds of `costComparison_of` hold for the critical costs. Close to criticality the torus is good up to any given length (Theorem 15.3), so the bounds on tori pass to the iterated
limsup. That the critical cost is finite needs a bound that is uniform in the torus: `N_{4s₀} ≤ C` (Proposition 16.8(i)) and the growth from `4s₀` to `r`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace CostCompare

/-- An inequality between costs that holds close to criticality holds for the critical costs. -/
theorem criticalCost_le_mul {ε : ℝ} {g : ℝ≥0∞} {s₀ r R : ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : CloseToCriticality ε g fun lam n => (ObsModel.mk ε g lam n s₀).cost r ≤ c * (ObsModel.mk ε g lam n s₀).cost R) :
    criticalCost ε g s₀ r ≤ c * criticalCost ε g s₀ R := by
  have h : ∀ᶠ lam in 𝓝[>] criticalMass ε g, ∀ᶠ n : ℕ+ in atTop, (ObsModel.mk ε g lam n s₀).cost r ≤ c * (ObsModel.mk ε g lam n s₀).cost R := h
  rw [criticalCost, criticalCost, ← ENNReal.limsup_const_mul_of_ne_top hc]
  refine limsup_le_limsup (h.mono fun lam h => ?_)
  rw [← ENNReal.limsup_const_mul_of_ne_top hc]
  exact limsup_le_limsup h

/-- An upper bound for the cost close to criticality bounds the critical cost. -/
theorem criticalCost_le {ε : ℝ} {g : ℝ≥0∞} {s₀ r : ℝ} {c : ℝ≥0∞} (h : CloseToCriticality ε g fun lam n => (ObsModel.mk ε g lam n s₀).cost r ≤ c) : criticalCost ε g s₀ r ≤ c := by
  have h : ∀ᶠ lam in 𝓝[>] criticalMass ε g, ∀ᶠ n : ℕ+ in atTop, (ObsModel.mk ε g lam n s₀).cost r ≤ c := h
  exact limsup_le_of_le (h := h.mono fun lam h => limsup_le_of_le (h := h))

/-- A lower bound for the cost close to criticality is one for the critical cost. -/
theorem le_criticalCost {ε : ℝ} {g : ℝ≥0∞} {s₀ r : ℝ} {c : ℝ≥0∞} (h : CloseToCriticality ε g fun lam n => c ≤ (ObsModel.mk ε g lam n s₀).cost r) : c ≤ criticalCost ε g s₀ r := by
  have h : ∀ᶠ lam in 𝓝[>] criticalMass ε g, ∀ᶠ n : ℕ+ in atTop, c ≤ (ObsModel.mk ε g lam n s₀).cost r := h
  exact le_limsup_of_frequently_le (h.mono fun lam h => le_limsup_of_frequently_le h.frequently).frequently

end CostCompare

open CostCompare

/-- **The critical cost grows slowly** (e.exist.slow, line 7829), from Theorem 17.9. -/
theorem criticalCostComparison_of (h : Phi44Eps.CostInverseMobility.Stmt) : Phi44Eps.CriticalCostComparison.Stmt := by
  intro q hq
  obtain ⟨Cw, K, hgood⟩ := goodToriExist.exists
  obtain ⟨δ, hgood⟩ := Eventually.exists hgood
  obtain ⟨gw, hgood⟩ := hgood.exists
  obtain ⟨r₁, hgood⟩ := eventually_atTop.1 hgood
  obtain ⟨c₁, C₁, hC₁, g₀, hg₀, hstart⟩ := (costStart K).exists
  obtain ⟨r₂, hstart⟩ := eventually_atTop.1 hstart
  obtain ⟨C₀, hC₀, hcomp⟩ := costComparison_of h K
  have hη : 0 < min g₀ (q / C₀) := lt_min hg₀ (div_pos hq hC₀)
  obtain ⟨k, h1, h2, h3⟩ := (Eventually.and hcomp ((eventually_gbar_le hη).and (forJunctionConstants_small one_pos))).exists
  obtain ⟨Λ, ⟨C, hC, r₃, hcomp⟩, hgb, h3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨_, ⟨hgpos, -⟩, -⟩ := h3.exists
  obtain ⟨gb, hgbdef⟩ : ∃ gb, gb = JunctionConstants.gbar ⟨k, Λ, 0⟩ := ⟨_, rfl⟩
  have hgb' (s : ℝ) : JunctionConstants.gbar ⟨k, Λ, s⟩ = gb := hgbdef ▸ rfl
  simp only [hgb'] at hgb hgpos hcomp
  have hgb0 := hgb 0
  have hexp : C₀ * gb ≤ q := by
    have := (le_div_iff₀ hC₀).1 (hgb0.trans (min_le_right _ _))
    linarith
  refine ⟨gb, hgpos, max 1 (max r₁ (max r₂ r₃)), fun _ => C, by positivity, fun _ => hC, fun Rs hRs => ?_⟩
  simp only [max_le_iff] at hRs
  obtain ⟨ε₁, hε₁, hgood⟩ := hgood Rs hRs.2.1
  obtain ⟨ε₂, hε₂, hstart⟩ := hstart Rs hRs.2.2.1
  obtain ⟨ε₃, hε₃, hcomp⟩ := hcomp Rs hRs.2.2.2
  refine ⟨min (ε₁ / 2) (min ε₂ ε₃), by positivity, fun ε hε hεle g s₀ hg hS => ?_⟩
  simp only [le_min_iff] at hεle
  have hs₀ : 1 ≤ s₀ := hRs.1.trans hS.Rstar_le
  -- the setting close to criticality, up to any length
  have hset (Rmax : ℝ) (hRm : 4 * s₀ < Rmax) : CloseToCriticality ε g fun lam n =>
      ∀ e : ℝ, ε ≤ e → ObsSetting K Rs e gb Rmax (ObsModel.mk ε g lam n s₀) :=
    (hgood ε hε (by linarith) g hg Rmax (by linarith [hS.Rstar_le])).mono fun lam n hn e he => ⟨hε, he, hn, hS.Rstar_le, hgpos, hS.coupling_le, hRm⟩
  -- the bounds on tori
  have hmain (r R : ℝ) (hr : 4 * s₀ ≤ r) (hrR : r ≤ R) : CloseToCriticality ε g fun lam n =>
      let M := ObsModel.mk ε g lam n s₀
      (M.cost r ≤ .ofReal C * M.cost R ∧ M.cost R ≤ .ofReal (C * (R / r) ^ q) * M.cost r ∧ .ofReal C⁻¹ ≤ M.cost r) ∧ M.cost (4 * s₀) ≤ .ofReal C₁ := by
    have hr0 : 0 < r := by linarith
    refine (hset (C * R + 5 * s₀) (by nlinarith [mul_pos hC (hr0.trans_le hrR)])).mono fun lam n hn => ?_
    obtain ⟨a1, a2, a3, -⟩ := hcomp _ _ (hn ε₃ hεle.2.2) r R hr hrR (by linarith)
    refine ⟨⟨a1, a2.trans ?_, a3⟩, (hstart _ _ _ (hgb0.trans (min_le_left _ _)) (hn ε₂ hεle.2.1)).2⟩
    have : 1 ≤ R / r := (one_le_div hr0).2 hrR
    gcongr
  intro r R hr hrR
  have hrR' := hmain r R hr hrR
  refine ⟨criticalCost_le_mul ENNReal.ofReal_ne_top (hrR'.mono fun _ _ h => h.1.1), criticalCost_le_mul ENNReal.ofReal_ne_top (hrR'.mono fun _ _ h => h.1.2.1),
    le_criticalCost (hrR'.mono fun _ _ h => h.1.2.2), ?_⟩
  refine (criticalCost_le (c := .ofReal (C * (r / (4 * s₀)) ^ q) * .ofReal C₁) ((hmain (4 * s₀) r le_rfl hr).mono fun lam n h => ?_)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  exact h.1.2.1.trans (mul_le_mul_right h.2 _)

end Phi44Eps.Proofs
