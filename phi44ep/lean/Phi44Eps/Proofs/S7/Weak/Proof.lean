module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S7.Bounds.Proof
import Phi44Eps.Proofs.S7.Coupling.Bounds
import Phi44Eps.Proofs.S7.Coupling.Identity
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Start.Proof
import Phi44Eps.Proofs.S7.Weak.Exit
import Phi44Eps.Proofs.S7.Weak.Strip

/-!
# Theorem 7.8: The weak region is left only through `y_R`

Paper `paper/phi44eps.tex`, line 2053 (`t.weak`), proof at lines 2234–2280. The names of the constants are those of the paper. Two changes of the constants: `C_w` is any number that is at least the constant of
Lemma 7.11 at `r₀`, and `r₁` any length that is at least the one of the paper; `θ₁` contains `200 C₁` in place of `100 C₁`, since `ρ_R` and `σ_R` are bounded separately.
-/

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace WeakRegion

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The bounds of Proposition 7.7 with one positive constant, as in (e.flow.drift), line 2245. -/
private theorem exists_drift (Cw : ℝ) : ∃ r₂ ≥ (1 : ℝ), ∃ c₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ θ Rstar : ℝ, 0 < θ →
    ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → r₂ ≤ R → IsWeak ⟨Cw, 1 / 10, θ, Rstar⟩ ε g lam R →
      0 < runningCoupling ε g lam R ∧ c₁ ≤ runningBeta ε g lam R ∧ massLoop ε g lam R ≤ C₁ * runningCoupling ε g lam R ∧
      couplingLoop ε g lam R ≤ C₁ * runningCoupling ε g lam R ∧ couplingError ε g lam R ≤ C₁ * runningCoupling ε g lam R ^ 3 := by
  obtain ⟨r₂, hr₂, c₁, hc₁, C, h⟩ := couplingEquationBounds Cw
  refine ⟨r₂, hr₂, c₁, hc₁, |C| + 1, by positivity, fun θ Rstar hθ ε g lam R hp hR hw => ?_⟩
  obtain ⟨hg, hβ, -, -, hρ, -, hσ, he⟩ := h ⟨Cw, 1 / 10, θ, Rstar⟩ rfl (by norm_num) le_rfl hθ ε g lam R hp hR hw
  have hC : C ≤ |C| + 1 := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨hg, hβ, hρ.trans (mul_le_mul_of_nonneg_right hC hg.le), hσ.trans (mul_le_mul_of_nonneg_right hC hg.le),
    (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hg.le 3)))⟩

/-- The sign in Step 2, line 2269: at `g_R = g_w` the right side of the equation of the coupling is negative. -/
private theorem drift_neg {γ β e c₁ C₁ : ℝ} (hγ : 0 < γ) (hβ : c₁ ≤ β) (he : e ≤ C₁ * γ ^ 3) (hε : ε < c₁ * γ / 2) (hc : C₁ * γ ≤ c₁ / 4) (hc₁ : 0 < c₁) :
    ε * γ - β * γ ^ 2 + e < 0 := by
  have h1 : ε * γ < c₁ * γ / 2 * γ := mul_lt_mul_of_pos_right hε hγ
  have h2 : c₁ * γ ^ 2 ≤ β * γ ^ 2 := mul_le_mul_of_nonneg_right hβ (by positivity)
  have h3 : C₁ * γ * γ ^ 2 ≤ c₁ / 4 * γ ^ 2 := mul_le_mul_of_nonneg_right hc (by positivity)
  have h4 : 0 < c₁ * γ ^ 2 := by positivity
  linarith only [h1, h2, h3, h4, he]

end WeakRegion

open WeakRegion

/-- **Theorem 7.8** (`t.weak`, line 2053), the weak region is left only through `y_R`. -/
public theorem weakRegionTheorem : Phi44Eps.WeakRegionTheorem.Stmt := by
  -- The absolute constants, lines 2237–2250.
  obtain ⟨θ₀, hθ₀, hθ₀1, hloop, hbounds⟩ := boundsByCoupling
  obtain ⟨r₀, hr₀, hsmall₀⟩ := exists_small_length hθ₀
  obtain ⟨Cw₀, Ck, Cnk, hb⟩ := hbounds r₀ hr₀
  filter_upwards [eventually_ge_atTop Cw₀] with Cw hCw
  obtain ⟨r₂, hr₂, c₁, hc₁, C₁, hC₁, hdrift⟩ := exists_drift Cw
  have hθ₁ : 0 < min θ₀ (1 / (200 * C₁)) := lt_min hθ₀ (by positivity)
  set θ₁ := min θ₀ (1 / (200 * C₁)) with hθ₁def
  have hθ₁C : C₁ * θ₁ ≤ 1 / 200 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le).trans_eq ?_
    field_simp
  obtain ⟨rθ, -, hsmall₁⟩ := exists_small_length hθ₁
  filter_upwards [eventually_ge_atTop r₀, eventually_ge_atTop r₂, eventually_ge_atTop rθ] with r₁ hr₁₀ hr₁₂ hr₁θ
  refine ⟨Ck, Cnk, 6 * Real.exp 1, fun δ hδ hδ1 => ?_⟩
  -- The numbers `g_δ`, `R_*` and `ε_*`, lines 2251–2255.
  have hgδ : 0 < min θ₁ (min (δ / C₁) (c₁ / (4 * C₁))) := lt_min hθ₁ (lt_min (by positivity) (by positivity))
  filter_upwards [Ioc_mem_nhdsGT hgδ] with gw hgw
  obtain ⟨hgw0, hgw1⟩ := hgw
  have hgwθ₁ : gw ≤ θ₁ := hgw1.trans (min_le_left _ _)
  have hgwθ₀ : gw ≤ θ₀ := hgwθ₁.trans (min_le_left _ _)
  have hgwδ : C₁ * gw ≤ δ := by
    have h1 := hgw1.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hC₁] at h1
    linarith only [h1]
  have hgwc : C₁ * gw ≤ c₁ / 4 := by
    have h1 := hgw1.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  obtain ⟨rg, -, hsmallg⟩ := exists_small_length hgw0
  filter_upwards [eventually_ge_atTop r₁, eventually_ge_atTop rg] with Rstar hRs₁ hRsg
  have hr₁1 : 1 ≤ r₁ := hr₀.trans hr₁₀
  have hRs1 : 1 ≤ Rstar := hr₁1.trans hRs₁
  have hRs₀ : r₀ ≤ Rstar := hr₁₀.trans hRs₁
  have hlog : 0 ≤ Real.log Rstar := Real.log_nonneg hRs1
  obtain ⟨c, hc, _, hstart⟩ := fixedLengthBounds Rstar hRs1 1 le_rfl
  refine ⟨hRs₁, c, hc, min (1 / 10) (min (1 / (1 + Real.log Rstar)) (c₁ * gw / 2)),
    lt_min (by norm_num) (lt_min (by positivity) (by positivity)), fun ε hε0 hε g lam hferro R₁ hR₁ hstrip => ?_⟩
  have hp : IsFlowParam ε g lam := ⟨hε0, hε.le.trans (min_le_left _ _), hferro⟩
  have hεlog : ε ≤ 1 / (1 + Real.log Rstar) := hε.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεgw : ε < c₁ * gw / 2 := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hexp (R : ℝ) (h1 : 1 ≤ R) (h2 : R ≤ Rstar) : R ^ ε ≤ Real.exp 1 := rpow_le_exp hε0 h1 h2 hεlog
  have hlow (R : ℝ) (h : |runningMass ε g lam R - 1| ≤ 1 / 10) : 9 / 10 ≤ runningMass ε g lam R := by linarith only [(abs_le.1 h).1]
  -- Step 1.
  obtain ⟨hχs, hys⟩ := hstrip Rstar ⟨le_rfl, hR₁⟩
  have hbefore : InStrip (1 / 10) ε g lam (Icc r₀ Rstar) :=
    strip_before hp hr₀ (fun R hR hχ hy => hsmall₀ ε g lam R hp hR.1 (hexp R (hr₀.trans hR.1) hR.2) hχ hy) (fun R => hloop ε g lam R hp) hχs (hys.trans hδ1)
  have hwide : InStrip (1 / 10) ε g lam (Icc r₀ R₁) := fun R hR =>
    (le_total R Rstar).elim (fun h => hbefore R ⟨hR.1, h⟩) fun h => ⟨(hstrip R ⟨h, hR.2⟩).1, (hstrip R ⟨h, hR.2⟩).2.trans hδ1⟩
  have hgbefore (R : ℝ) (hR : R ∈ Icc r₀ Rstar) : runningCoupling ε g lam R ≤ θ₀ :=
    hsmall₀ ε g lam R hp hR.1 (hexp R (hr₀.trans hR.1) hR.2) (hbefore R hR).1 (hlow R (hbefore R hR).2)
  have hpos (R : ℝ) (hR : r₀ ≤ R) : 0 < R := one_pos.trans_le (hr₀.trans hR)
  have hgpos (R : ℝ) (hR : R ∈ Icc r₀ R₁) : 0 < runningCoupling ε g lam R := (runningEquations ε g lam R hp (hpos R hR.1) (hwide R hR).1).1.coupling_pos
  -- Lemma 7.11 on `[r₀, R]`: the law is weak at `R` with the numbers `1/10` and `θ₀`.
  have hweak (R : ℝ) (hR : R ∈ Icc r₀ R₁) (hg : ∀ t ∈ Icc r₀ R, runningCoupling ε g lam t ≤ θ₀) :
      IsWeak ⟨Cw, 1 / 10, θ₀, Rstar⟩ ε g lam R ∧ MomentBounds Ck Cnk ε g lam R := by
    obtain ⟨h1, h2⟩ := hb ε g lam R hp hR.1 (fun t ht => hwide t ⟨ht.1, ht.2.trans hR.2⟩) hg
    have h3 : IsWeak ⟨Cw₀, 1 / 10, θ₀, Rstar⟩ ε g lam R := ⟨(hwide R hR).1, (hwide R hR).2, hg R ⟨hR.1, le_rfl⟩, h1⟩
    exact ⟨h3.mono (hgpos R hR).le hCw le_rfl le_rfl, h2⟩
  -- Step 2.
  have hgafter : ∀ R ∈ Icc Rstar R₁, runningCoupling ε g lam R ≤ gw := by
    refine le_of_first_exit (fun R hR => ?_) (hsmallg ε g lam Rstar hp hRsg (hexp Rstar hRs1 le_rfl) hχs (hlow _ (hys.trans hδ1))) fun R hR hhist heq => ?_
    · exact (runningEquations ε g lam R hp (hpos R (hRs₀.trans hR.1)) (hstrip R hR).1).2.2.2.2.2.2.continuousAt.continuousWithinAt
    have hR' : R ∈ Icc r₀ R₁ := ⟨hRs₀.trans hR.1, hR.2.le⟩
    have hw := (hweak R hR' fun t ht => (le_total t Rstar).elim (fun h => hgbefore t ⟨ht.1, h⟩) fun h => (hhist t ⟨h, ht.2⟩).trans hgwθ₀).1
    obtain ⟨-, hβ, -, -, he⟩ := hdrift θ₀ Rstar hθ₀ ε g lam R hp (hr₁₂.trans (hRs₁.trans hR.1)) hw
    refine ⟨_, mul_neg_of_pos_of_neg (inv_pos.2 (hpos R hR'.1)) ?_, (couplingEquationIdentity ε g lam R hp (hpos R hR'.1) (hwide R hR').1).2.2.2⟩
    rw [heq] at he ⊢
    exact drift_neg hgw0 hβ he hεgw hgwc hc₁
  -- Step 3.
  have hgall (R : ℝ) (hR : R ∈ Icc r₀ R₁) : runningCoupling ε g lam R ≤ θ₀ :=
    (le_total R Rstar).elim (fun h => hgbefore R ⟨hR.1, h⟩) fun h => (hgafter R ⟨h, hR.2⟩).trans hgwθ₀
  have hall (R : ℝ) (hR : R ∈ Icc r₀ R₁) := hweak R hR fun t ht => hgall t ⟨ht.1, ht.2.trans hR.2⟩
  have hafter (R : ℝ) (hR : R ∈ Icc Rstar R₁) : R ∈ Icc r₀ R₁ := ⟨hRs₀.trans hR.1, hR.2⟩
  refine ⟨fun R hR => ⟨(hstrip R hR).1, (hstrip R hR).2, hgafter R hR, (hall R (hafter R hR)).1.bounds⟩, fun R hR => (hall R (hafter R hR)).2,
    ⟨?_, ?_⟩, fun R hR hy => ?_, fun R hR => hwide R ⟨hr₁₀.trans hR.1, hR.2⟩, fun R hR => ?_⟩
  · exact (hstart ε g lam hp hχs (hys.trans hδ1)).1
  · exact coupling_le_min hp (one_pos.trans_le hRs1) hχs (hexp Rstar hRs1 le_rfl) ((hgall Rstar ⟨hRs₀, hR₁⟩).trans hθ₀1)
  · obtain ⟨-, -, hρ, -⟩ := hdrift θ₀ Rstar hθ₀ ε g lam R hp (hr₁₂.trans (hRs₁.trans hR.1)) (hall R (hafter R hR)).1
    exact mass_leaves hp (hpos R (hafter R hR).1) (hstrip R hR).1 hδ hδ1 hy (hρ.trans ((mul_le_mul_of_nonneg_left (hgafter R hR) hC₁.le).trans hgwδ))
  · have hR' : R ∈ Icc r₀ R₁ := ⟨hr₁₀.trans hR.1, hR.2⟩
    obtain ⟨-, -, hρ, hσ, -⟩ := hdrift θ₀ Rstar hθ₀ ε g lam R hp (hr₁₂.trans hR.1) (hall R hR').1
    have hgθ₁ : runningCoupling ε g lam R ≤ θ₁ := (le_total R Rstar).elim
      (fun h => hsmall₁ ε g lam R hp (hr₁θ.trans hR.1) (hexp R (hr₁1.trans hR.1) h) (hwide R hR').1 (hlow R (hwide R hR').2))
      fun h => (hgafter R ⟨h, hR.2⟩).trans hgwθ₁
    have h1 := (mul_le_mul_of_nonneg_left hgθ₁ hC₁.le).trans hθ₁C
    exact ⟨(hgall R hR').trans hθ₀1, by linarith only [hρ, hσ, h1]⟩

end Phi44Eps.Proofs
