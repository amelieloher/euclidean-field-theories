module

public import Phi44Eps.Statements.S18A.BlockStatements
public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.S15.GoodTori.Main
import Phi44Eps.Proofs.S18A.CostComparison.Critical
import Phi44Eps.Proofs.S18A.CostComparison.Torus
import Phi44Eps.Proofs.S18A.CriticalCost.Growth
import Phi44Eps.Proofs.S18A.CriticalCost.Rate
import Phi44Eps.Proofs.S18A.Diffusion.Main

/-!
# Growth of the critical cost (Proposition 18.3, paper `paper/phi44eps.tex`, lines 7834–7868)

`criticalCostExponent_of`: the limit of `log N_R^c / log R` exists and does not depend on the coupling.

* `exists_blockRate`: for each long block `K` there is one rate `ω_K`, which depends on `ε` and `K` only, with `S_K(ω_K) = 3/32` (line 7852).
* `criticalCost_block`: `|log N^c_{re^K} - log N^c_r - A_K| ≤ B_K` for late `r`, with `A_K = -αK - log ω_K` (line 7856).
* The sum over the blocks is `CriticalGrowth.eventually_rate`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace CriticalGrowth

/-! ### Logarithms of costs -/

/-- An inequality of costs with a factor, for the logarithms. -/
private theorem log_le_of_le_mul {x y : ℝ≥0∞} {c : ℝ} (hx : x ∈ Set.Ioo 0 ⊤) (hy : y ∈ Set.Ioo 0 ⊤) (hc : 0 < c) (h : x ≤ .ofReal c * y) :
    Real.log x.toReal ≤ Real.log c + Real.log y.toReal := by
  have hy' := ENNReal.toReal_pos hy.1.ne' hy.2.ne
  rw [← Real.log_mul hc.ne' hy'.ne']
  refine Real.log_le_log (ENNReal.toReal_pos hx.1.ne' hx.2.ne) ?_
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy.2.ne) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at this

/-- A bound for the logarithm of a quotient of costs is an inequality of costs. -/
private theorem le_mul_of_log_le {x y : ℝ≥0∞} {t : ℝ} (hx : x ∈ Set.Ioo 0 ⊤) (hy : y ∈ Set.Ioo 0 ⊤) (h : Real.log x.toReal - Real.log y.toReal ≤ t) :
    x ≤ .ofReal (Real.exp t) * y := by
  have hx' := ENNReal.toReal_pos hx.1.ne' hx.2.ne
  have hy' := ENNReal.toReal_pos hy.1.ne' hy.2.ne
  rw [← ENNReal.ofReal_toReal hx.2.ne, ← ENNReal.ofReal_toReal hy.2.ne, ← ENNReal.ofReal_mul (Real.exp_pos t).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.log_le_log_iff hx' (by positivity), Real.log_mul (Real.exp_pos t).ne' hy'.ne', Real.log_exp]
  linarith

/-! ### The bounds on tori, close to criticality -/

/-- What Sections 18.1 and 18.2 give for one coupling and one length `s₀`: `C` is the constant on tori, `p` the exponent of e.exist.slow. The bounds hold close to criticality for every block. -/
private structure TorusBounds (C p ε : ℝ) (g : ℝ≥0∞) (s₀ : ℝ) : Prop where
  s₀_ge : 1 ≤ s₀
  bounds : ∀ r K : ℝ, 4 * s₀ ≤ r → C ≤ K → 0 < K → CloseToCriticality ε g fun lam n =>
    let M := ObsModel.mk ε g lam n s₀
    IsFerroParam g (-lam) ∧
    (M.cost r ≤ .ofReal C * M.cost (r * Real.exp K) ∧ M.cost (r * Real.exp K) ≤ .ofReal (C * Real.exp K ^ p) * M.cost r) ∧
    ∀ ω : ℝ, 0 < ω → staticCorr n ε g lam r K ω ∈ Set.Icc (1 / 16 : ℝ) (1 / 8) →
      M.cost r ∈ Set.Ioo 0 ⊤ ∧ M.cost (r * Real.exp K) ∈ Set.Ioo 0 ⊤ ∧
      |Real.log ((M.cost (r * Real.exp K)).toReal / (M.cost r).toReal) + alphaExp ε * K + Real.log ω| ≤ C + C * Real.log (1 + K)

variable {C p ε : ℝ} {g : ℝ≥0∞} {s₀ : ℝ}

/-- The compact set of line 7846: the rates with `1/16 ≤ S_{r,K} ≤ 1/8` satisfy `|log ω| ≤ ρ` for a number that depends on `ε` and `K` only. -/
private theorem isRateFunction (hC : 0 < C) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (H : TorusBounds C p ε g s₀) {K : ℝ} (hCK : C ≤ K) (hK : 0 < K) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ r : ℝ, 4 * s₀ ≤ r → CloseToCriticality ε g fun lam n => IsRateFunction (Real.exp (-ρ)) (Real.exp ρ) (staticCorr n ε g lam r K) := by
  refine ⟨|Real.log C| + |K * p| + |alphaExp ε * K| + |C + C * Real.log (1 + K)|, by positivity, fun r hr => (H.bounds r K hr hCK hK).mono fun lam n h => ?_⟩
  obtain ⟨hg, ⟨h1, h2⟩, h3⟩ := h
  have hr0 : 0 < r := by linarith [H.s₀_ge]
  obtain ⟨-, hd, -, h0, hone⟩ := blockDiffusionFactsSpectral n ε g lam r K hε hg hr0 hK
  refine ⟨fun ω hω => (hd ω hω).2.1, fun ω hω => (hd ω hω).2.2.1, fun ω hω => (hd ω hω).2.2.2, h0, hone, fun ω hω hmem => ?_⟩
  obtain ⟨m1, m2, m3⟩ := h3 ω hω hmem
  have l1 := log_le_of_le_mul m1 m2 hC h1
  have l2 := log_le_of_le_mul m2 m1 (by positivity) h2
  rw [Real.log_mul hC.ne' (by positivity), Real.log_rpow (Real.exp_pos K), Real.log_exp] at l2
  rw [Real.log_div (ENNReal.toReal_pos m2.1.ne' m2.2.ne).ne' (ENNReal.toReal_pos m1.1.ne' m1.2.ne).ne'] at m3
  have a1 := abs_le.1 (le_refl |Real.log C|)
  have a2 := abs_le.1 (le_refl |K * p|)
  have a3 := abs_le.1 (le_refl |alphaExp ε * K|)
  have a4 := le_abs_self (C + C * Real.log (1 + K))
  have m3 := abs_le.1 m3
  rw [← Real.le_log_iff_exp_le hω, ← Real.log_le_iff_le_exp hω]
  constructor <;> linarith [m3.1, m3.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, abs_nonneg (K * p)]

/-- **The rate `ω_K`** (line 7852), for the limit `S_K` of the static correlation. -/
private theorem exists_blockRate (hC : 0 < C) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (H : TorusBounds C p ε g s₀) {K : ℝ} (hCK : C ≤ K) (hK : 0 < K) {S : ℝ → ℝ}
    (hS : ∀ ω, 0 < ω → ∀ η : ℝ, 0 < η → ∀ᶠ r : ℝ in atTop, CloseToCriticality ε g fun lam n => |staticCorr n ε g lam r K ω - S ω| ≤ η) : ∃ ω, 0 < ω ∧ S ω = 3 / 32 := by
  obtain ⟨ρ, hρ, hrate⟩ := isRateFunction hC hε H hCK hK
  refine exists_rate (Real.exp_pos (-ρ)) (Real.exp_le_exp.2 (by linarith)) fun x y hx hy η hη => ?_
  obtain ⟨r, h1, h2, h3⟩ := ((hS x hx η hη).and ((hS y hy η hη).and (eventually_ge_atTop (4 * s₀)))).exists
  obtain ⟨lam, n, -, -, -, h4, h5, h6⟩ := (h1.and (h2.and (hrate r h3))).exists (lt_add_one _) 1
  exact ⟨_, h6, h4, h5⟩

/-- **The growth of the critical cost over a late block** (line 7856). -/
private theorem criticalCost_block (H : TorusBounds C p ε g s₀) (hN : ∀ r, 4 * s₀ ≤ r → criticalCost ε g s₀ r ∈ Set.Ioo 0 ⊤) {K : ℝ} (hCK : C ≤ K) (hK : 0 < K) {ω s : ℝ}
    (hω : 0 < ω) (hs : s = 3 / 32) (hS : ∀ η : ℝ, 0 < η → ∀ᶠ r : ℝ in atTop, CloseToCriticality ε g fun lam n => |staticCorr n ε g lam r K ω - s| ≤ η) :
    ∀ᶠ r : ℝ in atTop, |Real.log (criticalCost ε g s₀ (r * Real.exp K)).toReal - Real.log (criticalCost ε g s₀ r).toReal - (-(alphaExp ε * K) - Real.log ω)| ≤
      C + C * Real.log (1 + K) := by
  filter_upwards [hS (1 / 32) (by norm_num), eventually_ge_atTop (4 * s₀)] with r h1 hr
  obtain ⟨A, hA⟩ : ∃ A, A = -(alphaExp ε * K) - Real.log ω := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = C + C * Real.log (1 + K) := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith [H.s₀_ge]
  have hR : 4 * s₀ ≤ r * Real.exp K := hr.trans (le_mul_of_one_le_right hr0.le (Real.one_le_exp hK.le))
  have hmain : CloseToCriticality ε g fun lam n =>
      (ObsModel.mk ε g lam n s₀).cost (r * Real.exp K) ≤ .ofReal (Real.exp (A + B)) * (ObsModel.mk ε g lam n s₀).cost r ∧
      (ObsModel.mk ε g lam n s₀).cost r ≤ .ofReal (Real.exp (B - A)) * (ObsModel.mk ε g lam n s₀).cost (r * Real.exp K) := by
    refine (h1.and (H.bounds r K hr hCK hK)).mono fun lam n h => ?_
    obtain ⟨h1, -, -, h3⟩ := h
    rw [hs, abs_le] at h1
    obtain ⟨m1, m2, m3⟩ := h3 ω hω ⟨by linarith [h1.1], by linarith [h1.2]⟩
    rw [Real.log_div (ENNReal.toReal_pos m2.1.ne' m2.2.ne).ne' (ENNReal.toReal_pos m1.1.ne' m1.2.ne).ne', ← hB, abs_le] at m3
    exact ⟨le_mul_of_log_le m2 m1 (by linarith [m3.2]), le_mul_of_log_le m1 m2 (by linarith [m3.1])⟩
  have l1 := log_le_of_le_mul (hN _ hR) (hN _ hr) (Real.exp_pos _) (CostCompare.criticalCost_le_mul ENNReal.ofReal_ne_top (hmain.mono fun _ _ h => h.1))
  have l2 := log_le_of_le_mul (hN _ hr) (hN _ hR) (Real.exp_pos _) (CostCompare.criticalCost_le_mul ENNReal.ofReal_ne_top (hmain.mono fun _ _ h => h.2))
  rw [Real.log_exp] at l1 l2
  rw [← hA, ← hB, abs_le]
  constructor <;> linarith

/-! ### The rate of the critical cost -/

/-- `log N_R^c / log R` is eventually within `B_K/K + δ` of `A_K/K` (line 7865), as a function of `u = log R`. -/
private theorem criticalCost_rate {c : ℝ} (hc : 0 < c) (H : TorusBounds C p ε g s₀) (hN : ∀ r, 4 * s₀ ≤ r → criticalCost ε g s₀ r ∈ Set.Ioo 0 ⊤)
    (hslow : ∀ r R : ℝ, 4 * s₀ ≤ r → r ≤ R → criticalCost ε g s₀ r ≤ .ofReal c * criticalCost ε g s₀ R ∧ criticalCost ε g s₀ R ≤ .ofReal (c * (R / r) ^ (1 : ℝ)) * criticalCost ε g s₀ r)
    {K : ℝ} (hCK : C ≤ K) (hK : 0 < K) {ω s : ℝ} (hω : 0 < ω) (hs : s = 3 / 32)
    (hS : ∀ η : ℝ, 0 < η → ∀ᶠ r : ℝ in atTop, CloseToCriticality ε g fun lam n => |staticCorr n ε g lam r K ω - s| ≤ η) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, |Real.log (criticalCost ε g s₀ (Real.exp u)).toReal / u - (-(alphaExp ε * K) - Real.log ω) / K| ≤ (C + C * Real.log (1 + K)) / K + δ := by
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 (Real.tendsto_exp_atTop.eventually ((criticalCost_block H hN hCK hK hω hs hS).and (eventually_ge_atTop (4 * s₀))))
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = max 0 u₁ := ⟨_, rfl⟩
  have h1 : u₁ ≤ u₀ := hu₀ ▸ le_max_right _ _
  have hu : 4 * s₀ ≤ Real.exp u₀ := (hu₁ u₀ h1).2
  refine eventually_rate (M := fun u => Real.log (criticalCost ε g s₀ (Real.exp u)).toReal) (D := |Real.log (criticalCost ε g s₀ (Real.exp u₀)).toReal| + |Real.log c| + K)
    hK (hu₀ ▸ le_max_left _ _) (fun u h => ?_) (fun u h h' => ?_) hδ
  · simp only [Real.exp_add]
    exact (hu₁ u (h1.trans h)).1
  · have hR := Real.exp_le_exp.2 h
    obtain ⟨s1, s2⟩ := hslow _ _ hu hR
    have l1 := log_le_of_le_mul (hN _ hu) (hN _ (hu.trans hR)) hc s1
    have l2 := log_le_of_le_mul (hN _ (hu.trans hR)) (hN _ hu) (by positivity) s2
    rw [Real.rpow_one, ← Real.exp_sub, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at l2
    have a1 := abs_le.1 (le_refl |Real.log c|)
    have a2 := abs_le.1 (le_refl |Real.log (criticalCost ε g s₀ (Real.exp u₀)).toReal|)
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end CriticalGrowth

open CriticalGrowth

/-- **Proposition 18.3, Growth of the critical cost** (`p.exist.growth`, line 7834), from e.exist.slow and Propositions 18.1 and 18.2. -/
theorem criticalCostExponent_of (h1 : Phi44Eps.CriticalCostComparison.Stmt) (h2 : Phi44Eps.CostComparison.Stmt) (h3 : Phi44Eps.BlockCost.Stmt)
    (h4 : Phi44Eps.StaticCorrStationary.Stmt) : Phi44Eps.CriticalCostExponent.Stmt := by
  obtain ⟨Cw, K₀, hgood⟩ := goodToriExist.exists
  obtain ⟨δ, hgood⟩ := Eventually.exists hgood
  obtain ⟨gw, hgood⟩ := hgood.exists
  obtain ⟨r₁, hgood⟩ := eventually_atTop.1 hgood
  obtain ⟨g₁, hg₁, r₂, c, -, hc, hcrit⟩ := h1 1 one_pos
  obtain ⟨C₀, hC₀, hcomp⟩ := h2 K₀
  obtain ⟨Kmin, ε₄, hKmin, hε₄, hlim⟩ := h4
  -- the numbers `k`, `Λ` and `ḡ`
  obtain ⟨k, hk1, hk2, hk3⟩ := (Eventually.and hcomp (Eventually.and (h3 K₀) (forJunctionConstants_small one_pos))).exists
  obtain ⟨Λ, ⟨C₁, hC₁, r₃, hcomp⟩, ⟨C₂, hC₂, r₄, hblock⟩, hk3⟩ := (hk1.and (hk2.and hk3)).exists
  obtain ⟨_, ⟨hgpos, -⟩, -⟩ := hk3.exists
  obtain ⟨gb, hgbdef⟩ : ∃ gb, gb = JunctionConstants.gbar ⟨k, Λ, 0⟩ := ⟨_, rfl⟩
  have hgb' (s : ℝ) : JunctionConstants.gbar ⟨k, Λ, s⟩ = gb := hgbdef ▸ rfl
  simp only [hgb'] at hgpos hcomp hblock
  obtain ⟨C, hCdef⟩ : ∃ C, C = max C₁ C₂ := ⟨_, rfl⟩
  have hC1 : C₁ ≤ C := hCdef ▸ le_max_left _ _
  have hC2 : C₂ ≤ C := hCdef ▸ le_max_right _ _
  have hC : 0 < C := hC₁.trans_le hC1
  refine ⟨min gb g₁, lt_min hgpos hg₁, max 1 (max r₁ (max r₂ (max r₃ r₄))), fun _ => 1, by positivity, fun _ => one_pos, fun Rs hRs => ?_⟩
  simp only [max_le_iff] at hRs
  obtain ⟨hRs0, hRs1, hRs2, hRs3, hRs4⟩ := hRs
  obtain ⟨ε₁, hε₁, hgood⟩ := hgood Rs hRs1
  obtain ⟨ε₂, hε₂, hcrit⟩ := hcrit Rs hRs2
  obtain ⟨ε₃, hε₃, hcomp⟩ := hcomp Rs hRs3
  obtain ⟨ε₅, hε₅, hblock⟩ := hblock Rs hRs4
  refine ⟨min (1 / 5) (min (ε₁ / 2) (min ε₂ (min ε₃ (min (ε₄ / 2) ε₅)))), by positivity, fun ε hε hεle => ?_⟩
  simp only [le_min_iff] at hεle
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hεle
  have hεI : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε.le, e0⟩
  -- the critical costs
  have hslow (g : ℝ≥0∞) (s₀ : ℝ) (hg : 0 < g) (hS : IsStartLength Rs (min gb g₁) ε g s₀) :=
    hcrit ε hε e2 g s₀ hg ⟨hS.Rstar_le, fun R hR => (hS.coupling_le R hR).trans (min_le_right _ _)⟩
  have hN (g : ℝ≥0∞) (s₀ : ℝ) (hg : 0 < g) (hS : IsStartLength Rs (min gb g₁) ε g s₀) (r : ℝ) (hr : 4 * s₀ ≤ r) : criticalCost ε g s₀ r ∈ Set.Ioo 0 ⊤ := by
    obtain ⟨-, -, a, b⟩ := hslow g s₀ hg hS r r hr le_rfl
    exact ⟨(ENNReal.ofReal_pos.2 (inv_pos.2 (hc s₀))).trans_le a, b⟩
  -- the bounds on tori
  have hT (g : ℝ≥0∞) (s₀ : ℝ) (hg : 0 < g) (hS : IsStartLength Rs (min gb g₁) ε g s₀) : TorusBounds C (C₀ * gb) ε g s₀ := by
    have hs₀ : 1 ≤ s₀ := hRs0.trans hS.Rstar_le
    refine ⟨hs₀, fun r K hr hCK hK => ?_⟩
    have hr0 : 0 < r := by linarith
    have hR0 : 0 < r * Real.exp K := by positivity
    have hrR : r ≤ r * Real.exp K := le_mul_of_one_le_right hr0.le (Real.one_le_exp hK.le)
    have hCR : 0 < C * (r * Real.exp K) := by positivity
    refine (hgood ε hε (by linarith) g hg (C * (r * Real.exp K) + 5 * s₀) (by linarith [hS.Rstar_le])).mono fun lam n hn => ?_
    have hset (e : ℝ) (he : ε ≤ e) : ObsSetting K₀ Rs e gb (C * (r * Real.exp K) + 5 * s₀) (ObsModel.mk ε g lam n s₀) :=
      ⟨hε, he, hn, hS.Rstar_le, hgpos, fun R hR => (hS.coupling_le R hR).trans (min_le_left _ _), by simp only; linarith⟩
    obtain ⟨a1, a2, -, -⟩ := hcomp _ _ (hset ε₃ e3) r (r * Real.exp K) hr hrR (by linarith [mul_le_mul_of_nonneg_right hC1 hR0.le])
    refine ⟨hn.ferroParam, ⟨a1.trans (by gcongr), a2.trans ?_⟩, fun ω hω hmem => ?_⟩
    · rw [mul_div_cancel_left₀ _ hr0.ne']
      gcongr
    · obtain ⟨b1, b2, b3⟩ := hblock _ _ (hset ε₅ e5) r K ω hr (hC2.trans hCK) (by linarith [mul_le_mul_of_nonneg_right hC2 hR0.le]) hω hmem
      refine ⟨b1, b2, b3.trans ?_⟩
      have : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
      gcongr
  by_cases hne : ∃ (g : ℝ≥0∞) (s₀ : ℝ), 0 < g ∧ IsStartLength Rs (min gb g₁) ε g s₀
  swap
  · exact ⟨0, le_rfl, fun g s₀ hg hS => (hne ⟨g, s₀, hg, hS⟩).elim⟩
  obtain ⟨g', s', hg', hS'⟩ := hne
  -- the limits `S_K` and the rates `ω_K`, which depend on `ε` and `K` only
  have hlim := hlim ε hε (by linarith)
  choose! S hS using hlim
  have hω : ∀ K, max Kmin C ≤ K → ∃ ω, 0 < ω ∧ S K ω = 3 / 32 := fun K hK =>
    exists_blockRate hC hεI (hT g' s' hg' hS') ((le_max_right _ _).trans hK) (hKmin.trans_le ((le_max_left _ _).trans hK))
      fun ω hω => hS K ((le_max_left _ _).trans hK) ω hω g' hg'
  choose! ω hω0 hω using hω
  have hrate (g : ℝ≥0∞) (s₀ : ℝ) (hg : 0 < g) (hs : IsStartLength Rs (min gb g₁) ε g s₀) (K : ℝ) (hK : max Kmin C ≤ K) (δ : ℝ) (hδ : δ > 0) :
      ∀ᶠ u : ℝ in atTop, |Real.log (criticalCost ε g s₀ (Real.exp u)).toReal / u - (-(alphaExp ε * K) - Real.log (ω K)) / K| ≤ (C + C * Real.log (1 + K)) / K + δ :=
    criticalCost_rate (hc s₀) (hT g s₀ hg hs) (hN g s₀ hg hs) (fun r R hr hR => ⟨(hslow g s₀ hg hs r R hr hR).1, (hslow g s₀ hg hs r R hr hR).2.1⟩)
      ((le_max_right _ _).trans hK) (hKmin.trans_le ((le_max_left _ _).trans hK)) (hω0 K hK) (hω K hK)
      (hS K ((le_max_left _ _).trans hK) (ω K) (hω0 K hK) g hg) hδ
  obtain ⟨γ, hγ⟩ := exists_tendsto_rate (tendsto_blockError C) (hrate g' s' hg' hS')
  have hlimit (g : ℝ≥0∞) (s₀ : ℝ) (hg : 0 < g) (hs : IsStartLength Rs (min gb g₁) ε g s₀) := tendsto_of_rate (tendsto_blockError C) (hrate g s₀ hg hs) hγ
  refine ⟨γ, ?_, fun g s₀ hg hs => ⟨hN g s₀ hg hs, ?_⟩⟩
  · -- the cost is bounded below
    have h0 : Tendsto (fun u : ℝ => Real.log (c s')⁻¹ / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine le_of_tendsto_of_tendsto h0 (hlimit g' s' hg' hS') ?_
    filter_upwards [eventually_gt_atTop 0, Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4 * s'))] with u hu hu'
    obtain ⟨-, -, a, b⟩ := hslow g' s' hg' hS' _ _ hu' le_rfl
    have hc' := inv_pos.2 (hc s')
    have := (ENNReal.ofReal_le_iff_le_toReal b.ne).1 a
    gcongr
  · refine ((hlimit g s₀ hg hs).comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [Function.comp_apply, Real.exp_log hR]

end Phi44Eps.Proofs
