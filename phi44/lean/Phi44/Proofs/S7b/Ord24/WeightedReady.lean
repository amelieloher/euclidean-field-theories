module

public import Phi44.Proofs.S7b.Ord24.ScalarBounds
import Phi44.Proofs.S7b.Ord24.WeightedFactors
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Ord5.Taylor
import Phi44.Proofs.S7b.Ord5.LocalBounds
import Mathlib.Topology.Order.Basic

/-!
# Weighted cumulant constants for orders two through four

Use Corollary 7.12 with one to three energy factors and two to four
observations, as in paper lines 1467–1518. The finite family of
estimates has a common constant before θ, Λ′ and ς are chosen.
-/

open Filter MeasureTheory Finset
open scoped Matrix Topology

namespace Phi44.Proofs.Ord24

private theorem nearLe {a : ℝ} (ha : 0 < a) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ a :=
  (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ha)).mono fun _ hv => hv.le

/-- Corollary 7.12 at the rates needed in the curvature and derivative
bounds, uniformly over the finitely many numbers of factors. -/
public theorem weightedReady (h : WeightedCumulantBounds.Stmt) :
    ∀ᶠ _c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ),
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∃ εcut : ℕ → ℝ, (∀ b, 0 < εcut b) ∧
    ∀ᶠ b in atTop, ∀ Cbar : ℝ, 1 ≤ Cbar → ∃ C > (0 : ℝ),
    ∀ ε₀ ∈ Set.Ioc (0 : ℝ) (εcut b), ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ Λ' ς : ℝ,
    ∀ [NeZero b], Odd b → ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (V : TorusField (b * N) → ℝ),
    IsMixture ⟨ϱ, r, κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N) ε₀ V → fderiv ℝ V 0 = 0 →
    ∀ (w : TorusField (b * N)) (wbar : TorusField N), IsWeight w → IsWeight wbar →
    (∀ y, ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x ≤ Cbar * wbar y) →
    ∀ (k : ℕ), 2 ≤ k → k ≤ 4 → ∀ (z' : TorusField N) (ys : Fin k → TorusSite N),
      ScalarBound r (if k = 2 then ϱ else 4 * r) C w wbar V z' ys := by
  filter_upwards [h, self_mem_nhdsWithin, nearLe (by norm_num : (0 : ℝ) < 1)] with c₀ h h₀ hc₀
  have hc : 0 < c₀ := h₀
  filter_upwards [h, nearLe (div_pos hc (by norm_num : (0 : ℝ) < 128))]
    with ϱ h hϱ
  filter_upwards [h] with κ h
  filter_upwards [h] with δ h
  filter_upwards [h] with Λ h
  filter_upwards [h, self_mem_nhdsWithin, nearLe (div_pos hc (by norm_num : (0 : ℝ) < 1200))]
    with r h hr hrc
  obtain ⟨εcut, hε, h⟩ := h
  have hrl : r / 16 ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨div_pos hr (by norm_num), ?_⟩
    have hh := (le_div_iff₀ (by norm_num : (0 : ℝ) < 1200)).mp hrc
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    linarith only [hh, hc₀, show 0 < r from hr]
  let l (i : Fin 3 × Fin 3) : ℕ := i.1.val + 1
  let k (i : Fin 3 × Fin 3) : ℕ := i.2.val + 2
  have hl (i : Fin 3 × Fin 3) : 1 ≤ l i := by unfold l; omega
  have hk (i : Fin 3 × Fin 3) : 2 ≤ k i := by unfold k; omega
  refine ⟨εcut, hε, ?_⟩
  have H := Filter.eventually_all.mpr (fun i : Fin 3 × Fin 3 =>
    h (l i + k i) (k i) (by have := hl i; omega) (by have := hk i; omega) 5 (by norm_num) (r / 16) hrl)
  filter_upwards [H, eventually_ge_atTop (3 : ℕ)] with b hB hb
  intro Cbar hCbar
  choose C hC hEst using fun i => hB i Cbar hCbar
  let Csum := ∑ i, C i
  have hCost (i : Fin 3 × Fin 3) : C i ≤ Csum := single_le_sum (fun j _ => (hC j).le) (mem_univ i)
  refine ⟨Csum, (hC (0, 0)).trans_le (hCost _), ?_⟩
  intro ε₀ hε₀ θ hθ Λ' ς _ ho N _ he m V hV hstat w wbar hw hwbar hblock
    n hn₂ hn₄ z' ys p hp σ s hσ hσsum F hF
  have hp₁ : 1 ≤ p := by rcases hp with rfl | rfl | rfl <;> decide
  have hp₃ : p ≤ 3 := by rcases hp with rfl | rfl | rfl <;> decide
  let i : Fin 3 × Fin 3 := (⟨p - 1, by omega⟩, ⟨n - 2, by omega⟩)
  have heq₁ : l i = p := by dsimp [l, i]; omega
  have heq₂ : k i = n := by dsimp [k, i]; omega
  have hbound := hEst i ε₀ hε₀ θ hθ Λ' ς ho N he m V hV hstat w wbar hw hwbar hblock
  rw [heq₁, heq₂] at hbound
  have hbnd := weighted_factors (by norm_num : (1 : ℝ) ≤ 5) V w wbar hbound
    (ordFive_block_bound hb hc₀) σ s hσ hσsum F hF z' ys
  have hrate : (if n = 2 then ϱ else 4 * r) ≤ cumulantRate c₀ (p + n) n / 2 := by
    by_cases htwo : n = 2
    · simp only [htwo, ite_true, cumulantRate, div_div]
      have hden : 0 < 4 * ((p + 2 : ℕ) : ℝ) * ((2 : ℝ) + 1) * 2 := by positivity
      refine hϱ.trans (div_le_div_of_nonneg_left hc.le hden ?_)
      have hp' : (p : ℝ) ≤ 3 := by exact_mod_cast hp₃
      push_cast
      linarith only [hp']
    · simp only [htwo, ite_false, cumulantRate, div_div]
      have hden : 0 < 4 * ((p + n : ℕ) : ℝ) * ((n : ℝ) + 1) * 2 := by positivity
      have hpn : ((p + n : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show p + n ≤ 7 by omega)
      have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn₄
      have hD : 4 * ((p + n : ℕ) : ℝ) * ((n : ℝ) + 1) * 2 ≤ 280 := by
        have hs : (n : ℝ) + 1 ≤ 5 := by linarith only [hn']
        have hprod := mul_le_mul hpn hs
          (by positivity : 0 ≤ (n : ℝ) + 1) (by norm_num : (0 : ℝ) ≤ 7)
        linarith only [hprod]
      calc
        _ ≤ 4 * (c₀ / 1200) := mul_le_mul_of_nonneg_left hrc (by norm_num)
        _ ≤ c₀ / 280 := by linarith only [hc]
        _ ≤ _ := div_le_div_of_nonneg_left hc.le hden hD
  have hprod : 0 ≤ ∏ j, s j := prod_nonneg fun j _ => (hF j).nonneg
  have hw' (x : TorusSite N) : 0 ≤ wbar x ^ ∑ j, σ j := Real.rpow_nonneg (hwbar x).1 _
  exact hbnd.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hCost i) hprod)
    (ordFive_envGrowth_mono hrate hw' ys (fun _ => le_rfl))
    (ordFive_growth_nonneg hw' _ _) (mul_nonneg ((hC i).le.trans (hCost i)) hprod))

end Phi44.Proofs.Ord24
