module

public import Phi44.Statements.S7b.WeightedCumulants
import Phi44.Proofs.S7b.Ord5.Factors
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Ord5.LocalBounds
import Phi44.Proofs.S7b.Ord5.Taylor
import Mathlib.Topology.Order.Basic

/-!
# Weighted cumulant estimates at the outgoing fifth-order rate

The two and three scalar factors of Step 6 give seven and eight
factors in Corollary 7.12, as in paper lines 1467, 1511, and 1513.
-/

open Filter MeasureTheory Finset
open scoped Matrix Topology

namespace Phi44.Proofs

/-- A tuple of scalar factors with five block observations appended. -/
@[expose] public noncomputable def ordFiveCumulant {b N l : ℕ} [NeZero b] [NeZero N]
    (V : TorusField (b * N) → ℝ) (z' : TorusField N) (ys : Fin 5 → TorusSite N)
    (F : Fin l → TorusField (b * N) → ℝ) : ℝ :=
  jointCumulant (conditionalLaw b V z')
    (Fin.append F (fun i z => (blockAvg b N *ᵥ z) (ys i)))

/-- Corollary 7.12 simultaneously for two and three scalar factors with
growth 5 and with the local rate of the Taylor descent. -/
public theorem ordFive_weighted_ready (h : WeightedCumulantBounds.Stmt) :
    ∀ᶠ _c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ),
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∃ εcut : ℕ → ℝ, (∀ b, 0 < εcut b) ∧
    ∀ᶠ b in atTop, ∀ Cbar : ℝ, 1 ≤ Cbar → ∃ C > (0 : ℝ),
    ∀ ε₀ ∈ Set.Ioc (0 : ℝ) (εcut b), ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ Λ' ς : ℝ,
    ∀ [NeZero b], Odd b → ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (V : TorusField (b * N) → ℝ),
    IsMixture ⟨ϱ, r, κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N) ε₀ V → fderiv ℝ V 0 = 0 →
    ∀ (w : TorusField (b * N)) (wbar : TorusField N), IsWeight w → IsWeight wbar →
    (∀ y, ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ Finset.univ.filter (inBlock b y), w x ≤ Cbar * wbar y) →
    ∀ l : ℕ, l = 2 ∨ l = 3 →
    ∀ (σ s : Fin l → ℝ), (∀ j, σ j = 0 ∨ σ j = 1 / 2 ∨ σ j = 1) → ∑ j, σ j ≤ 1 →
    ∀ (F : Fin l → TorusField (b * N) → ℝ),
    (∀ j, IsLocalFactor (r / 16) 5 (s j) (fun x => w x ^ σ j)
      (fun z (_ : Fin 0 → TorusSite (b * N)) => F j z)) →
    ∀ (z' : TorusField N) (ys : Fin 5 → TorusSite N),
      |ordFiveCumulant V z' ys F| ≤ C * (∏ j, s j) *
        envGrowth r (fun x => wbar x ^ ∑ j, σ j) ys z' := by
  have hsmall {a : ℝ} (ha : 0 < a) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ a :=
    (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ha)).mono fun _ hv => hv.le
  filter_upwards [h, self_mem_nhdsWithin, hsmall (show (0 : ℝ) < 1 by norm_num)] with c₀ h h₀ hc₀
  filter_upwards [h] with ϱ h
  filter_upwards [h] with κ h
  filter_upwards [h] with δ h
  filter_upwards [h] with Λ h
  have hrate : 0 < c₀ / 384 := by
    exact div_pos (show 0 < c₀ from h₀) (by norm_num)
  filter_upwards [h, self_mem_nhdsWithin, hsmall hrate, hsmall (show (0 : ℝ) < 16 by norm_num)]
    with r h hr hlow hlarge
  obtain ⟨εcut, hεcut, hh⟩ := h
  have hloc : r / 16 ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos (show 0 < r from hr) (by norm_num), (div_le_iff₀ (by norm_num)).mpr (by simpa using hlarge)⟩
  have h₇ := hh 7 5 (by norm_num) (by norm_num) 5 (by norm_num) (r / 16) hloc
  have h₈ := hh 8 5 (by norm_num) (by norm_num) 5 (by norm_num) (r / 16) hloc
  refine ⟨εcut, hεcut, ?_⟩
  filter_upwards [h₇, h₈, eventually_ge_atTop (3 : ℕ)] with b h₇ h₈ hb
  intro Cbar hCbar
  obtain ⟨C₇, hC₇, h₇⟩ := h₇ Cbar hCbar
  obtain ⟨C₈, _, h₈⟩ := h₈ Cbar hCbar
  refine ⟨max C₇ C₈, hC₇.trans_le (le_max_left _ _), ?_⟩
  intro ε₀ hε₀ θ hθ Λ' ς _ ho N _ he m V hV hstat w wbar hw hwbar hblock l hl σ s hσ hσsum F hF z' ys
  have hbound {B : ℝ} (hB : B ≤ max C₇ C₈) (hrate' : r ≤ cumulantRate c₀ (l + 5) 5 / 2)
      (h0 : |ordFiveCumulant V z' ys F| ≤ B * (∏ j, s j) *
        envGrowth (cumulantRate c₀ (l + 5) 5 / 2) (fun x => wbar x ^ ∑ j, σ j) ys z') :
      |ordFiveCumulant V z' ys F| ≤ max C₇ C₈ * (∏ j, s j) *
        envGrowth r (fun x => wbar x ^ ∑ j, σ j) ys z' := by
    have hw' (x : TorusSite N) : 0 ≤ wbar x ^ ∑ j, σ j := Real.rpow_nonneg (hwbar x).1 _
    have hs : 0 ≤ ∏ j, s j := prod_nonneg fun j _ => (hF j).nonneg
    exact h0.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hB hs)
      (ordFive_envGrowth_mono hrate' hw' ys (fun _ => le_rfl))
      (ordFive_growth_nonneg hw' _ _)
      (mul_nonneg (hC₇.le.trans (le_max_left _ _)) hs))
  rcases hl with rfl | rfl
  · apply hbound (le_max_left _ _)
    · apply hlow.trans
      norm_num [cumulantRate]
      nlinarith only [show 0 < c₀ from h₀]
    · exact ordFive_weighted_factors (by norm_num)
        V w wbar (h₇ ε₀ hε₀ θ hθ Λ' ς ho N he m V hV hstat w wbar hw hwbar hblock)
        (ordFive_block_bound hb hc₀) σ s hσ hσsum F hF z' ys
  · apply hbound (le_max_right _ _)
    · norm_num [cumulantRate]
      linarith only [hlow]
    · exact ordFive_weighted_factors (by norm_num)
        V w wbar (h₈ ε₀ hε₀ θ hθ Λ' ς ho N he m V hV hstat w wbar hw hwbar hblock)
        (ordFive_block_bound hb hc₀) σ s hσ hσsum F hF z' ys

end Phi44.Proofs
