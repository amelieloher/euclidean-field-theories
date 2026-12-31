module

public import Phi44.Statements.S7b.CumulantBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Rates and cutoffs for the two base regimes

The explicit rates and growth coincide for sufficiently large base, as in
paper line 1335. The mixture cutoff is chosen before the other data.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- The fine rate used to define local functions (line 1335). -/
@[expose] public noncomputable def cumulantFineRate (r : ℝ) (k : ℕ) : ℝ :=
  r / (16 * (k + 1))

/-- The rate of the split estimate before the allocation to individual indices. -/
@[expose] public noncomputable def cumulantSplitRate (c₀ r : ℝ) (b k : ℕ) : ℝ :=
  min (c₀ / b) (cumulantFineRate r k / 4)

public theorem cumulant_rate_at_eq (c₀ r : ℝ) {b l k : ℕ} (hb : 0 < b) (hl : 0 < l) :
    cumulantRateAt c₀ l k b r = (b : ℝ) * (cumulantSplitRate c₀ r b k / l) / (4 * (k + 1)) := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hk' : (0 : ℝ) < k + 1 := by positivity
  unfold cumulantRateAt cumulantRate cumulantSplitRate cumulantFineRate
  rw [show (b : ℝ) * (min (c₀ / b) (r / (16 * ((k : ℝ) + 1)) / 4) / l) /
        (4 * (k + 1)) =
      ((b : ℝ) / (4 * l * (k + 1))) * min (c₀ / b) (r / (16 * (k + 1)) / 4) by
        field_simp [hl'.ne', hk'.ne'],
    mul_min_of_nonneg _ _ (by positivity)]
  (congr 1 <;> field_simp)
  ring

/-- At sufficiently large base the explicit rate and growth become those of the first bound. -/
public theorem cumulant_large_rates {c₀ ζ r : ℝ} (hζ : 0 < ζ)
    (hr : 0 < r) {l k : ℕ} (hl : 0 < l) (N : ℝ) (hN : 1 ≤ N) :
    ∀ᶠ b : ℕ in atTop, cumulantRateAt c₀ l k b r = cumulantRate c₀ l k ∧
      cumulantGrowth ζ l b N = 1 := by
  have hK : (0 : ℝ) < k + 1 := by positivity
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  let R := cumulantRate c₀ l k
  let C := (l : ℝ) ^ 2 * (N + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hpow : Tendsto (fun b : ℕ => (b : ℝ) ^ (-ζ / 2)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show 0 < ζ / 2 by positivity)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := (hpow.const_mul C).eventually_lt_const (show C * 0 < 1 by simp)
  have hb := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (R * (256 * l * (k + 1) ^ 2) / r)
  filter_upwards [hg, hb] with b hGb hRb
  refine ⟨?_, ?_⟩
  · apply min_eq_left
    have hh := (div_le_iff₀ hr).mp hRb
    apply (le_div_iff₀ (by positivity)).2
    simpa only [R, mul_comm (b : ℝ) r] using hh
  · exact max_eq_left (by simpa only [C] using hGb.le)

/-- Choose a positive endpoint for a property eventually true at small positive cutoffs. -/
public theorem cumulant_cut_endpoint {P : ℕ → ℝ → Prop}
    (h : ∀ᶠ b in atTop, ∀ᶠ ε in 𝓝[>] (0 : ℝ), P b ε) :
    ∃ cut : ℕ → ℝ, (∀ b, 0 < cut b) ∧ ∀ᶠ b in atTop, P b (cut b) := by
  classical
  have hex b (hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P b ε) : ∃ ε, 0 < ε ∧ P b ε := by
    obtain ⟨ε, hε, hh⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp hb
    exact ⟨ε, hε, hh ⟨hε, le_rfl⟩⟩
  let cut b := if hb : (∀ᶠ ε in 𝓝[>] (0 : ℝ), P b ε) then Classical.choose (hex b hb) else 1
  refine ⟨cut, fun b => ?_, h.mono fun b hb => ?_⟩
  · by_cases hb : (∀ᶠ ε in 𝓝[>] (0 : ℝ), P b ε)
    · rw [show cut b = Classical.choose (hex b hb) from dite_eq_left hb]
      exact (Classical.choose_spec (hex b hb)).1
    · rw [show cut b = 1 from dite_eq_right hb]
      exact zero_lt_one
  · rw [show cut b = Classical.choose (hex b hb) from dite_eq_left hb]
    exact (Classical.choose_spec (hex b hb)).2

/-- Enlarging the allowed mixture size preserves mixture membership. -/
public theorem cumulant_mixture_mono {b M m : ℕ} [NeZero b] [NeZero M] {K : AdmConstants}
    {ε ε' : ℝ} (hε : ε ≤ ε') {V : TorusField M → ℝ} (hV : IsMixture K b m M ε V) :
    IsMixture K b m M ε' V := by
  obtain ⟨a, ha⟩ := hV
  refine ⟨a, convexHull_mono ?_ ha⟩
  intro G hG
  cases hG with
  | shifted H η z f hη hH => exact IsMixtureComponent.shifted H η z f (hη.trans hε) hH
  | quadratic H η z hη hH => exact IsMixtureComponent.quadratic H η z (hη.trans hε) hH
  | reference ν t hν ht => exact IsMixtureComponent.reference ν t hν ht

end Phi44.Proofs
