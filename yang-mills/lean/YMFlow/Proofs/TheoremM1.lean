module

public import YMFlow.Statements.TheoremA
public import YMFlow.Statements.TheoremM1
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem M1 from the Core's statement, and from Theorem A

* `theoremM1_of_core`: `CoreTheoremM1` and constructions for every `N ≥ 2` and every tolerance
  `0 < ε ≤ 1/4` give `TheoremM1`, with `L₂ = L₀ bⁿ` (the working note for M1, display (2)).
* `theoremM1_of_theoremA`: `TheoremA` gives `TheoremM1`, with `L₂ = L₁ b^M`. Theorem A needs only the
  tolerance `1/4`, so the statement of Theorem M1 does not need the axioms for every `ε`; the direct
  proof of the working note for M1 does.
-/

public section

noncomputable section

namespace YMFlow

open MeasureTheory

/-- `CoreTheoremM1` and constructions for every `N ≥ 2` and every tolerance `0 < ε ≤ 1/4` give
Theorem M1, with `L₂ = L₀ bⁿ`. -/
theorem theoremM1_of_core (hM : CoreTheoremM1)
    (hK : ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → Nonempty (Construction N ε)) :
    TheoremM1 := by
  intro N hN η hη hη1
  have hε : 0 < min (1 / 4 : ℝ) (η / 6) := lt_min (by norm_num) (by linarith)
  obtain ⟨K⟩ := hK N hN _ hε (min_le_left _ _)
  obtain ⟨βbar, hβ⟩ := hM N η hη hη1 K
  refine ⟨max βbar 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun β hβ' => ⟨K.sideM1 β, ?_,
    hβ β (le_trans (le_max_left _ _) hβ')⟩⟩
  exact Dvd.dvd.mul_right (dvd_trans (by norm_num) K.four_dvd_L₀) _

/-- Theorem A gives Theorem M1. Take `L₂ = L₁ b^M`, even because `4 ∣ L₁`. With
`E = 12π²β/(11N²) = a β`, `a > 0`, the bound of Theorem A is
`c β^{-51/121} e^E = (c e^{η a β} / β^{51/121}) e^{(1-η)E}`, and the first factor tends to infinity
with `β` (`tendsto_exp_mul_div_rpow_atTop`), so it is at least `1` for `β` larger than some `β₀`;
the threshold of Theorem M1 is the larger of `β̄` and `β₀`. -/
theorem theoremM1_of_theoremA (hA : TheoremA) : TheoremM1 := by
  intro N hN η hη _
  obtain ⟨b, L₁, -, -, hL₁, _δ, -, c, hc, βbar, hβbar, hA'⟩ := hA N hN
  set a : ℝ := 12 * Real.pi ^ 2 / (11 * (N : ℝ) ^ 2) with ha_def
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : 0 < a := by positivity
  have hE : ∀ β : ℝ, oneLoopExponent N β = a * β := fun β => by
    simp only [oneLoopExponent, ha_def]
    ring
  have hlim : Filter.Tendsto (fun β : ℝ => c * (Real.exp (η * a * β) / β ^ ((51 : ℝ) / 121)))
      Filter.atTop Filter.atTop :=
    (tendsto_exp_mul_div_rpow_atTop _ _ (mul_pos hη ha)).const_mul_atTop hc
  obtain ⟨β₀, hβ₀⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop 1)
  refine ⟨max βbar β₀, lt_of_lt_of_le hβbar (le_max_left _ _), fun β hβ => ?_⟩
  have hβpos : 0 < β := lt_of_lt_of_le hβbar (le_trans (le_max_left _ _) hβ)
  obtain ⟨M, -, -, hM⟩ := hA' β (le_trans (le_max_left _ _) hβ)
  refine ⟨L₁ * b ^ M, ?_, fun μ hμ => le_trans ?_ (hM μ hμ)⟩
  · rw [PNat.mul_coe]
    exact Dvd.dvd.mul_right (dvd_trans (by norm_num) hL₁) _
  · apply ENNReal.ofReal_le_ofReal
    have h1 : 1 ≤ c * (Real.exp (η * a * β) / β ^ ((51 : ℝ) / 121)) :=
      hβ₀ β (le_trans (le_max_right _ _) hβ)
    have hsplit : c * β ^ (-(51 : ℝ) / 121) * Real.exp (oneLoopExponent N β) =
        c * (Real.exp (η * a * β) / β ^ ((51 : ℝ) / 121)) *
          Real.exp ((1 - η) * oneLoopExponent N β) := by
      have hexp : Real.exp (a * β) = Real.exp (η * a * β) * Real.exp ((1 - η) * (a * β)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [neg_div, Real.rpow_neg hβpos.le, hE, hexp]
      ring
    rw [hsplit]
    exact le_mul_of_one_le_left (Real.exp_pos _).le h1

end YMFlow
