module

public import Phi44Eps.Defs.P1b.CriticalDynamicsDefs

/-!
# Close to criticality (paper, lines 5459–5461)

"A statement holds *close to criticality* if there are a mass `λ₁ > λ_c` and numbers `n₀(λ) < ∞` such that it holds on `𝕋_n` with the mass `λ` whenever
`λ_c < λ < λ₁` and `n ≥ n₀(λ)`. Finitely many such statements hold together close to criticality. A quantity converges *in the critical limit* if, for every `η > 0`, its
distance to the limit is at most `η` close to criticality."

* There is one object for both notions, the filter `criticalLimit ε g` on the pairs `(λ, n) ∈ ℝ × ℕ+` (`Phi44Eps.Defs.P1b.CriticalDynamicsDefs`).
* `CloseToCriticality ε g P` is "`P λ n` eventually along `criticalLimit ε g`". `closeToCriticality_iff` is the sentence of the paper with its quantifiers:
  `∃ λ₁ > λ_c, ∀ λ ∈ (λ_c, λ₁), ∃ n₀, ∀ n ≥ n₀, P λ n`. So `λ₁` depends on everything that is fixed outside (`ε`, `g`, a length `R`, an accuracy), and `n₀` also on `λ`.
* "`F` converges to `a` in the critical limit" is `Tendsto F (criticalLimit ε g) (𝓝 a)`; `tendsto_criticalLimit_iff` is the sentence of the paper.
* `g = ∞` (line 5461): `b = -λ`, so `λ ↓ λ_c` is `b ↑ b_c`. The paper has `b > 0`, that is `λ < 0`; since `b_c > 0` (Proposition 5.10) this is true for all `λ` close to
  `λ_c`, so it need not be written.

A statement that is uniform in further data (a length in a compact interval, a source in a bounded set) has these quantifiers INSIDE `P`; a statement whose range of masses
and sides depends on them has the quantifiers outside.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- The statement `P lam n` on the mass `lam` and the side `n` holds *close to criticality* (line 5459): there are `lam₁ > λ_c` and numbers `n₀(lam)` such that it holds
whenever `λ_c < lam < lam₁` and `n ≥ n₀(lam)` (`closeToCriticality_iff`). -/
def CloseToCriticality (ε : ℝ) (g : ℝ≥0∞) (P : ℝ → ℕ+ → Prop) : Prop :=
  ∀ᶠ q in criticalLimit ε g, P q.1 q.2

variable {ε : ℝ} {g : ℝ≥0∞} {P Q : ℝ → ℕ+ → Prop}

/-- The definition of line 5459, word by word. -/
theorem closeToCriticality_iff :
    CloseToCriticality ε g P ↔ ∃ lam₁ > criticalMass ε g, ∀ lam, criticalMass ε g < lam → lam < lam₁ → ∃ n₀ : ℕ+, ∀ n ≥ n₀, P lam n := by
  rw [CloseToCriticality, eventually_criticalLimit_iff]
  constructor
  · rintro ⟨l, hl, n₀, H⟩
    exact ⟨l, hl, fun lam h1 h2 => ⟨n₀ lam, H lam h1 h2⟩⟩
  · rintro ⟨l, hl, H⟩
    have key : ∀ lam, ∃ n₀ : ℕ+, criticalMass ε g < lam → lam < l → ∀ n ≥ n₀, P lam n := fun lam => by
      by_cases h : criticalMass ε g < lam ∧ lam < l
      · obtain ⟨n₀, hn₀⟩ := H lam h.1 h.2
        exact ⟨n₀, fun _ _ => hn₀⟩
      · exact ⟨1, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
    choose n₀ hn₀ using key
    exact ⟨l, hl, n₀, hn₀⟩

/-- "Finitely many such statements hold together close to criticality" (line 5460). -/
theorem CloseToCriticality.and (hP : CloseToCriticality ε g P) (hQ : CloseToCriticality ε g Q) :
    CloseToCriticality ε g fun lam n => P lam n ∧ Q lam n :=
  Eventually.and hP hQ

theorem CloseToCriticality.mono (hP : CloseToCriticality ε g P) (h : ∀ lam n, P lam n → Q lam n) : CloseToCriticality ε g Q :=
  Eventually.mono hP fun _ hq => h _ _ hq

instance criticalLimit_neBot (ε : ℝ) (g : ℝ≥0∞) : NeBot (criticalLimit ε g) := by
  refine ⟨fun h => ?_⟩
  have h' : ∀ᶠ q in criticalLimit ε g, (fun _ : ℝ × ℕ+ => False) q := by simp [h]
  rw [criticalLimit, eventually_curry_iff] at h'
  obtain ⟨-, h''⟩ := h'.exists
  exact h''.exists.elim fun _ h => h

/-- A statement that holds close to criticality is not vacuous: it is true for some mass above `λ_c`, as close to it as one likes, and some side, as large as one likes. -/
theorem CloseToCriticality.exists (hP : CloseToCriticality ε g P) {lam₂ : ℝ} (h₂ : criticalMass ε g < lam₂) (m : ℕ+) :
    ∃ (lam : ℝ) (n : ℕ+), criticalMass ε g < lam ∧ lam < lam₂ ∧ m ≤ n ∧ P lam n := by
  obtain ⟨l, hl, H⟩ := closeToCriticality_iff.1 hP
  obtain ⟨lam, h1, h2⟩ := exists_between (lt_min hl h₂)
  obtain ⟨n₀, hn₀⟩ := H lam h1 (h2.trans_le (min_le_left _ _))
  exact ⟨lam, max n₀ m, h1, h2.trans_le (min_le_right _ _), le_max_right _ _, hn₀ _ (le_max_left _ _)⟩

/-- Convergence in the critical limit (line 5460), word by word: "for every `η > 0`, its distance to the limit is at most `η` close to criticality". -/
theorem tendsto_criticalLimit_iff {E : Type*} [PseudoMetricSpace E] {F : ℝ → ℕ+ → E} {a : E} :
    Tendsto (fun q : ℝ × ℕ+ => F q.1 q.2) (criticalLimit ε g) (𝓝 a) ↔
      ∀ η : ℝ, 0 < η → CloseToCriticality ε g fun lam n => dist (F lam n) a ≤ η :=
  Metric.nhds_basis_closedBall.tendsto_right_iff

end Phi44Eps
