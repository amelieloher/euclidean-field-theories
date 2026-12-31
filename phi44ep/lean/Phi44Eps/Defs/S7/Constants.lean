module

public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The constants of the paper: `C_w`, `δ`, `g_w`, `R_*`, and the order in which they are chosen

Paper `paper/phi44eps.tex`, lines 1996–2008 (Definition 7.6), 2077–2087 (the order), 2726, 4781–4788 (they are fixed once for the paper), 5045.

The paper chooses, in this order,
`C_w` and all absolute constants; then `δ`; then `g_w`; then `R_*`; then `ε_*`.
Each number may depend on those before it and on nothing after it. Every condition that the paper puts on these numbers has the form "`C_w` is large", "`δ` is small",
"`g_w` is small depending on `δ`", "`R_*` is large depending on `δ`, `g_w`", "`ε_*` is small depending on all of them" (lines 2055, 2253, 2726, 4784, 4788). So a
statement is written for all numbers that satisfy such conditions, and finitely many statements hold together for one choice of the numbers. In Lean this is Mathlib's
"eventually" (`∀ᶠ`), nested in the order of the paper. The form of a statement of Sections 8 to 20 is

  `∀ᶠ Cw in atTop, ∃ C c, 0 < c ∧ ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε, 0 < ε → ε < εstar → … K.Rstar … IsWeak K ε g lam R … C … c …`

* A constant that does not depend on `δ`, `g_w`, `R_*` (all of Sections 7, 9, and 13 up to line 4781) stands before `ForStaticConstants`, as above.
* A constant that may depend on `δ`, `g_w`, `R_*` (after line 4788, and where a statement of Section 8 compares with the length `R_*`) stands after `fun K =>`, before
  `εstar`.
* `ε_*` is not in the structure: it occurs in the paper only as the end of the range of `ε`. The clause `∃ εstar > 0, ∀ ε < εstar` is the same as
  "for all sufficiently small `ε_*`, for all `ε < ε_*`". Constants chosen between `R_*` and `ε_*` (Sections 16 to 20: `Λ`, `ḡ`, `s₀`, …) stand between `K` and `εstar`.
* `C_w` is a parameter, and a statement holds for all sufficiently large `C_w`. The weak region grows with `C_w`, Theorem 7.8 gives it for every large `C_w`, and all
  constants of later statements may depend on `C_w`.

The absolute length `r₁` of Theorem 7.8(iv) stands after `C_w` and before all other absolute constants: `∀ᶠ Cw in atTop, ∀ᶠ r₁ in atTop, ∃ C c, 0 < c ∧ ForStaticConstants Cw fun K => …`. The paper chooses some of the constants before `r₁`; here
they may depend on it, which is harmless, as all are absolute.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Phi44Eps

/-- The four numbers that are fixed once for the whole paper: the constant `C_w` of the weak region (line 2008), the width `δ` of the strip `|y_R - 1| ≤ δ`, the largest
coupling `g_w` of the weak region (line 1998) and the length `R_*` (line 2055). -/
@[ext]
structure StaticConstants where
  /-- The constant `C_w` of Definition 7.6. -/
  Cw : ℝ
  /-- The width `δ` of the strip `|y_R - 1| ≤ δ`. -/
  δ : ℝ
  /-- The largest coupling `g_w` of the weak region. -/
  gw : ℝ
  /-- The length `R_*` at which the first induction starts. -/
  Rstar : ℝ

/-- `P` holds for all sufficiently small `δ > 0`, then for all sufficiently small `g_w > 0` depending on `δ`, then for all sufficiently large `R_*` depending on `δ` and
`g_w` (lines 2055, 2081, 4784–4788), at the given `C_w`. -/
def ForStaticConstants (Cw : ℝ) (P : StaticConstants → Prop) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ gw in 𝓝[>] (0 : ℝ), ∀ᶠ Rstar in atTop, P ⟨Cw, δ, gw, Rstar⟩

/-! ### Rules for the use of `ForStaticConstants` -/

theorem ForStaticConstants.mono {Cw : ℝ} {P Q : StaticConstants → Prop} (h : ForStaticConstants Cw P) (hPQ : ∀ K, K.Cw = Cw → P K → Q K) :
    ForStaticConstants Cw Q :=
  Eventually.mono h fun _ h1 => h1.mono fun _ h2 => h2.mono fun _ h3 => hPQ _ rfl h3

/-- Two statements hold together for one choice of the constants. -/
theorem ForStaticConstants.and {Cw : ℝ} {P Q : StaticConstants → Prop} (hP : ForStaticConstants Cw P) (hQ : ForStaticConstants Cw Q) :
    ForStaticConstants Cw fun K => P K ∧ Q K := by
  filter_upwards [hP, hQ] with δ h1 h2
  filter_upwards [h1, h2] with gw h3 h4
  filter_upwards [h3, h4] with Rstar h5 h6
  exact ⟨h5, h6⟩

/-- The conditions that the paper puts on `δ`, `g_w`, `R_*` hold: `0 < δ ≤ δ₀`, `0 < g_w ≤ G(δ)` and `R_* ≥ r(δ, g_w)`, for given `δ₀ > 0`, `G > 0` and `r`. For
example `δ ≤ min(c₂²/4, 1/400)` and `g_w ≤ c₁δ²` (e.magn.delta, line 4784). -/
theorem forStaticConstants_bounds (Cw : ℝ) {δ₀ : ℝ} (hδ : 0 < δ₀) {G : ℝ → ℝ} (hG : ∀ δ, 0 < δ → 0 < G δ) (r : ℝ → ℝ → ℝ) :
    ForStaticConstants Cw fun K => (0 < K.δ ∧ K.δ ≤ δ₀) ∧ (0 < K.gw ∧ K.gw ≤ G K.δ) ∧ r K.δ K.gw ≤ K.Rstar := by
  filter_upwards [Ioc_mem_nhdsGT hδ] with δ h1
  filter_upwards [Ioc_mem_nhdsGT (hG δ h1.1)] with gw h2
  filter_upwards [eventually_ge_atTop (r δ gw)] with Rstar h3
  exact ⟨h1, h2, h3⟩

/-- There are constants for which the statement holds: a main theorem follows from its form with `ForStaticConstants`. -/
theorem ForStaticConstants.exists {Cw : ℝ} {P : StaticConstants → Prop} (h : ForStaticConstants Cw P) : ∃ K : StaticConstants, K.Cw = Cw ∧ P K := by
  obtain ⟨δ, h1⟩ := Eventually.exists h
  obtain ⟨gw, h2⟩ := h1.exists
  obtain ⟨Rstar, h3⟩ := h2.exists
  exact ⟨⟨Cw, δ, gw, Rstar⟩, rfl, h3⟩

end Phi44Eps
