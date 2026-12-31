/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7) and the helper files Family and Fraction in
`Formal`; nothing is copied from them.
-/
import YMFlowBridge.Defs.Read
import Family

/-!
# T1–T3. The supply, the drift choice and the arithmetic of the parameters

The choices themselves (the order `p, B₁, B₂, b, r, R₀, c, C, C_j, h_*, B₀, F, β_*, L₀, δ₀`) are made in the
assembly `Bridge/Assembly.lean`, in that order; these statements give what each choice needs.

* `T1` — "∃ p : Sheet G, p.first = 4 ∧ p.kernel.penalty = 1 ∧ ∃ B₁ : ℕ, ∀ L : Side, B₁ ≤ L.val →
  Odd L.val → ∀ B₀ : ℝ, ∃ F : PrefixFamily p L, B₀ ≤ F.bar."
* `T2` — "∀ ε > 0, ∃ B₂, ∀ L ≥ B₂, (p.profile p.first).drift ≤ ε · κ log L."
* `T3` — "β_* ≥ 3 and L₀ ∈ 4ℕ. For n ≥ 1 and L ∈ L₀bⁿℕ, the period index
  v = L/(4bⁿ) − F.M − 1 is a natural number with (F.levels n).S.period v = L/bⁿ. For m ≤ n,
  H(F.levels n)(n − m) = h_m." The last sentence is the field `PrefixFamily.hat`; the statement keeps the period
  and the sides. Here `L'` is `L/bⁿ`.
-/

noncomputable section

namespace Bridge

open YM YM.RG YM.RG.Supply

/-- **T1. Supply with a bar floor**: a sheet with first smoothing index four and penalty one,
and a floor `B₁` for the block factor, such that every odd block factor above the floor has prefix families with
an arbitrarily large bar. The bar floor `B₀` is quantified after the block factor. -/
def T1.Stmt (n : ℕ) : Prop :=
  ∃ p : Sheet (G n), p.first = 4 ∧ p.kernel.penalty = 1 ∧
    ∃ B₁ : ℕ, ∀ L : Lattice.Side, B₁ ≤ L.val → Odd L.val → ∀ B₀ : ℝ,
      ∃ F : HS.PrefixFamily p L, B₀ ≤ F.bar

/-- **T2. Drift choice**: the absolute drift of the first stage is at most `ε κ log L` for
all large block factors. -/
def T2.Stmt (n : ℕ) : Prop :=
  ∀ p : Sheet (G n), ∀ ε : ℝ, 0 < ε → ∃ B₂ : ℕ, ∀ L : Lattice.Side, B₂ ≤ L.val →
    (p.profile p.first).drift ≤ ε * ((G n).slopeConstant * Real.log L.val)

/-- The period floor `L₀ = max(20, 4(F.M+1))` of a prefix family. -/
def periodFloor {n : ℕ} {p : Sheet (G n)} {b : Lattice.Side} (F : HS.PrefixFamily p b) : ℕ :=
  max 20 (4 * (F.M + 1))

/-- **T3. Arithmetic of the parameters**: `L₀ = max(20, 4(F.M+1))` is a positive multiple of
four, and for every depth `nn` and every multiple `L'` of `L₀` there is a period index `v` with period `L'`, whose
torus at native level `i ≤ nn` has side `bⁱ L'`. -/
def T3.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)) (b : Lattice.Side) (F : HS.PrefixFamily p b),
    0 < periodFloor F ∧ 4 ∣ periodFloor F ∧
      ∀ (nn : ℕ) (L' : ℕ+), periodFloor F ∣ (L' : ℕ) →
        ∃ v : ℕ, (((F.levels nn).S.period v : ℕ+) : ℕ) = L' ∧
          ∀ i, i ≤ nn → (((F.levels nn).S.side i v : ℕ+) : ℕ) = b.val ^ i * L'

end Bridge
