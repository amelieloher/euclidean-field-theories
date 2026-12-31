/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7) and the helper file Family in
`Formal`; nothing is copied from them.
-/
import YMFlowBridge.Statements.Admissible
import YMFlowBridge.Defs.Multiplier

/-!
# T10.2b in four parts: the symbol, Parseval, the cubic estimate, the comparison of forms

A-correspondence.tex:178-192 proves part (ii) of Definition d.admissible for `W` in three steps: the second
derivative at the flat field has a Fourier multiplier (:178-186, "Hence $\hat K(k)$ is the average over the
symmetries of ..."), the multiplier is close to `K̂₀` (:188-190), and the multiplier lies between two multiples of
`K̂₀` (:192, "Hence $\hat K(k)$ lies between $\nf\lambda2$ times $\hat K_0(k)$ and $C$ times $\hat K_0(k)$, which is the
first part of~(ii)"); the passage from symbols to quadratic forms is Parseval's identity. The four statements below
are these steps; the multiplier `wMult` is defined in `Bridge/Defs/Multiplier.lean`.

* `T10_2b1` — the symbol of the second derivative of `W` is `wMult` (the multiplier identity);
* `T10_2b2` — Parseval: a pointwise comparison of the symbol with `K̂₀` gives the comparison of the quadratic forms
  with `‖curl A‖²`; this is a statement about the Core's `LocalTerms` only;
* `T10_2b3` — the cubic estimate `|wMult(k) - K̂₀(k)| ≤ C|k|³`;
* `T10_2b4` — the pointwise comparison `c K̂₀(k) ≤ wMult(k) ≤ C K̂₀(k)` of Hermitian forms.

`T10_2b.of_parts` proves in Lean that the four give `T10_2b.Stmt`.
-/

noncomputable section

namespace Bridge

open YMFlow MeasureTheory YM YM.RG YM.RG.Supply YM.Wilson

/-- **T10.2b1. The multiplier identity** (A-correspondence.tex:178-186): for every family of local terms with
`a_X = aCore u.path u.clip α`, `α = u.beta`, the Fourier symbol of the scalar part of its second derivative at the
flat field is `wMult u.path u.clip α`. (Proof: `W.kernel(e,e')` is the sum over the translates of the scalar second
derivative of one site, because the `a_X` group the terms of `wSite`; at the flat field the derivative of a
transported curvature is `curl A` at its plaquette (`leading_curvature`, the transport is the identity), `chord²/2`
has second derivative `|curl A(p)|²` (T0c, T0d), the cubic and quartic atoms do not contribute, and the scalar part of
a quadratic atom is `loopTrace / dim` by the orthonormality of the colour coordinates (T0c); the series converge
absolutely by `Lives.valid.paths`; the symbol of a sum over translates is the form of one site on plane waves.) -/
def T10_2b1.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)) (b : Lattice.Side) (c : ℝ) (Cj : ℕ → ℝ) (F : HS.PrefixFamily p b) (nn v i : ℕ)
    (u : Rep (G n) ((F.levels nn).S.side i v)) (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)),
    Coarse F nn v i u w →
    ∀ W : LocalTerms (n + 2) c Cj, W.a = aCore u.path u.clip u.beta →
      ∀ k : Dir → ℝ, W.symbol k = wMult u.path u.clip u.beta k

/-- **T10.2b2. Parseval** (sections/06-linear.tex:19-21; A-correspondence.tex:192): for every family of local terms on
`ℤ⁴`, if its symbol lies between `c'` and `C'` times `K̂₀` as Hermitian forms at every `k`, then its quadratic form lies
between `c'` and `C'` times `‖curl A‖²` on finitely supported real fields. (Proof: the kernel is translation invariant
and symmetric; for finitely supported `A`, `⟨A, KA⟩ = (2π)⁻⁴ ∫ Â(k)* K̂(k) Â(k) dk` over `[-π, π]⁴` with
`Â(k)_i = Σ_x A(x,i) e^{-ik·x}`, the exchange of the series and the integral by `summable_symbol_row`, and the same
for `curl* curl`, whose symbol is `K̂₀`.) -/
def T10_2b2.Stmt : Prop :=
  ∀ (N : ℕ) (c : ℝ) (Cj : ℕ → ℝ) (W : LocalTerms N c Cj) (c' C' : ℝ),
    (∀ (k : Dir → ℝ) (z : Dir → ℂ),
      c' * hform (symbolK0 k) z ≤ hform (W.symbol k) z ∧ hform (W.symbol k) z ≤ C' * hform (symbolK0 k) z) →
    ∀ A : Link ℤ →₀ ℝ, c' * curlSq A ≤ W.kernel.quad A ∧ W.kernel.quad A ≤ C' * curlSq A

/-- **T10.2b3. The cubic estimate** (A-correspondence.tex:188-190): for large bars, `|wMult(k) - K̂₀(k)| ≤ C|k|³`
for every `k`, with the largest entry of the matrix and the largest coordinate of `k`. (Proof: on a plane wave the
curl at a plaquette of orientation `q` is a phase times `ĉ_q(k) z`, `|ĉ(k)| ≤ C|k|`; `metric_zero` gives
`λ 1 + Φ̂(0)* Φ̂(0) = 1`, the weights of `Lives.valid.paths.rows` give `|Φ̂(k) - Φ̂(0)| ≤ C|k|`; `loop_jets` removes
the constant and linear terms of the Fourier sum of the quadratic atoms, so that it is at most `C Λ |k|²`, and
`Λ ≤ α` by T10.1; this gives `C|k|³` for `|k| ≤ 1`, and for `|k| ≥ 1` both matrices are bounded.) -/
def T10_2b3.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side, ∃ (C₃ h₃ : ℝ),
    ∀ C : ℝ, C₃ ≤ C → ∀ F : HS.PrefixFamily p b, h₃ ≤ F.bar → ∀ (nn v i : ℕ)
      (u : Rep (G n) ((F.levels nn).S.side i v)) (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)),
      Coarse F nn v i u w →
      ∀ k : Dir → ℝ, mnorm (wMult u.path u.clip u.beta k - symbolK0 k) ≤ C * ‖k‖ ^ 3

/-- **T10.2b4. The comparison of the multiplier with `K̂₀`** (A-correspondence.tex:192): for large bars, at every
`k`, the Hermitian form of `wMult(k)` lies between `c` and `C` times that of `K̂₀(k)`, for every smaller `c > 0`
and larger `C`. (Proof: on a plane wave, the average over the symmetries of `Σ_q |curl A(0,q)|²` is the form of
`K̂₀`; the plaquette terms give `λ` times it with `λ = clip.direct > 0`, the rows are nonnegative and at most
`C` times it by `Lives.valid.paths.rows`, and the quadratic atoms at most `2 Λ / α` times it by
`Lives.valid.paths.two`; T10.1 with `ε = λ/4` gives `2 Λ/α ≤ λ/2`.) -/
def T10_2b4.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side, ∃ (c₄ C₄ h₄ : ℝ), 0 < c₄ ∧
    ∀ (c C : ℝ), 0 < c → c ≤ c₄ → C₄ ≤ C → ∀ F : HS.PrefixFamily p b, h₄ ≤ F.bar → ∀ (nn v i : ℕ)
      (u : Rep (G n) ((F.levels nn).S.side i v)) (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)),
      Coarse F nn v i u w → ∀ (k : Dir → ℝ) (z : Dir → ℂ),
        c * hform (symbolK0 k) z ≤ hform (wMult u.path u.clip u.beta k) z ∧
          hform (wMult u.path u.clip u.beta k) z ≤ C * hform (symbolK0 k) z

/-- T10.2b follows from T10.2b1 to T10.2b4: rewrite the symbol of `W` by T10.2b1, then the first part of
`SecondDerivBounds` is T10.2b2 applied to the comparison T10.2b4, and the second part is T10.2b3. -/
theorem T10_2b.of_parts {n : ℕ} (h1 : T10_2b1.Stmt n) (h2 : T10_2b2.Stmt) (h3 : T10_2b3.Stmt n)
    (h4 : T10_2b4.Stmt n) : T10_2b.Stmt n := by
  intro p hp b
  obtain ⟨C₃, h₃, H3⟩ := h3 p hp b
  obtain ⟨c₄, C₄, h₄, hc₄, H4⟩ := h4 p hp b
  refine ⟨c₄, max C₃ C₄, max h₃ h₄, hc₄, ?_⟩
  intro c C Cj hc hC F hF nn v i u w hu W hW
  have hsym := h1 p b c Cj F nn v i u w hu W hW
  refine ⟨h2 (n + 2) c Cj W c C (fun k z => ?_), fun k => ?_⟩
  · rw [hsym k]
    exact H4 c C W.c_pos hc ((le_max_right _ _).trans hC) F ((le_max_right _ _).trans hF) nn v i u w hu k z
  · rw [hsym k]
    exact H3 C ((le_max_left _ _).trans hC) F ((le_max_left _ _).trans hF) nn v i u w hu k

end Bridge
