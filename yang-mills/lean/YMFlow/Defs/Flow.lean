/-
The parametrisation of the sides by `L = bⁿ L'` follows OpenAI's `StepData` (`YM/RG/Block.lean`,
`sizes : f.val = c.val * patch.L.val`; Apache License 2.0); no code is copied from there.
-/
module

public import YMFlow.Defs.BlockAverage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The sequence of blocked fields: sides, the numbers `h_m`, the laws `μ_m` where `U_m` is defined

sections/02-construction.tex:81-86: "Let $\kappa=11N^2/(12\pi^2)$ as before, and let $\beta_*\ge3$ and
$L_0\in4\mathbb N$ be numbers which depend only on~$N$. Let $n\ge1$, let the side~$L$ be a multiple
of~$L_0b^n$, and let $h_m\coloneqq\beta_*+\kappa(n-m)\log b$, $0\le m\le n$. We start with a field
$U_0$ with Wilson's law~\eqref{e.wilson}, where $h_0/2\le\beta\le2h_0$, and we let
$\beta_0\coloneqq\beta$. Suppose that $U_m$ and $\beta_m$ have been defined for some $m<n$. If
$h_m/2\le\beta_m\le2h_m$, then $U_{m+1}$ is the block average of~$U_m$ with parameter~$\beta_m$, and
the number $\beta_{m+1}$ is chosen as in the axiom. Otherwise the sequence ends with~$U_m$."

The side is `L = bⁿ L'` (`L'` the residual side, a multiple of `L₀`), so the torus of `U_m` has
side `b^{n-m} L'`, and `side m = b · side (m+1)` is a lemma. The law `μ_m` takes a proof that `U_m`
is defined; it has no value elsewhere.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow

variable {N : ℕ}

/-- The constant `κ = 11 N² / (12 π²)` (sections/01-results.tex:41, sections/02-construction.tex:81). -/
def kappa (N : ℕ) : ℝ := 11 * (N : ℝ) ^ 2 / (12 * Real.pi ^ 2)

/-- The number `h_m = β_* + κ (n - m) log b` (sections/02-construction.tex:83), for `0 ≤ m ≤ n`. -/
def hseq (N b : ℕ) (βstar : ℝ) (n m : ℕ) : ℝ :=
  βstar + kappa N * ((n : ℝ) - m) * Real.log b

/-- The side `b^{n-m} L'` of the torus of `U_m` (sections/01-results.tex:34, "The field $U_m$ lives on a torus
of side $L/\ell_m$"), with `L = bⁿ L'`. -/
def sideAt (b : ℕ) (hb : 0 < b) (n : ℕ) (L' : ℕ+) (m : ℕ) : ℕ+ :=
  ⟨b ^ (n - m) * L', Nat.mul_pos (Nat.pow_pos hb) L'.pos⟩

/-- `side m = b · side (m+1)` for `m < n`. -/
theorem sideAt_succ (b : ℕ) (hb : 0 < b) {n m : ℕ} (L' : ℕ+) (h : m < n) :
    ((sideAt b hb n L' m : ℕ+) : ℕ) = b * sideAt b hb n L' (m + 1) := by
  simp only [sideAt, PNat.mk_coe]
  have : n - m = (n - (m + 1)) + 1 := by omega
  rw [this, pow_succ]
  ring

/-- The field `U_m` of the sequence is defined: `m ≤ n` and `h_k/2 ≤ β_k ≤ 2h_k` for every `k < m`
(sections/02-construction.tex:86). There is no condition on `β_m` itself. -/
def Defined (N b : ℕ) (βstar : ℝ) (n : ℕ) (βs : ℕ → ℝ) (m : ℕ) : Prop :=
  m ≤ n ∧ ∀ k < m, hseq N b βstar n k / 2 ≤ βs k ∧ βs k ≤ 2 * hseq N b βstar n k

/-- If `U_{m+1}` is defined, then `m < n`. -/
theorem Defined.lt {b : ℕ} {βstar : ℝ} {n : ℕ} {βs : ℕ → ℝ} {m : ℕ}
    (h : Defined N b βstar n βs (m + 1)) : m < n := h.1

/-- If `U_{m+1}` is defined, then `U_m` is defined. -/
theorem Defined.prev {b : ℕ} {βstar : ℝ} {n : ℕ} {βs : ℕ → ℝ} {m : ℕ}
    (h : Defined N b βstar n βs (m + 1)) : Defined N b βstar n βs m :=
  ⟨by have := h.1; omega, fun k hk => h.2 k (by omega)⟩

/-- The type of the functions `Q_e` of Axiom a.average, all coarse links at once: for a fine torus of
side `Lf = b Lc`, a fine field and the random choices, a coarse field (sections/02-construction.tex:18). -/
abbrev QFun (N b : ℕ) : Type :=
  ∀ {Lc Lf : ℕ+}, (Lf : ℕ) = b * Lc → Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N)

/-- The law `μ_m` of `U_m`, defined only when `U_m` is defined: Wilson's law with `β_0` on the torus
of side `bⁿ L'`; for `m + 1`, the law of the block average of `U_m` with parameter `β_m`
(sections/02-construction.tex:86). It takes the proof `hQ` that the functions `Q` are measurable, which the
block law requires. -/
def flowLaw (b : ℕ) (hb : 0 < b) (βstar : ℝ) (Q : QFun N b)
    (hQ : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc),
      Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q h p.1 p.2)
    (n : ℕ) (L' : ℕ+) (βs : ℕ → ℝ) :
    (m : ℕ) → Defined N b βstar n βs m → Measure (Field (Torus (sideAt b hb n L' m)) (SU N))
  | 0, _ => wilsonLaw _ (βs 0)
  | m + 1, h =>
      blockLaw (sideAt_succ b hb L' h.lt) (Q (sideAt_succ b hb L' h.lt)) (hQ _) (βs m)
        (flowLaw b hb βstar Q hQ n L' βs m h.prev)

end YMFlow
