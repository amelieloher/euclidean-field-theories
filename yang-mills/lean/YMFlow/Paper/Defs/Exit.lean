module

public import YMFlow.M1.Defs.FlowData
public import YMFlow.Defs.Scales

/-!
# The exit data shared by the main theorems

The paper, sections/01-results.tex:44 ("Let $M$ be the largest integer with $\ell_M\le R_e$. We call
the sides~$L$ which are multiples of $L_1\ell_M$ \emph{allowed}") and the corollary c.exit with its proof
(04-energy.tex:269-326): the function `Φ`, the number of steps `n(β)` ("We choose $n$ as the smallest
integer with $h_0\ge\Phi(\beta)$", 04:302), the level `M`, the unit `L₁ = L₀ b^j` (04:315), the allowed
sides, and the histories of the construction which the theorems quantify over (the joint statement J,
section 2: "for every allowed L = bⁿL′ and every history βs with βs 0 = β given by K.step").

A history is an M1 `Flow K` (the choices `n`, `L'`, `β_1, β_2, …`, `H_m` and the admissible data of
one run of Axiom a.step); quantifying over all flows is quantifying over all histories.
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-- `Φ(x) = x - (51/121) κ log x` (04-energy.tex:281, "Let $\Phi(x)\coloneqq x-\nf{51}{121}\,\kappa\log x$").
The paper uses it on `[κ, ∞)`; the formula is total, and it is the paper's `Φ` for `x > 0` only (Lean's
`log` is `0` at `0` and even). Every statement which reads it, through `exitSteps`, asserts
`ExitSetting`, which gives `β ≥ β̄ > 0`. -/
def exitPhi (N : ℕ) (x : ℝ) : ℝ := x - 51 / 121 * kappa N * Real.log x

/-- The number of steps `n(β)`, the least `n ∈ ℕ` with `h₀ = β_* + κ n log b ≥ Φ(β)` (04-energy.tex:302,
"We choose $n$ as the smallest integer with $h_0\ge\Phi(\beta)$"; `h₀` is `hseq … n 0`,
02-construction.tex:83). Since `κ log b > 0` (`b ≥ 3`), the least such `n` is the ceiling below for every
real `β`; the formula is exact. It is the paper's `n(β)` for `β > 0` (where `Φ` is the paper's), which
every statement reading it gets from `ExitSetting`. -/
def Construction.exitSteps (K : Construction N ε) (β : ℝ) : ℕ :=
  ⌈(exitPhi N β - K.βstar) / (kappa N * Real.log K.b)⌉₊

/-- `M` is the exit level for `δ` and `β`: `ℓ_M = b^M ≤ R_e < b^{M+1}`, i.e. the largest integer with
`ℓ_M ≤ R_e` (01-results.tex:44, "Let $M$ be the largest integer with $\ell_M\le R_e$"; `R_e` is
`exitRadius N δ β`, (e.Re) 01:38-41). A predicate: such an `M` exists exactly when `R_e ≥ 1`, and it is
then unique. The same form as the Core's `CoreTheoremA`. It is the paper's level for `δ > 0` and `β > 0`
(01:42, "$\delta>0$"); for `δ ≤ 0` no `M` has the property. Every statement which quantifies over the
levels asserts `ExitSetting`, which gives `δ > 0`, `β ≥ β̄ > 0` and the existence of `M`. -/
def Construction.IsExitLevel (K : Construction N ε) (δ β : ℝ) (M : ℕ) : Prop :=
  (K.b : ℝ) ^ M ≤ exitRadius N δ β ∧ exitRadius N δ β < (K.b : ℝ) ^ (M + 1)

/-- The unit `L₁ = L₀ b^j` (04-energy.tex:315, "let $j$ be the smallest integer with
$j\ge2+\log(1/\delta)/\log b$, and let $L_1\coloneqq L_0b^j$"). In the joint statement `j` is part of the
exit data; `L₁ ℓ_M` is the Core's `Construction.sideA K j M`. -/
def Construction.exitUnit (K : Construction N ε) (j : ℕ) : ℕ+ :=
  ⟨K.L₀ * K.b ^ j, Nat.mul_pos K.L₀_pos (Nat.pow_pos (by have := K.three_le_b; omega))⟩

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- The side `L = bⁿ L'` of the torus of `U_0` of the flow (01-results.tex:50; the Core's
`sideAt … 0`). -/
abbrev sideL : ℕ+ := F.side 0

/-- The side of the flow is allowed for `j` and `M`: a multiple of `L₁ ℓ_M = L₀ b^j b^M`
(01-results.tex:44, "We call the sides~$L$ which are multiples of $L_1\ell_M$ \emph{allowed}"). -/
def IsAllowed (j M : ℕ) : Prop := ((K.sideA j M : ℕ+) : ℕ) ∣ (F.sideL : ℕ)

/-- The flow is a history for the exit data `j`, `β`, `M` of the theorems: `n = n(β)`, `β_0 = β`, and
its side is allowed (04-energy.tex:273, "let $L$ be a multiple of~$L_1\ell_M$. Then $n$ can be chosen,
depending only on~$\beta$ and~$N$"). -/
def IsExitFlow (j : ℕ) (β : ℝ) (M : ℕ) : Prop :=
  F.n = K.exitSteps β ∧ F.βs 0 = β ∧ F.IsAllowed j M

end Flow

/-- **The shared exit data** `(δ, j, β̄)` of the main theorems (01-results.tex:44, "All theorems and the
corollary of this section use the same $\delta$, $L_1$ and~$\bar\beta$").
It says: `δ > 0`, `β̄ > 0`, and for every `β ≥ β̄` the exit level `M` exists (`R_e ≥ 1`, 04:315), the
number of steps `n = n(β)` satisfies `M < n ≤ M + j` (04:322, "$M<n$ because $h_M>\beta_*=h_n$"; 04:324,
"$n-M<2+\log(1/\delta)/\log b\le j$", so that every allowed side is a multiple of `L₀ bⁿ`, as Axiom
a.step requires), and `β` lies in the range `[h₀/2, 2h₀]` of Axiom a.step (04:307, "and
$h_0/2\le\beta\le2h_0$ if $\beta$ is large").

These are the arithmetic conditions of Corollary c.exit, on the numbers alone: under them a history
exists for every allowed side (`Flow.exists_flow`; tests/ProbeB1R.lean), so that the theorems, which
quantify over histories, are not vacuous, and they are satisfiable (tests/ProbeB2R.lean). The
conclusions of c.exit about the histories (the fields `U_m` up to `M + β_M/C`, the floor `β_**` and the
band of `β_M`, `y_m > 0` and (e.clock)) are proved by the paper, not assumed: they are the predicate
`ExitAt C β_** δ j β̄` (Paper/Defs/Main.lean), which the joint statement `CoreMain` asserts for some `C`
and `β_**`. The smallness of `δ` (04:315, "$\kappa\log(1/\delta)\ge2\max\{h_*,\beta_{**}\}$", with
constants of the proof) is not part of the setting; its consequences `β_M ≥ ½ κ log(1/δ)` and
`β_M ≥ β_**` are part of `ExitAt`. -/
def Construction.ExitSetting (K : Construction N ε) (δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  0 < δ ∧ 0 < βbar ∧ ∀ β : ℝ, βbar ≤ β → ∃ M : ℕ, K.IsExitLevel δ β M ∧
    M < K.exitSteps β ∧ K.exitSteps β ≤ M + j ∧
    hseq N K.b K.βstar (K.exitSteps β) 0 / 2 ≤ β ∧ β ≤ 2 * hseq N K.b K.βstar (K.exitSteps β) 0

end YMFlow
