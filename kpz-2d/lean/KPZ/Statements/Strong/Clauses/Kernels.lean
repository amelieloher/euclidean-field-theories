module

public import KPZ.Statements.Sec11.Kernels

/-!
# Paper 2, Lemma 8.2: the rescaled kernels, with the weight `δ/3` and the `L^p` bound on `N_T`

Source: `paper-strong/sections/08-limits.tex:84–100` (`l.limit.kernels`); the proof of (i) is at
`:116`, with (e.limits.shortgain) at `:59–62`; the confinement radius `N` of (ii) is
(e.limits.N) at `:122–126`, and its `L^p` bound is stated at `:126`.

Draft-4 Lemma 11.2 (`scaled_kernel_estimates`) has (i) with the weight exponent `δ/(2+2c_*)` and
(ii) with `N_T` bounded in probability. Paper 2 has the weight `δ/3` in (i), and
`limsup_T ‖N_T‖_p < ∞` in (ii).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace KPZ.Strong

/-- **Lemma 8.2 of paper 2** (The rescaled kernels).

`paper-strong/sections/08-limits.tex:84–100`: "Let `0 < ε ≤ 1`, `M ≥ 1` and `1 ≤ p < ∞`.
(i) For `s ∈ ℝ` and `0 < τ ≤ 1/ε`,
`limsup_{T→∞} ‖sup_{x,y} |𝒢^T_{s,s+τ}(x,y)| / (1+|x|+|y|)^{δ/3}‖_p ≤ C(p,ε) τ^{3δ/4}`.
(ii) Let `s < u < t`. For large `T`, every maximiser of `z ↦ 𝓛^T_{s,u}(x,z) + 𝓛^T_{u,t}(z,y)` with
`x, y ∈ B_M` lies in `B_{M+N_T}`, where `N_T` is a random variable with `limsup_T ‖N_T‖_p < ∞`, and
`sup_{x,y ∈ B_M} |𝓛^T_{s,t}(x,y) − max_z {𝓛^T_{s,u}(x,z) + 𝓛^T_{u,t}(z,y)}| → 0` in probability.
(iii) Let `s < t` and `s' < t'` with `ε ≤ t − s ≤ 1/ε` and `|s−s'| + |t−t'| ≤ τ ≤ ε/2`. Let `ω^T`
be the supremum of `|𝓛^T_{s,t}(x,y) − 𝓛^T_{s',t'}(x',y')|` over all `x, y, x', y' ∈ B_M` with
`|x−x'| + |y−y'| ≤ τ`. Then `limsup_{T→∞} ‖ω^T‖_p ≤ C(p,ε) M² τ^{δ/4}`."

Lean form: that of Lemma 11.2 of the combined paper (`scaled_kernel_estimates.Stmt`, see its docstring), with the
exponents `δ ≤ c_* < 1/2` of the growth balances `HasUniformGrowthBounds` (paper 2: `c_* = 1/2 − δ`,
Theorem A), and with two changes:
* (i) has the weight exponent `δ/3` of paper 2 (the combined paper: `δ/(2+2c_*)`, which is larger, so the
  bound of the combined paper is weaker);
* (ii) adds `limsup_n ‖N_n‖_p < ∞` to the clauses of the combined paper (`N` a.e. measurable and bounded in
  probability, nonnegative, confining the attained maximisers). As in the paper, `p` is fixed first,
  and `N` may depend on it.

(iii) is that of the combined paper. -/
def RescaledKernels.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw δ cStar G : ℝ), 1 ≤ Cw → HasUniformGrowthBounds η Cw δ cStar G →
  ∀ (p ε : ℝ), 1 ≤ p → 0 < ε → ε ≤ 1 →
  ∃ C : ℝ, 0 < C ∧
  ∀ S : ℕ → KernelScale Cw, IsJointScaling η S →
    (∀ s τ : ℝ, 0 < τ → τ ≤ 1 / ε →
      let X := fun n ω => weightedGain (δ / 3)
        (fun x y => (S n).gain η s (s + τ) x y ω)
      (∀ᶠ n in atTop, MemLp (X n) (ENNReal.ofReal p) (S n).P) ∧
      limsup (fun n => eLpNorm (X n) (ENNReal.ofReal p) (S n).P) atTop ≤
        ENNReal.ofReal (C * τ ^ (3 * δ / 4))) ∧
    (∀ (M s u t : ℝ), 1 ≤ M → s < u → u < t →
      let f := fun n (ω : (S n).Ω) (x y z : Plane) =>
        (S n).landscape η s u x z ω + (S n).landscape η u t z y ω
      let F := fun n (ω : (S n).Ω) x y => ⨆ z : Plane, f n ω x y z
      ∃ N : (n : ℕ) → (S n).Ω → ℝ,
        IsBoundedInProbability (fun n => (S n).P) N ∧
        limsup (fun n => eLpNorm (N n) (ENNReal.ofReal p) (S n).P) atTop < ∞ ∧
        (∀ᶠ n in atTop, ∀ᵐ ω ∂(S n).P, 0 ≤ N n ω ∧
          ∀ x y : Plane, ‖x‖ < M → ‖y‖ < M →
            IsAttainedMax (f n ω x y) (F n ω x y) ∧
            ∀ z, f n ω x y z = F n ω x y → ‖z‖ < M + N n ω) ∧
        ErrorsTendToZero (fun n => (S n).P) (fun n ω =>
          ⨆ (x : Plane) (y : Plane) (_ : ‖x‖ < M ∧ ‖y‖ < M),
            ENNReal.ofReal |(S n).landscape η s t x y ω - F n ω x y|)) ∧
    ∀ M s t s' t' τ : ℝ, 1 ≤ M → ε ≤ t - s → t - s ≤ 1 / ε →
      |s - s'| + |t - t'| ≤ τ → τ ≤ ε / 2 →
      let X := fun n ω => kernelModulus M τ
        (fun x y => (S n).landscape η s t x y ω)
        (fun x y => (S n).landscape η s' t' x y ω)
      (∀ᶠ n in atTop, MemLp (X n) (ENNReal.ofReal p) (S n).P) ∧
        limsup (fun n => eLpNorm (X n) (ENNReal.ofReal p) (S n).P) atTop ≤
          ENNReal.ofReal (C * M ^ 2 * τ ^ (δ / 4))

end KPZ.Strong
