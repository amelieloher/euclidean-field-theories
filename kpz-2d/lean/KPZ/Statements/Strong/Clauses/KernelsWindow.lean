module

public import KPZ.Statements.Strong.Clauses.Kernels

/-!
# Paper 2, Lemma 8.2 (the rescaled kernels), for a window, without the growth hypothesis

Source: `paper-strong/sections/08-limits.tex:84–100` (`l.limit.kernels`).

`RescaledKernels.Stmt` takes the growth balances of Theorem A (`HasUniformGrowthBounds`) as a
premise. Here they are part of the conclusion: for every window there are exponents for which the
balances hold and the three clauses of the lemma follow.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace KPZ.Strong

/-- **Lemma 8.2 of paper 2** (The rescaled kernels), for the rescaled heights of a window
`𝔉_±(Cw)`, with no hypothesis beyond the paper's.

`paper-strong/sections/08-limits.tex:84–100`: "Let `0 < ε ≤ 1`, `M ≥ 1` and `1 ≤ p < ∞`.
(i) For `s ∈ ℝ` and `0 < τ ≤ 1/ε`,
`limsup_{T→∞} ‖sup_{x,y} |𝒢^T_{s,s+τ}(x,y)| / (1+|x|+|y|)^{δ/3}‖_p ≤ C(p,ε) τ^{3δ/4}`.
(ii) Let `s < u < t`. For large `T`, every maximiser of `z ↦ 𝓛^T_{s,u}(x,z) + 𝓛^T_{u,t}(z,y)` with
`x, y ∈ B_M` lies in `B_{M+N_T}`, where `N_T` is a random variable with `limsup_T ‖N_T‖_p < ∞`, and
`sup_{x,y ∈ B_M} |𝓛^T_{s,t}(x,y) − max_z {𝓛^T_{s,u}(x,z) + 𝓛^T_{u,t}(z,y)}| → 0` in probability.
(iii) Let `s < t` and `s' < t'` with `ε ≤ t − s ≤ 1/ε` and `|s−s'| + |t−t'| ≤ τ ≤ ε/2`. Let `ω^T`
be the supremum of `|𝓛^T_{s,t}(x,y) − 𝓛^T_{s',t'}(x',y')|` over all `x, y, x', y' ∈ B_M` with
`|x−x'| + |y−y'| ≤ τ`. Then `limsup_{T→∞} ‖ω^T‖_p ≤ C(p,ε) M² τ^{δ/4}`."

Lean form. In the paper `δ` is the exponent of Theorem A, fixed before the lemma, and the
growth balances of Theorem A hold with `c_* = 1/2 − δ`. Here, for each mollifier `η` and window
`Cw ≥ 1`, there are `δ`, `c_*` and `G` with the growth balances `HasUniformGrowthBounds η Cw δ cStar G`
(`0 < δ ≤ c_* < 1/2`, a generic `c_*`), chosen before `p` and `ε`, for which the clauses (i)–(iii)
hold; the clauses are those of `RescaledKernels.Stmt` (see its docstring for their encoding), copied
verbatim. The constant `C` depends on `p`, `ε` and also on `η` and `Cw`. -/
def RescaledKernelsWindow.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
  ∃ δ cStar G : ℝ, HasUniformGrowthBounds η Cw δ cStar G ∧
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
