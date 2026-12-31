module

public import KPZ.Statements.Sec11.PrelimitKernel

/-! # Two-ended heights before the limit -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace KPZ

/-- **Lemma 11.2.** For
`α = δ/(2+2c_*)`, `0 < ε ≤ 1`, `M ≥ 1` and `1 ≤ p < ∞`, the weighted short-interval gain
has limiting upper `L^p` bound `C(p,ε) τ^(3δ/4)` for `0 < τ ≤ 1/ε`.
For `s < u < t`, maxima of the cut lie in `B_(M+N_T)` with `N_T` bounded in probability,
and the error tends uniformly on `B_M × B_M` to zero in probability.
If `ε ≤ t-s ≤ 1/ε` and `|s-s'| + |t-t'| ≤ τ ≤ ε/2`, the spatial modulus at distance
`τ` has limiting upper `L^p` bound `C(p,ε) M² τ^(δ/4)`.

The prelimit can have changing equation parameters and probability spaces. Both norms use
extended nonnegative suprema. The cut is stated with a.e. simultaneous attainment and
localisation for large sequence indices. The real supremum in its error has this attained
value there. The second time pair is strictly ordered by the displayed time conditions. -/
def scaled_kernel_estimates.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw δ cStar G : ℝ), 1 ≤ Cw → HasUniformGrowthBounds η Cw δ cStar G →
  ∀ (p ε : ℝ), 1 ≤ p → 0 < ε → ε ≤ 1 →
  ∃ C : ℝ, 0 < C ∧
  ∀ S : ℕ → KernelScale Cw, IsJointScaling η S →
    (∀ s τ : ℝ, 0 < τ → τ ≤ 1 / ε →
      let X := fun n ω => weightedGain (δ / (2 + 2 * cStar))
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

end KPZ
