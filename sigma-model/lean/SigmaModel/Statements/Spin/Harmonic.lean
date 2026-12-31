module

public import SigmaModel.Defs.Spin.Harmonic
public import SigmaModel.Statements.Obs.Trace
public import SigmaModel.Statements.Bg.Gauss.FlatCutoff

/-!
# Centred harmonic tests

e.spin.linear, e.spin.value and u.s89.cutoff (L3389–L3416).
The planar mass and the weighted row bound come from `TraceRows`.
The pointwise estimates apply to finite lifted windows with any centres.
-/

@[expose] public section

open scoped ContDiff
open scoped ENNReal

namespace SigmaModel

/-- e.spin.linear, L3389–L3393. Input: `TraceRows`, `Bg.Harmonics` and the fixed selector.
The two bounds concern a unit velocity at site y and the chord of the unnormalized mean. -/
def SpinLinear.Stmt : Prop :=
  ∀ n l : ℕ, 3 ≤ n → 1 ≤ l → ∀ a B : ℝ, 0 < a → 0 < B →
    ∃ (c C b₀ : ℝ), 0 < c ∧ 0 < C ∧ 1 < b₀ ∧
      ∀ (b : ℝ), b₀ ≤ b → ∀ (o : Lattice) (p : Lattice → ℝ),
        StarLe a o p B → HasSum p 1 →
        let r := spinRadius 1 b
        let S := spinWindow o r
        ∀ o' : S, o'.1 = o →
          let p' := spinSharp o' r p
          let G := spinLinear (n := n) l p'
          ∀ q : Config S n,
            (∀ y : S, spinSiteDeriv G q y ≤
              ENNReal.ofReal (C * Real.exp (-c * euclNorm (y.1 - o)))) ∧
            (spinGood b 3 q →
              ‖(∑ y, p' y • (q y : Amb n)) - q o'‖ ≤ C * spinNoise b * Real.log b ^ 2)

/-- e.spin.value, L3395–L3404. Deterministic estimate along the graph-chart path.
Input: `Bg.SphereGraphChart`. Fixing the pole suffices, so equivariance is unnecessary
for this estimate. The relation compares extended numbers, including when F has zero seminorm. -/
def SpinValue.Stmt : Prop :=
  ∀ (m : ℕ) (J : ℝ), 1 ≤ J → ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
    ∀ (n : ℕ) (b : ℝ), b₀ ≤ b → ∀ o : Lattice,
    let S := spinWindow o (spinRadius 1 b)
    ∀ (o' : S), o'.1 = o →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : (S → Amb n) → E), SpinTestNear b F → (∀ e : Sph n, F (fun _ => e) = 0) →
      ∀ q : Config S n, spinGood b 3 q →
        ENNReal.ofReal ‖F (Bg.ambientConfig q)‖ ≤
          ENNReal.ofReal C * spinSize o' b J q ^ (m + 1) * spinSemi o' b J m F

/-- u.s89.cutoff, L3406–L3416. Inputs: `SpinValue`, `Bg.HorizontalGenerator`,
and the flat cutoff. The output is C¹ near every spin configuration, hence measurable
on the spin product. Both estimates include the derivative at the centre. -/
def SpinCutoff.Stmt : Prop :=
  ∀ (n l m : ℕ), 3 ≤ n → 1 ≤ l →
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      (∀ x ≤ 1, χ x = 1) → (∀ x ≥ 2, χ x = 0) →
    ∀ J : ℝ, 1 ≤ J → ∃ (C b₀ : ℝ) (K : ℕ), 0 < C ∧ 1 < b₀ ∧
      ∀ (b : ℝ), b₀ ≤ b → ∀ o : Lattice,
        let S := spinWindow o (spinRadius 1 b)
        ∀ o' : S, o'.1 = o →
          ∀ F : (S → Amb n) → Tensor n l, SpinTestNear b F → SpinEquivariant F →
            (∀ e : Sph n, F (fun _ => e) = 0) →
            let F' := fun q => spinChordCutoff χ b q • F q
            (∃ U : Set (S → Amb n), IsOpen U ∧ ContDiffOn ℝ 1 F' U ∧
              ∀ q : Config S n, Bg.ambientConfig q ∈ U) ∧
            ∀ q : Config S n,
              ENNReal.ofReal ‖F' (Bg.ambientConfig q)‖ +
              ENNReal.ofReal (spinNoise b) * ∑ y, spinSiteDeriv F' q y ≤
                ENNReal.ofReal (C * (1 + Real.log b) ^ K) * spinSemi o' b J m F

end SigmaModel
