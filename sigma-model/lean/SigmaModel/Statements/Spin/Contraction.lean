module

public import SigmaModel.Defs.Spin.Auxiliary
public import SigmaModel.Defs.Spin.Amplitude
public import SigmaModel.Statements.Spin.Harmonic
public import SigmaModel.Statements.Spin.Chart
public import SigmaModel.Statements.Spin.Pairings

/-!
# Contraction at a fixed centre

l.spin.contraction/i and /ii (L3420–L3432, L3439–L3500). The corrected statement removes the
period margin. The constants selecting L and J precede the degree. The corrected statement is
used through the zero-mass row bound in `TraceRows`.
-/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

noncomputable section

/-- A deterministic regular chart used for contraction at one step. -/
def SpinStepChart {L r n : ℕ} [NeZero L] (φ : ℝ → ℝ) (A : ℕ → ℝ)
    (F : FormClass) (c C b : ℝ) (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ)
    (D : SpinAuxiliary L r n) (O : StepOps Lattice Lattice) (a : ℝ := 1) : Prop :=
  D.b = b ∧ r = spinRadius a b ∧ 1 + Real.log b / 2 ≤ D.σ ∧
  D.σ ≤ 2 * (1 + Real.log b) ∧
  ∃ (K : StepRules) (i : ℕ) (κ : Lattice → ℝ) (C₀ : Lattice → Lattice → ℝ)
    (ε ε' : EdgeCoef),
    K.grid i = ordinaryGrid φ L ∧ CoefBound (K.poly i) σpoly C_L ∧
    D.IsRealization K i A F c C κ O C₀ ε ε' d A₀

/-- l.spin.contraction/i, L3420–L3427, proof L3439–L3470.
Inputs: `SpinValue`, `SpinCutoff`, `SpinChartShift`, `Prediction`,
the Gaussian moments and `Bg.HarmonicZonal`. The conclusion specifies the
continuation only through its values on good outputs. -/
def SpinCentredContraction.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ), IsBump φ →
    ∀ (A : ℕ → ℝ) (F : FormClass) (c C : ℝ), 0 < c → 0 < C →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∃ J : ℝ, 1 ≤ J ∧
    ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
    ∀ (l : ℕ) (K : ℝ), 1 ≤ l → 0 < K →
    ∃ (C' b₀ : ℝ), 0 < C' ∧ 1 < b₀ ∧
    ∀ (b b' : ℝ), b₀ ≤ b → b₀ ≤ b' → |b' - b| ≤ K →
    ∀ (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
    SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
    let g := ordinaryGrid φ L
    ∀ o : Lattice,
    let S := spinWindow o (spinRadius 1 b)
    let S' := spinWindow (g.index o) (spinRadius 1 b')
    ∀ (x : S) (Y : S'), x.1 = o → Y.1 = g.index o →
    ∀ (p : Lattice → ℝ), StarLe c (g.index o) p C → HasSum p 1 →
    let G := spinLinear (n := n) l (spinSharp Y (spinRadius 1 b') p)
    ∀ f : (S → Amb n) → Tensor n l, SpinTestNear b f → SpinEquivariant f →
      (∀ e : Sph n, f (fun _ => e) = 0) →
    let f₀ := fun q => spinChordCutoff (Bg.descendingCutoff 1 2) b q • f q
    let Q := D.predictOn g o Y f₀
    let N := spinSemi x b J 6 f
    let N₁ := spinSemi x b J 10 (spinParallel x f)
    ∃ (a : ℝ) (f' : (S' → Amb n) → Tensor n l),
      (∀ e : Sph n, Q (fun _ => e) = a • harmonic l e) ∧
      SpinTestNear b' f' ∧ SpinEquivariant f' ∧
      (∀ V : Config S' n, spinGood b' 3 V →
        f' (Bg.ambientConfig V) = Q V - a • G (Bg.ambientConfig V)) ∧
      ENNReal.ofReal |a| ≤ ENNReal.ofReal C' * (N₁ + ENNReal.ofReal (spinNoise b) * N) ∧
      spinSemi Y b' J 6 f' ≤ N / 3 ∧
      spinSemi Y b' J 10 (spinParallel Y f') ≤ N₁ / 3 + ENNReal.ofReal (C' * spinNoise b) * N

/-- l.spin.contraction/ii, L3428–L3431, proof L3472–L3500.
Inputs: `SpinConnectedPairings`, `SpinChartShift`, `SpinLinear`,
`Bg.HarmonicChartTrace`, and the expansion of the chart action.
The next row is the actual row composed with the predictor. -/
def SpinContractionSource.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ), IsBump φ →
    ∀ (A : ℕ → ℝ) (F : FormClass) (c C : ℝ), 0 < c → 0 < C →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
    ∀ (J K : ℝ), 1 ≤ J → 0 < K → ∀ (l : ℕ), 1 ≤ l →
    ∃ (C' b₀ : ℝ), 0 < C' ∧ 1 < b₀ ∧
    ∀ (b b' : ℝ), b₀ ≤ b → b₀ ≤ b' → |b' - b| ≤ K →
    ∀ (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
    SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
    let g := ordinaryGrid φ L
    ∀ o : Lattice,
    let S := spinWindow o (spinRadius 1 b)
    let S' := spinWindow (g.index o) (spinRadius 1 b')
    ∀ (x : S) (Y : S'), x.1 = o → Y.1 = g.index o →
    ∀ p : Lattice → ℝ, StarLe c o p C → HasSum p 1 →
    let p' := fun y => ∑' z, p z * O.pred z y
    StarLe c (g.index o) p' C → HasSum p' 1 →
    let G := spinLinear (n := n) l (spinSharp x (spinRadius 1 b) p)
    let G' := spinLinear (n := n) l (spinSharp Y (spinRadius 1 b') p')
    let v := ∑' x, ∑' y, p x * O.cov x y * p y
    let a := 1 - spinEigenvalue n l * spinNoise b ^ 2 * v / 2
    ∃ E : (S' → Amb n) → Tensor n l, SpinTestNear b' E ∧ SpinEquivariant E ∧
      (∀ V : Config S' n, spinGood b' 3 V →
        E (Bg.ambientConfig V) = D.predictOn g o Y G V - a • G' (Bg.ambientConfig V)) ∧
      ∀ V : Config S' n, spinGood b' 3 V →
        let R := ENNReal.ofReal (C' * spinNoise b ^ 3)
        let W := spinSize Y b' J V
        let V₀ := Bg.ambientConfig V
        (ENNReal.ofReal ‖E V₀‖ +
            ENNReal.ofReal (|spinParallel Y E V₀| / spinNoise b)) / W ^ 6 +
          spinSemi Y b' J 6 E +
          spinSemi Y b' J 6 (spinParallel Y E) / ENNReal.ofReal (spinNoise b) ≤ R

end

end SigmaModel

