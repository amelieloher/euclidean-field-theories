module

public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Defs.Obs.Free
public import SigmaModel.Statements.Bg.Sphere.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! l.loc.chords and u.s89.score (L3024-L3034, L3039-L3076). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- Spatial bond or parent chord at a level (L3024). -/
abbrev LocChord (X : TorusChain) (i : ℕ) := EdgeOf (X.Grp i) ⊕ X.Grp i

/-- The scaled chord in the finite joint history. The source index `i : Fin J` supplies both
projections. At the terminal level use `locSpatialChord`. -/
noncomputable def locChord {X : TorusChain} {n J : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (i : Fin J) (e : LocChord X i) (q : X.LocHistory J n) : ℝ :=
  Real.sqrt (b i) *
    match e with
    | .inl f => ‖(X.per i.val).diff (q i.castSucc) f‖
    | .inr x =>
      ‖(q i.castSucc x : Amb n) -
        q i.succ ((X.per i.val).blockOf (g i) (X.per (i.val + 1)) x)‖

/-- The scaled nearest-neighbour chord at any level in the history (L3090, L3102). -/
noncomputable def locSpatialChord {X : TorusChain} {n J : ℕ} (b : ℕ → ℝ)
    (i : Fin (J + 1)) (e : EdgeOf (X.Grp i)) (q : X.LocHistory J n) : ℝ :=
  Real.sqrt (b i) * ‖(X.per i.val).diff (q i) e‖

/-- The `p`-th root of the weighted chord moment, with the weight positive part inserted in
the nonnegative integral. Tests use nonnegative weights in `MemLp W 2 μ` (L3085). -/
noncomputable def locMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ) (W Y : Ω → ℝ) : ℝ≥0∞ :=
  (∫⁻ q, ENNReal.ofReal (W q) * ENNReal.ofReal |Y q| ^ p ∂μ) ^ p⁻¹

/-- Lag used for the future test (L3028). -/
noncomputable def locLag (C₁ b : ℝ) : ℕ := ⌈C₁ * Real.log (Real.log b)⌉₊

/-- Evaluation or a spatial difference on a tangent component at the source (L3072). -/
def locRead {G E : Type*} [Sub E] (x : G) (y : Option G) (f : G → E) : E :=
  match y with
  | none => f x
  | some y => f x - f y

/-- The ambient vector residual evaluated at the source or across its neighbour.
`C` is the plane covariance, folded on the output index of the prediction (L3040, L3072). -/
noncomputable def locFreeResidual {X : TorusChain} {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (C : Lattice → Lattice → ℝ) (i : ℕ) (x : X.Grp i) (y : Option (X.Grp i))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) : Amb n :=
  let T := X.per i
  let T' := X.per (i + 1)
  let e := V (T.blockOf (g i) T' x)
  let z := fun a => Real.sqrt (b i) • Bg.spinProj e (q a)
  let w := fun Y => Real.sqrt (b (i + 1)) • Bg.spinProj e (V Y)
  let P := foldKernel T.lift T'.proj ((g i).pred C)
  locRead x y (fun a => z a - ∑ Y, P a Y • w Y)

open Classical in
/-- Truncated free covariance direction (C_i a^*) of L3072, in one tangent direction. -/
noncomputable def locScoreDirection {X : TorusChain} {n : ℕ} (C : Lattice → Lattice → ℝ)
    (i : ℕ) (x : X.Grp i) (y : Option (X.Grp i)) (r : ℝ) (d : Amb n) (j : X.Grp i) : Amb n :=
  let T := X.per i
  let C' := foldKernel T.lift T.proj C
  if (T.graphDist x j : ℝ) ≤ r then locRead x y (C' j) • d else 0

/-- The negative conditional chart score along a tangent-coordinate direction, including
the derivative of the probability-area Jacobian in L3048 and L3052.
Its callers supply the positive chart at each nonzero coordinate of the direction. -/
noncomputable def locConditionalScore {X : TorusChain} {n : ℕ}
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ) (e : Sph n)
    (zDir : X.Grp i → Amb n) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) : ℝ :=
  ∑ j, (
    let ξ := inner ℝ (e : Amb n) (q j : Amb n)
    let z := Real.sqrt (b i) • Bg.spinProj e (q j)
    let v := (Real.sqrt (b i))⁻¹ • zDir j - (inner ℝ z (zDir j) / (b i * ξ)) • (e : Amb n)
    let A := Bg.spinGenerator (q j) v
    locWordDeriv [(j, A)] (fun q' => X.locAction g b β i q' -
      Real.log (X.locTransition g b i q' V)) q - inner ℝ z (zDir j) / (b i * ξ ^ 2))

end SigmaModel
