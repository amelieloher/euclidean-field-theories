module

public import SigmaModel.Defs.Spin.Action
public import SigmaModel.Defs.Spin.Chart

/-!
# The auxiliary torus and one local prediction

x.s89.conditional (L3291–L3302), L5194–L5210. The same small torus,
observed block density, clipped action and Gaussian serve all outer periods.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory
open scoped Matrix

namespace SigmaModel

noncomputable section

/-- Auxiliary side in block units. -/
def spinAuxSide (L r : ℕ) : ℕ := (2 * ⌈4 * (r : ℝ) / L⌉₊).succ

instance (L r : ℕ) : NeZero (spinAuxSide L r) := ⟨Nat.succ_ne_zero _⟩

/-- The auxiliary torus, from the fine sites to their blocks. -/
abbrev spinAux (L r : ℕ) [NeZero L] : TorusChain :=
  rectChain (towerSide L (spinAuxSide L r) 1) (towerSide L (spinAuxSide L r) 1)

/-- Real block covariance lifted independently to every ambient coordinate. -/
def spinCovCoords {X : Type} (n : ℕ) (C : X → X → ℝ) : Matrix (X × Fin n) (X × Fin n) ℝ :=
  fun i j => if i.2 = j.2 then C i.1 j.1 else 0

/-- The one-block inputs of the chart calculation. -/
structure SpinAuxiliary (L r n : ℕ) [NeZero L] where
  /-- Strength b_i and log scale sigma_i. -/
  b : ℝ
  /-- Sigma_i. -/
  σ : ℝ
  /-- The local action folded onto the auxiliary input torus. -/
  action : Config ((spinAux L r).Grp 0) n → ℝ
  /-- The auxiliary kernels obtained from the folded one-step operators. -/
  ops : StepOps ((spinAux L r).Grp 0) ((spinAux L r).Grp 1)
  /-- The Gram operator uses this c₀. -/
  c₀ : ℝ

namespace SpinAuxiliary

variable {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)

/-- The output spin at the central block. -/
def pole (V : Config ((spinAux L r).Grp 1) n) : Sph n := V 0

/-- The scaled tangent projections of the outputs. -/
def coords (V : Config ((spinAux L r).Grp 1) n) (Y : (spinAux L r).Grp 1) : Amb n :=
  (spinNoise D.b)⁻¹ • Bg.spinProj (pole (L := L) (r := r) V) (V Y)

/-- Mean P_i w in the Gaussian coordinates. -/
def mean (V : Config ((spinAux L r).Grp 1) n) (x : (spinAux L r).Grp 0 × Fin n) : ℝ :=
  ∑ Y, D.ops.pred x.1 Y * D.coords V Y x.2

/-- W of L3300 for the genuine observation cost. -/
def potential (g : StepGrid) (V : Config ((spinAux L r).Grp 1) n) :
    (((spinAux L r).Grp 0 × Fin n) → ℝ) → ℝ :=
  let X := spinAux L r
  let c := fun q => -Real.log (X.locTransition (fun _ => g) (fun _ => D.b) 0 q V)
  let H := spinCovCoords n (D.ops.gram ((X.per 0).step) D.c₀)
  let Qw := fun x : X.Grp 0 × Fin n => ∑ Y, D.ops.avg Y x.1 * D.coords V Y x.2
  spinChartPotentialAmbient (pole (L := L) (r := r) V) (spinNoise D.b) D.σ D.action c H Qw

/-- The exact function Q_i on the auxiliary block torus. -/
def predict (g : StepGrid) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Config ((spinAux L r).Grp 0) n → E) (V : Config ((spinAux L r).Grp 1) n) : E :=
  spinChartPredict (spinCovCoords n D.ops.cov) (D.mean V) (D.potential g V)
    (fun z => F (spinChartReadAmbient (pole (L := L) (r := r) V) (spinNoise D.b) D.σ z))

/-- Lift an auxiliary fine site using the coarse window about O and the site's own block offset.
The lifted square is a union of full blocks, including for a noncentral starting site. -/
def inputLift (g : StepGrid) (O : Lattice) (x : (spinAux L r).Grp 0) : Lattice :=
  let X := spinAux L r
  let v := (X.per 0).lift x
  let Y := g.index v
  let u := (X.per 1).lift ((X.per 1).proj Y)
  g.mat *ᵥ (O + u) + (v - g.mat *ᵥ Y)

/-- Pull the outer output back to the auxiliary blocks. -/
def pullOutput {G : Type} [AddCommGroup G] (T : Periods G) (O : Lattice)
    (V : Config G n) : Config ((spinAux L r).Grp 1) n :=
  fun Y => V (T.proj (O + ((spinAux L r).per 1).lift Y))

/-- An output variation at fixed pole. The central coordinate is held at zero. -/
def outputAt (e : Sph n) (w : (spinAux L r).Grp 1 × Fin n → ℝ) :
    Config ((spinAux L r).Grp 1) n :=
  fun Y => if Y = 0 then e else spinChartReadAmbient e (spinNoise D.b) D.σ w Y

/-- Joint chart potential, modulo a function of the output alone. -/
def reducedPotential (g : StepGrid) (e : Sph n)
    (p : (((spinAux L r).Grp 0 × Fin n) → ℝ) × (((spinAux L r).Grp 1 × Fin n) → ℝ)) : ℝ :=
  let V := D.outputAt e p.2
  D.potential g V p.1 - D.potential g V 0

/-- Prediction of a test on a lifted square, read from a lifted output window. Both
windows are in original lattice coordinates. The geometry statement ensures that
the fallback to the central output is unused on the auxiliary block square. -/
def predictOn (g : StepGrid) (o : Lattice) {S S' : Finset Lattice} (O : S')
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (S → Amb n) → E)
    (V : Config S' n) : E :=
  open Classical in
  let X := spinAux L r
  D.predict g (fun q => F (fun x => q ((X.per 0).proj (x.1 - g.mat *ᵥ g.index o))))
    (fun Y =>
      let y := g.index o + (X.per 1).lift Y
      if h : y ∈ S' then V ⟨y, h⟩ else V O)

/-- A realization of the chart from a step and a local action. The higher derivatives
of R come from `SpinActionSmoothing`; the small-jet condition is recorded here for
the deterministic calculations. -/
def IsRealization (K : StepRules) (i : ℕ) (A : ℕ → ℝ) (F : FormClass) (c C : ℝ)
    (κ : Lattice → ℝ) (O : StepOps Lattice Lattice) (C₀ : Lattice → Lattice → ℝ)
    (ε ε' : EdgeCoef) (d : ℕ) (A₀ : ℝ) : Prop :=
  let X := spinAux L r
  O.IsRegularStep (K.grid i) A F D.c₀ c C κ C₀ ε ε' ∧
  D.ops = O.fold (X.per 0) (X.per 1) ∧
  ∃ R : (spinActionPatch D.σ 0 → Amb n) → ℝ, ContDiff ℝ ∞ R ∧
    (∀ q : Config (spinActionPatch D.σ 0) n, ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
      R (Bg.ambientConfig (rotConfig g q)) = R (Bg.ambientConfig q)) ∧
    (∀ (w : LocWord (spinActionPatch D.σ 0) n) (q : Config (spinActionPatch D.σ 0) n),
      w.IsUnit → w.length ≤ 6 →
      spinNoise D.b ^ w.length * |Bg.rotWord w R (Bg.ambientConfig q)| ≤
        A₀ * spinNoise D.b ^ 6 * D.σ ^ d) ∧
    D.action = spinActionFold (X.per 0)
      (fun x q => spinActionMain K i D.σ D.b κ x q + spinActionTranslate R x q)

end SpinAuxiliary

/-- The common auxiliary law of L3295–L3302. The same local remainder can be
folded onto any auxiliary radius. -/
def spinLevelLaw {n : ℕ} (L : ℕ) [NeZero L] (K : StepRules) (i : ℕ)
    (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (b σ c₀ : ℝ)
    (R : (spinActionPatch σ 0 → Amb n) → ℝ) (a : ℝ) :
    SpinAuxiliary L (spinRadius a b) n :=
  let X := spinAux L (spinRadius a b)
  ⟨b, σ, spinActionFold (X.per 0) (fun x q =>
    spinActionMain K i σ b κ x q + spinActionTranslate R x q),
    O.fold (X.per 0) (X.per 1), c₀⟩

/-- The common auxiliary law realizes the chart used by the contraction. -/
theorem spinLevelLaw_realization {n : ℕ} (L : ℕ) [NeZero L] (K : StepRules) (i : ℕ)
    (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
    (ε ε' : EdgeCoef) (b σ : ℝ) (Agrid : ℕ → ℝ) (F : FormClass)
    (c₀ c Cst A₀ : ℝ) (d : ℕ) (R : (spinActionPatch σ 0 → Amb n) → ℝ) (a : ℝ)
    (hO : O.IsRegularStep (K.grid i) Agrid F c₀ c Cst κ C ε ε')
    (hR : ContDiff ℝ ∞ R)
    (hSym : ∀ q : Config (spinActionPatch σ 0) n, ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
      R (Bg.ambientConfig (rotConfig g q)) = R (Bg.ambientConfig q))
    (hJet : ∀ (v : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
      v.IsUnit → v.length ≤ 6 → spinNoise b ^ v.length * |Bg.rotWord v R (Bg.ambientConfig q)| ≤
        A₀ * spinNoise b ^ 6 * σ ^ d) :
    (spinLevelLaw L K i O κ b σ c₀ R a).IsRealization K i Agrid F c Cst κ O C ε ε' d A₀ :=
  ⟨hO, rfl, R, hR, hSym, hJet, rfl⟩

end

end SigmaModel

