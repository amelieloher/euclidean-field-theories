module

public import SigmaModel.Defs.Spin.Auxiliary
public import SigmaModel.Defs.Spin.Prediction

/-!
# Weak input divergence

p.spin.div/ii (L3308–L3317, L3358–L3371), l.spin.errors/i
(L3557–L3561). Only the input spin variables are differentiated.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel

noncomputable section

/-- A C¹ test just on an open neighbourhood of the sphere product. -/
def SpinCOne {X E : Type} [Fintype X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (F : (X → Amb n) → E) : Prop :=
  ∃ U : Set (X → Amb n), IsOpen U ∧ ContDiffOn ℝ 1 F U ∧
    ∀ q : Config X n, Bg.ambientConfig q ∈ U

/-- The weak adjoint identity, on a supplied input law.
It is vacuous neither at an exceptional output nor on an empty set of tests. -/
def SpinWeakDivergence {X : Type} [Fintype X] {n : ℕ} (μ : Measure (Config X n))
    (U : Config X n → X → Amb n) (f : Config X n → ℝ) : Prop :=
  StronglyMeasurable U ∧ Integrable f μ ∧
  (∀ q x, inner ℝ (q x : Amb n) (U q x) = 0) ∧
  ∀ F : (X → Amb n) → ℝ, SpinCOne F →
    let d := fun q : Config X n => fderiv ℝ F (Bg.ambientConfig q) (U q)
    let t := fun q : Config X n => f q * F (Bg.ambientConfig q)
    Integrable d μ ∧ Integrable t μ ∧ (∫ q, d q ∂μ) = ∫ q, t q ∂μ

/-- The explicitly selected field of L3358–L3364, using V12. Input sites are read at
their lifted auxiliary labels. The returned field lives on the actual input period.
The derivative pushes the inverse field forward without differentiating the output. -/
def spinTransferredField {n L r : ℕ} [NeZero L] {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (D : SpinAuxiliary L r n) (g : StepGrid)
    (T : Periods G) (T' : Periods G') (o : Lattice) (S' : Finset Lattice) (b' : ℝ)
    (F : Config ((spinAux L r).Grp 0) n → ℝ) (J : ℕ)
    (q : Config G n) (V : Config G' n) (x : G) : Amb n :=
  open Classical in
  let X₀ := spinAux L r
  let O := g.index o
  let v := SpinAuxiliary.pullOutput (L := L) (r := r) T' O V
  let e := SpinAuxiliary.pole (L := L) (r := r) v
  let label := fun y => T.proj (SpinAuxiliary.inputLift (L := L) (r := r) g O y)
  let q₀ := fun y => q (label y)
  let coordinates := fun i : X₀.Grp 0 × Fin n =>
    ((spinNoise D.b)⁻¹ • Bg.spinProj e (q₀ i.1 : Amb n)) i.2
  let read := fun z => spinChartReadAmbient e (spinNoise D.b) D.σ z
  let u := spinInverse (spinCovCoords n D.ops.cov) (D.mean v) (D.potential g v)
    (fun z => F (read z)) J coordinates
  if spinGood b' 3 (spinRestrict T' S' V) ∧
      (∀ y, 0 < inner ℝ (e : Amb n) (q₀ y : Amb n)) then
    let χ := ∏ y : X₀.Grp 0, Bg.descendingCutoff 1 2
      (‖(WithLp.toLp 2 fun j : Fin n => coordinates (y, j) : Amb n)‖ / D.σ ^ 16)
    χ • ∑ y ∈ Finset.univ.filter (fun y => label y = x),
      fderiv ℝ (fun z => (read z y : Amb n)) coordinates u
  else 0

namespace TorusChain

variable (X : TorusChain)

/-- The actual two-level marginal, obtained by projecting the Loc history. -/
def spinJoint {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ) :
    Measure (Config (X.Grp i) n × Config (X.Grp (i + 1)) n) :=
  (X.locHistoryLaw g b β (i + 1)).map
    (fun q => (q ⟨i, by omega⟩, q ⟨i + 1, by omega⟩))

end TorusChain

end

end SigmaModel
