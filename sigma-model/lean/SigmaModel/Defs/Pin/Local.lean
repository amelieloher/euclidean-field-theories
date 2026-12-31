module

public import SigmaModel.Defs.Pin.History

/-! l.pin.local, u.s1011.pin-source, u.s1011.pin-divergence and u.s1011.pin-tensor
(L4372–L4493, L4517–L4526). The source is differentiated on the auxiliary period before
the clipped chart is substituted. The same completion is used for all source labels. -/

@[expose] public section

open scoped Matrix
namespace SigmaModel

universe u

noncomputable section

/-- A single rotation or an ordered pair of rotations in the output. -/
abbrev PinSource (Y : Type u) (n : ℕ) :=
  LiftLabel Y n ⊕ (LiftLabel Y n × LiftLabel Y n)

/-- Translate every site of a source by the same whole-block displacement. -/
def pinSourceShift {Y : Type u} [AddCommGroup Y] {n : ℕ} (Z : Y) :
    PinSource Y n → PinSource Y n
  | .inl a => .inl (a.1 + Z, a.2)
  | .inr (a, b) => .inr ((a.1 + Z, a.2), (b.1 + Z, b.2))

/-- A physical source of L4402, read with the supplied cut or uncut lift. -/
def pinSource {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ} (U : LiftKernel X Y n)
    (q : Config X n) (V : Config Y n) (S : PinSource Y n) : LiftLabel X n → ℝ :=
  match S with
  | .inl a => U q V *ᵥ pinVertical V (pinBasis a)
  | .inr (a, b) => pinBracket U (pinBasis a) (pinBasis b) q V

/-- Relative block norm at a pair of sites, summing Euclidean squares over planes. -/
def pinBlock {X : Type u} {n : ℕ} (T : Matrix (LiftLabel X n) (LiftLabel X n) ℝ)
    (x y : X) : EuclideanSpace ℝ (Bg.RotPlane n × Bg.RotPlane n) :=
  WithLp.toLp 2 fun a => T (x, a.1) (y, a.2)

/-- Two spatial differences of a tensor, with a fixed plane in each index. -/
def pinMixedGrad {X : Type} [AddCommGroup X] {n : ℕ}
    (P : Periods X) (T : Matrix (LiftLabel X n) (LiftLabel X n) ℝ)
    (e f : EdgeOf X) : EuclideanSpace ℝ (Bg.RotPlane n × Bg.RotPlane n) :=
  pinBlock T (P.tip e) (P.tip f) - pinBlock T (P.tip e) f.1 -
    pinBlock T e.1 (P.tip f) + pinBlock T e.1 f.1

namespace LiftStepData

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

/-- Pair of actual levels, with explicit input strength used for the radii. -/
def pinCutoff (X : TorusChain) (i : ℕ) (x y : X.Grp i) (r near far : ℝ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) : ℝ :=
  open Classical in
  let P := X.liftBlocks D.grid i x r ∪ X.liftBlocks D.grid i y r
  let d := X.liftPatchChords D.grid D.strength D.nextStrength i P q V
  ∏ a, Bg.descendingCutoff (near ^ 2) (far ^ 2) (d a ^ 2)

/-- Chart input for the inverse. The input vectors are expressed in parent tangent coordinates. -/
def pinChartSource
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (S : PinSource ((liftAux L D.strength).Grp 1) n)
    (z : LiftChart.Coord ((liftAux L D.strength).Grp 0) n → ℝ) :
    LiftChart.Coord ((liftAux L D.strength).Grp 0) n → ℝ :=
  let q := D.chart.read V z
  let F := pinSource D.uncut q V S
  fun a => ((spinNoise D.strength)⁻¹ • Bg.spinProj (V (D.chart.parent a.1) : Amb n)
    (liftGenerator F a.1 (q a.1)) : Amb n) a.2

/-- The reference input action in the positive parent chart. -/
def pinChartAction
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (z : LiftChart.Coord ((liftAux L D.strength).Grp 0) n → ℝ) : ℝ :=
  let H := D.chart.precision V
  (∑ a, z a * (H *ᵥ z) a) / 2 + (∑ a, D.chart.drift V a * z a) +
    D.chart.perturbation V z

/-- Apply the explicit finite vector inverse on the common completion. -/
def pinChartInverse (order : ℕ)
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (S : PinSource ((liftAux L D.strength).Grp 1) n) :
    (LiftChart.Coord ((liftAux L D.strength).Grp 0) n → ℝ) →
      Matrix (LiftChart.Coord ((liftAux L D.strength).Grp 0) n)
        (LiftChart.Coord ((liftAux L D.strength).Grp 0) n) ℝ :=
  let P := liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  fun z => Matrix.of (liftInverseVector P m (D.chart.perturbation V)
    (D.pinChartSource V S) order z)

/-- Push the tensor forward by the true, open chart differential in both indices. -/
def pinUncutTensor (order : ℕ) (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (S : PinSource ((liftAux L D.strength).Grp 1) n) :
    Matrix (LiftLabel ((liftAux L D.strength).Grp 0) n)
      (LiftLabel ((liftAux L D.strength).Grp 0) n) ℝ :=
  open Classical in
  let z := D.chart.coordinates q V
  let U := Matrix.of fun (a : LiftLabel ((liftAux L D.strength).Grp 0) n) j =>
    let v := fderiv ℝ (fun w => D.chart.openRead V w a.1) z (Pi.single j 1)
    liftPlaneCoord a.2 (Bg.spinGenerator (q a.1) v)
  liftTensor U (D.pinChartInverse order V S z)

/-- Place both fine labels and every outgoing source on one completion (L4517–L4526).
The cutoff is symmetric in the fine labels; exact gluing is a separate statement. -/
def pinLocalTensor (order : ℕ) (X : TorusChain) (i : ℕ) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (S : PinSource (X.Grp (i + 1)) n) :
    Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ :=
  by
    classical
    exact Matrix.of fun x y =>
        let T := X.per i
        let T' := X.per (i + 1)
        let s := Real.log D.strength
        let χ := D.pinCutoff X i x.1 y.1 (s ^ 20) s (2 * s) q V
        if s ^ 13 < T.dist x.1 y.1 ∨ χ = 0 then 0 else
          let Y := liftAux L D.strength
          let v := T.lift x.1
          let o := D.grid.index v
          let center := D.grid.mat *ᵥ o
          let pole := V (T'.proj o)
          let patch := X.liftBlocks D.grid i x.1 (s ^ 20) ∪ X.liftBlocks D.grid i y.1 (s ^ 20)
          let pull := fun j => T'.proj (o + (Y.per 1).lift j)
          let V' := fun j => if pull j ∈ patch then V (pull j) else pole
          let q' := fun j =>
            let a := T.proj (center + D.inputLift j)
            if T.blockOf D.grid T' a ∈ patch then q a else V' (D.chart.parent j)
          let x' := ((Y.per 0).proj (v - center), x.2)
          let d := ∑ z ∈ spinWindow 0 ⌈s ^ 13⌉₊,
            if T.proj z = y.1 - x.1 ∧ euclNorm z ≤ s ^ 13 then z else 0
          let y' := ((Y.per 0).proj (v - center + d), y.2)
          let out := fun (j : LiftLabel (Y.Grp 1) n) => (pull j.1, j.2)
          let K := fun S' => D.pinUncutTensor order q' V' S' x' y'
          χ * match S with
          | .inl a => ∑ j, if out j = a then K (.inl j) else 0
          | .inr (a, b) => ∑ j, ∑ k, if out j = a ∧ out k = b then K (.inr (j, k)) else 0

/-- Sum the two sorts of sources, using the half weight for the ordered pair. -/
def pinLocal (order : ℕ) (X : TorusChain) (i : ℕ) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : LiftLabel (X.Grp (i + 1)) n → ℝ)
    (T : Matrix (LiftLabel (X.Grp (i + 1)) n) (LiftLabel (X.Grp (i + 1)) n) ℝ) :
    Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ :=
  Matrix.of fun x y =>
    (∑ a, h a * D.pinLocalTensor order X i q V (.inl a) x y) +
      (∑ a, ∑ b, T a b * D.pinLocalTensor order X i q V (.inr (a, b)) x y) / 2

end LiftStepData

end
end SigmaModel

