module

public import SigmaModel.Proofs.Exp.WeightFactor.ChartMean
public import SigmaModel.Proofs.Exp.WeightFactor.ChartRows
public import SigmaModel.Proofs.Exp.WeightFactor.MatrixPairs
public import SigmaModel.Proofs.Exp.WeightFactor.WalkReadout
import SigmaModel.Proofs.Bg.Gauss.Charts.MatrixBounds
import SigmaModel.Proofs.Exp.MarkedJet.CompulsoryJets

/-! # Matrix exponent jets on fixed restricted free sets (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical
open scoped Matrix Matrix.Norms.Operator Topology

variable {n j : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Restricted matrices read on an externally fixed set of free sites. -/
@[expose] noncomputable def readA (X : StepOn ℝ n G G') (S : Finset G) :
    Matrix S S ℝ := fun i j => X.prec i j

@[expose] noncomputable def readC (X : StepOn ℝ n G G') (B : Finset G')
    (m : Finset (Mark G G')) (S : Finset G) : Matrix S S ℝ := fun i j => X.covK B m i j

@[expose] noncomputable def readU (X : StepOn ℝ n G G') (B : Finset G')
    (m : Finset (Mark G G')) (S : Finset G) : Matrix S S ℝ :=
  fun i j => windowDefect X.prec X.T.dist (X.free B m) X.range 0 i j

@[expose] noncomputable def readH (X : StepOn ℝ n G G') (B : Finset G')
    (m : Finset (Mark G G')) (S : Finset G) : Matrix S S ℝ :=
  (1+readU X B m S)⁻¹*readA X S

/-- Restricted matrix comparison inputs on one finite free set. -/
structure WalkChart (X₀ : StepOn ℝ n G G') (B : Finset G') (m : Finset (Mark G G'))
    (S : Finset G) (j : ℕ) (K w u Kc : ℝ) (Ag : ℕ → ℝ)
    extends RegularChart X₀ B m j K w u Kc Ag where
  precision : ∀ x y, ‖X.prec x y‖ ≤ K ∧ ‖Y.prec x y‖ ≤ K ∧
    ‖X.prec x y-Y.prec x y‖ ≤ K*t
  corrected : ‖readH X B m S‖ ≤ K ∧ ‖readH Y B m S‖ ≤ K ∧
    ‖readH X B m S-readH Y B m S‖ ≤ K*t
  contraction : ‖readC X B m S*chordMat (readA X S) (fun i => X.parent V i)‖ ≤ 1/4
  contraction' : ‖readC Y B m S*chordMat (readA Y S) (fun i => Y.parent V i)‖ ≤ 1/4
  correctedContraction :
    ‖readC X B m S*chordMat (readH X B m S) (fun i => X.parent V i)‖ ≤ 1/4
  correctedContraction' :
    ‖readC Y B m S*chordMat (readH Y B m S) (fun i => Y.parent V i)‖ ≤ 1/4

namespace WalkChart

variable {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')} {S : Finset G}
    {K w u Kc : ℝ} {Ag : ℕ → ℝ} {r : ℕ}
local notation "P" => WalkChart X₀ B m S j K w u Kc Ag
local notation "tol" => (ChartPair.t ∘ RegularChart.toChartPair ∘ WalkChart.toRegularChart : P → ℝ)
local notation "E" => (Fin j → ℝ)

@[expose] noncomputable def state (p : P) (z : E) : StepState n G G' := p.toRegularChart.state z

theorem A_pair (hK : 0 ≤ K) :
    UniformJets r tol (fun p (_ : E) => readA p.X S) (fun p _ => readA p.Y S) := by
  apply UniformJets.matrix (fun p => p.nonneg)
  intro x y
  exact UniformJets.const hK hK (fun p => (p.precision x y).1) (fun p => (p.precision x y).2.1)
    (fun p => (p.precision x y).2.2)

theorem C_pair (hK : 0 ≤ K) :
    UniformJets r tol (fun p (_ : E) => readC p.X B m S) (fun p _ => readC p.Y B m S) := by
  apply UniformJets.matrix (fun p => p.nonneg)
  intro x y
  exact UniformJets.const hK hK (fun p => (p.cov x y).1) (fun p => (p.cov x y).2.1)
    (fun p => (p.cov x y).2.2)

theorem H_pair (hK : 0 ≤ K) :
    UniformJets r tol (fun p (_ : E) => readH p.X B m S) (fun p _ => readH p.Y B m S) :=
  UniformJets.const hK hK (fun p => p.corrected.1) (fun p => p.corrected.2.1)
    (fun p => p.corrected.2.2)

theorem T_pair (hw : 0 ≤ w) (x : S) :
    UniformJets r tol (fun p z => (p.X.parent (p.state z).V x : Amb n))
      (fun p z => (p.Y.parent (p.state z).V x : Amb n)) := by
  have he (p : P) (z : E) : p.Y.parent (p.state z).V = p.X.parent (p.state z).V :=
    (p.common.parent _).symm
  simp_rw [he]
  exact UniformJets.of_common (B := (max 1 ((j:ℝ)*w))^r) (by positivity)
    (fun p => p.toRegularChart.toChartPair.rotate_jet r hw _)

theorem coord_pair (hw : 0 ≤ w) (x : S) :
    UniformJets r tol (fun p z => p.X.coord (p.state z).V p.q x)
      (fun p z => p.Y.coord (p.state z).V p.q x) :=
  (RegularChart.coord_uniform (r := r) hw (x : G)).reindex WalkChart.toRegularChart

theorem mean_pair (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8) (x : S) :
    UniformJets r tol (fun p z => p.X.mu (p.state z) x) (fun p z => p.Y.mu (p.state z) x) :=
  (RegularChart.mean_uniform r hK hu hw hwU hw' hKc hj hr (x : G)).reindex WalkChart.toRegularChart

/-- Total insertion readouts have a uniform smallness bound on either precision branch. -/
theorem total_pair (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (res : Bool) (x : S) :
    UniformJets r tol
      (fun p z => matrixTotal p.X.b (if res then readH p.X B m S else readA p.X S)
        (readC p.X B m S) (fun i => (p.X.parent (p.state z).V i : Amb n))
        (fun i => p.X.coord (p.state z).V p.q i) (fun i => p.X.mu (p.state z) i) x)
      (fun p z => matrixTotal p.Y.b (if res then readH p.Y B m S else readA p.Y S)
        (readC p.Y B m S) (fun i => (p.Y.parent (p.state z).V i : Amb n))
        (fun i => p.Y.coord (p.state z).V p.q i) (fun i => p.Y.mu (p.state z) i) x) := by
  have hb : UniformJets r tol (fun p (_ : E) => p.X.b) (fun p _ => p.Y.b) := by
    have he (p : P) : p.Y.b = p.X.b := by rw [p.common.same]
    simp_rw [he]
    exact UniformJets.of_common hK
      (fun p => (LiftFlatScore.JetAt.const r p.X.b 0).mono
        (by simpa only [Real.norm_eq_abs] using p.strengthBound))
  have hH : UniformJets r tol (fun p (_ : E) =>
      if res then readH p.X B m S else readA p.X S) (fun p _ =>
      if res then readH p.Y B m S else readA p.Y S) := by
    cases res <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      first | exact A_pair hK | exact H_pair hK
  apply matrixTotal_pair (fun p => p.nonneg) hb hH (C_pair hK)
    (T_pair hw.le) (coord_pair hw.le) (mean_pair hK hu hw hwU hw' hKc hj hr)
  · intro p
    have he : p.state 0 = ⟨B,m,p.V,p.q⟩ := by
      simp only [state,RegularChart.state,ChartPair.state,ChartPair.output,MarkedJets.rotation_zero]
    rw [he]
    cases res
    · exact p.contraction
    · exact p.correctedContraction
  · intro p
    have he : p.state 0 = ⟨B,m,p.V,p.q⟩ := by
      simp only [state,RegularChart.state,ChartPair.state,ChartPair.output,MarkedJets.rotation_zero]
    rw [he]
    cases res
    · exact p.contraction'
    · exact p.correctedContraction'

end WalkChart
end SigmaModel.WeightFactor

