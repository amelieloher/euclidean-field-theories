module

public import SigmaModel.Proofs.Exp.WeightFactor.FixedWalkReadout
public import SigmaModel.Proofs.Exp.WeightFactor.LocalExponent
import SigmaModel.Proofs.Bg.Gauss.Charts.MatrixBounds
import SigmaModel.Proofs.Exp.MarkedJet.CompulsoryJets

/-! # Uniform jets for each ordinary walk insertion and the direct residual (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.WalkChart

open Classical Filter Bg.ChartEstimates
open scoped Matrix Matrix.Norms.Operator Topology

variable {n j r : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')} {S : Finset G}
  {K w u Kc : ℝ} {Ag : ℕ → ℝ}

local notation "P" => WalkChart X₀ B m S j K w u Kc Ag
local notation "tol" => (ChartPair.t ∘ RegularChart.toChartPair ∘ WalkChart.toRegularChart : P → ℝ)
local notation "E" => (Fin j → ℝ)

theorem strength_pair (hK : 0 ≤ K) :
    UniformJets r tol (fun p (_ : E) => p.X.b) (fun p _ => p.Y.b) := by
  have he (p : P) : p.Y.b = p.X.b := by rw [p.common.same]
  simp_rw [he]
  exact UniformJets.of_common hK
    (fun p => (LiftFlatScore.JetAt.const r p.X.b 0).mono
      (by simpa only [Real.norm_eq_abs] using p.strengthBound))

theorem partial_pair (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (x : S) (k : ℕ) :
    UniformJets r tol
      (fun p z => matrixPartial p.X.b (readA p.X S) (readC p.X B m S)
        (fun i => (p.X.parent (p.state z).V i : Amb n))
        (fun i => p.X.coord (p.state z).V p.q i) (fun i => p.X.mu (p.state z) i) x k)
      (fun p z => matrixPartial p.Y.b (readA p.Y S) (readC p.Y B m S)
        (fun i => (p.Y.parent (p.state z).V i : Amb n))
        (fun i => p.Y.coord (p.state z).V p.q i) (fun i => p.Y.mu (p.state z) i) x k) :=
  matrixPartial_pair (fun p => p.nonneg) (strength_pair hK) (A_pair hK) (C_pair hK)
    (T_pair hw.le) (coord_pair hw.le) (mean_pair hK hu hw hwU hw' hKc hj hr) x k

theorem direct_pair (hK : 0 ≤ K) {v v' : P → E → S → Amb n}
    (hv : ∀ i, UniformJets r tol (fun p z => v p z i) (fun p z => v' p z i)) (x : S) :
    UniformJets r tol
      (fun p z => fixed_direct p.X (p.state z) S (v p z) x)
      (fun p z => fixed_direct p.Y (p.state z) S (v' p z) x) := by
  have hH := (H_pair (r := r) (X₀ := X₀) (B := B) (m := m)
    (j := j) (S := S) (w := w) (u := u) (Kc := Kc) (Ag := Ag) hK).sub (A_pair hK)
  have h := UniformJets.sum Finset.univ (fun y _ =>
    (hH.map (matrixEntry x y)).mul ((hv x).inner (hv y)))
  have ha : UniformJets r tol (fun _ (_ : E) => (1/2:ℝ)) (fun _ _ => 1/2) :=
    UniformJets.of_common (norm_nonneg _) (fun _ => LiftFlatScore.JetAt.const r (1/2:ℝ) 0)
  have hp := ((strength_pair hK).mul ha).mul h
  convert hp using 1 <;> funext p z <;> simp only [fixed_direct,state,RegularChart.state,
    ChartPair.state] <;> ring_nf <;> rfl

theorem state_zero (p : P) : p.state 0 = ⟨B,m,p.V,p.q⟩ := by
  simp only [state,RegularChart.state,ChartPair.state,ChartPair.output,MarkedJets.rotation_zero]

/-- A contraction at the base point persists throughout a rotation germ. -/
theorem contraction_germ (hK : 0 ≤ K) (hw : 0 ≤ w) (res : Bool) (p : P) :
    (∀ᶠ z in nhds (0:E), ‖readC p.X B m S *
      chordMat (if res then readH p.X B m S else readA p.X S)
        (fun i => p.X.parent (p.state z).V i)‖ < 1) ∧
    (∀ᶠ z in nhds (0:E), ‖readC p.Y B m S *
      chordMat (if res then readH p.Y B m S else readA p.Y S)
        (fun i => p.Y.parent (p.state z).V i)‖ < 1) := by
  have hH : UniformJets 0 tol (fun p (_ : E) =>
    if res then readH p.X B m S else readA p.X S) (fun p _ =>
    if res then readH p.Y B m S else readA p.Y S) := by
    cases res <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      first | exact A_pair hK | exact H_pair hK
  have hQ := (C_pair hK).bilinear (chord_pair (fun p => p.nonneg) hH (T_pair hw))
    (ContinuousLinearMap.mul ℝ (Matrix S S ℝ))
  obtain ⟨M,L,hM,hL,H⟩ := hQ
  have hA : ‖readC p.X B m S * chordMat (if res then readH p.X B m S else readA p.X S)
      (fun i => p.X.parent (p.state 0).V i)‖ ≤ 1/4 := by
    rw [state_zero]
    cases res
    · exact p.contraction
    · exact p.correctedContraction
  have hB : ‖readC p.Y B m S * chordMat (if res then readH p.Y B m S else readA p.Y S)
      (fun i => p.Y.parent (p.state 0).V i)‖ ≤ 1/4 := by
    rw [state_zero]
    cases res
    · exact p.contraction'
    · exact p.correctedContraction'
  exact ⟨(H p).1.smooth.continuousAt.norm.eventually_lt continuousAt_const
      (hA.trans_lt (by norm_num)),(H p).2.1.smooth.continuousAt.norm.eventually_lt
      continuousAt_const (hB.trans_lt (by norm_num))⟩

/-- Any ordinary insertion has a fixed-index formula with a uniform perturbation jet. -/
theorem mat_pair (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (R : Finset G') (x : S) (k : Fin 3)
    (hX : ∀ p : P, ∀ z : E, p.X.freeIn (p.state z) R = S)
    (hY : ∀ p : P, ∀ z : E, p.Y.freeIn (p.state z) R = S) :
    UniformJets r tol (fun p z => if k = 2 then
      ∑' l, p.X.matAt (p.state z) R (l+2) ⟨x,(hX p z).symm ▸ x.property⟩
      else p.X.matAt (p.state z) R k ⟨x,(hX p z).symm ▸ x.property⟩)
      (fun p z => if k = 2 then
      ∑' l, p.Y.matAt (p.state z) R (l+2) ⟨x,(hY p z).symm ▸ x.property⟩
      else p.Y.matAt (p.state z) R k ⟨x,(hY p z).symm ▸ x.property⟩) := by
  by_cases hk : k = 2
  · simp only [hk,ite_true]
    have H := ((total_pair (r := r) (X₀ := X₀) (B := B) (m := m) (Ag := Ag) (j := j)
      hK hu hw hwU hw' hKc hj hr false x).sub
      (partial_pair hK hu hw hwU hw' hKc hj hr x 0)).sub
      (partial_pair hK hu hw hwU hw' hKc hj hr x 1)
    apply H.congr
    · intro p
      filter_upwards [(contraction_germ hK hw.le false p).1] with z hz
      exact fixed_matTail p.X (p.state z) R S (hX p z) x hz
    · intro p
      filter_upwards [(contraction_germ hK hw.le false p).2] with z hz
      exact fixed_matTail p.Y (p.state z) R S (hY p z) x hz
  · simp only [hk,ite_false]
    apply (partial_pair (r := r) (X₀ := X₀) (B := B) (m := m) (Ag := Ag) (j := j)
      hK hu hw hwU hw' hKc hj hr x k).congr
    · intro p
      exact Eventually.of_forall fun z => fixed_matAt p.X (p.state z) R S (hX p z) x k
    · intro p
      exact Eventually.of_forall fun z => fixed_matAt p.Y (p.state z) R S (hY p z) x k

end SigmaModel.WeightFactor.WalkChart
