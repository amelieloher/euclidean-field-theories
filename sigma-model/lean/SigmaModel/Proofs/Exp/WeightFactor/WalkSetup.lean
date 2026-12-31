module

public import SigmaModel.Proofs.Exp.WeightFactor.ChartSetup
public import SigmaModel.Proofs.Exp.WeightFactor.WindowBudgets
public import SigmaModel.Proofs.Exp.WeightFactor.ResidualJets
public import SigmaModel.Proofs.Exp.WeightFactor.WalkContract

/-! # Actual restricted walk and residual comparison charts (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory
open scoped Matrix Matrix.Norms.Operator

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The analytic conclusions of the restricted walk domain on its own indices. -/
structure RegionalWalk (X : StepOn ℝ n G G') (s : StepState n G G') (R : Finset G')
    (D : ℝ) : Prop where
  cov : ∀ v ≥ 0, ‖readCV X s.B s.m (X.freeIn s R) v‖ ≤ D/(1+v)
  defect : ∀ v ≥ 0, ‖readUV X s.B s.m (X.freeIn s R) v‖ ≤ 1/4/(1+v)
  contraction : ‖X.walkC s R*chordMat (X.walkA s R) (X.walkT s R)‖ ≤ 1/4
  corrected : ‖X.walkC s R*chordMat (X.walkH s R) (X.walkT s R)‖ ≤ 1/4
  integral : ∀ x : X.freeIn s R, ∀ k : ℕ, IntegrableOn
    (fun v => (readCV X s.B s.m (X.freeIn s R) v*
      (-readUV X s.B s.m (X.freeIn s R) v)^(k+1)) x x) (Set.Ioi 0)
  summable : ∀ x : X.freeIn s R, Summable fun k : ℕ =>
    ∫ v in Set.Ioi (0:ℝ), (readCV X s.B s.m (X.freeIn s R) v*
      (-readUV X s.B s.m (X.freeIn s R) v)^(k+1)) x x

namespace PairParameters

variable (p : PairParameters n G G')

@[expose] noncomputable def freeCount : ℝ := (p.ref.free p.region p.marks).card
@[expose] noncomputable def windowMod : ℝ :=
  p.freeCount*(p.freeCount^2*p.precK^2+
    p.freeCount*(p.precK+max 1 p.precK*p.freeCount^2*p.precK^2))*p.precisionMod

/-- Bounds for the corrected precision and scalar remainder, fixed before the input tolerance. -/
structure WalkBudget (p : PairParameters n G G') (D K : ℝ) : Prop where
  precMod : p.precisionMod ≤ K
  matrix : 2*p.freeCount*p.precK ≤ K
  matrixDiff : (4*p.freeCount*p.precK+2) *
    (p.freeCount*p.precisionMod+p.windowMod) ≤ K
  scalar : |((n:ℝ)-1)/2| * (1/2+(D+1)*(D+1)*Real.pi) ≤ K
  scalarDiff : |((n:ℝ)-1)/2| * ((2+(D+1)*Real.pi)*p.windowMod) ≤ K

/-- A single finite constant handles every restricted subset. -/
theorem walk_budget_exists (D K : ℝ) : ∃ J ≥ K, p.WalkBudget D J := by
  let J := max K (max p.precisionMod (max (2*p.freeCount*p.precK)
    (max ((4*p.freeCount*p.precK+2)*(p.freeCount*p.precisionMod+p.windowMod))
      (max (|((n:ℝ)-1)/2| * (1/2+(D+1)*(D+1)*Real.pi))
        (|((n:ℝ)-1)/2| * ((2+(D+1)*Real.pi)*p.windowMod))))))
  refine ⟨J,le_max_left _ _,?_⟩
  have h : max p.precisionMod (max (2*p.freeCount*p.precK)
    (max ((4*p.freeCount*p.precK+2)*(p.freeCount*p.precisionMod+p.windowMod))
      (max (|((n:ℝ)-1)/2| * (1/2+(D+1)*(D+1)*Real.pi))
        (|((n:ℝ)-1)/2| * ((2+(D+1)*Real.pi)*p.windowMod))))) ≤ J := le_max_right _ _
  simp only [max_le_iff] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

theorem Data.precision_bounds (d : p.Data) (x y : G) :
    |d.X.prec x y| ≤ p.precK ∧ |d.Y.prec x y| ≤ p.precK ∧
      |d.X.prec x y-d.Y.prec x y| ≤ p.precisionMod*(4*d.t) := by
  have hK : 0 ≤ p.precK⁻¹ := inv_nonneg.mpr (zero_le_one.trans p.precK_one)
  exact ⟨precision_entry_bound hK (ObsEnergy.dist_nonneg d.X.T) d.precision x y,
    precision_entry_bound hK (ObsEnergy.dist_nonneg d.Y.T) d.precision' x y,
    regular_precision_difference d.common p.valid p.rate_nonneg d.nonneg d.near
      d.regular d.regular' x y⟩

theorem Data.window_difference (d : p.Data) (S : Finset G) (hS : S ⊆ p.ref.free p.region p.marks)
    (v : ℝ) (hv : 0 ≤ v) :
    ‖readCV d.X p.region p.marks S v-readCV d.Y p.region p.marks S v‖ ≤
      p.windowMod*(4*d.t)/(1+v) ∧
    ‖readUV d.X p.region p.marks S v-readUV d.Y p.region p.marks S v‖ ≤
      p.windowMod*(4*d.t)/(1+v) := by
  have hp : 0 ≤ p.precisionMod := by
    have hB := p.valid.B_pos
    unfold precisionMod; positivity
  have ht : 0 ≤ 4*d.t := mul_nonneg (by norm_num) d.nonneg
  have hK := zero_le_one.trans p.precK_one
  have hK' := zero_lt_one.trans_le p.precK_one
  have he := readWindow_difference d.common d.geometry p.region p.marks S (inv_pos.mpr hK')
    (mul_nonneg hp ht) hK d.precision d.precision'
    (fun x y => (d.precision_bounds (p := p) x y).2.2)
    (fun x y => (d.precision_bounds (p := p) x y).2.1) v hv
  have hcard : (S.card : ℝ) ≤ p.freeCount := by
    unfold freeCount
    exact_mod_cast Finset.card_le_card hS
  have hI : min p.precK⁻¹ 1 = p.precK⁻¹ := min_eq_left (inv_le_one_of_one_le₀ p.precK_one)
  simp only [hI,inv_inv] at he
  have hn : (↑(p.ref.free p.region p.marks).card : ℝ) = p.freeCount := rfl
  rw [hn] at he
  have hN : 0 ≤ p.freeCount := by unfold freeCount; positivity
  have hv' : 0 < 1+v := by linarith
  constructor
  · refine he.1.trans ?_
    apply div_le_div_of_nonneg_right _ hv'.le
    unfold windowMod
    calc
      _ ≤ p.freeCount*(p.freeCount^2*p.precK^2)*(p.precisionMod*(4*d.t)) := by gcongr
      _ ≤ _ := by
        have hnon : 0 ≤ p.freeCount*(p.freeCount*(p.precK+max 1 p.precK*p.freeCount^2*
          p.precK^2))*p.precisionMod*(4*d.t) := by positivity
        nlinarith only [hnon]
  · refine he.2.trans ?_
    apply div_le_div_of_nonneg_right _ hv'.le
    unfold windowMod
    calc
      _ ≤ p.freeCount*(p.freeCount*(p.precK+max 1 p.precK*p.freeCount^2*p.precK^2))*
        (p.precisionMod*(4*d.t)) := by gcongr
      _ ≤ _ := by
        have hnon : 0 ≤ p.freeCount*(p.freeCount^2*p.precK^2)*p.precisionMod*(4*d.t) := by
          positivity
        nlinarith only [hnon]

end PairParameters
end SigmaModel.WeightFactor


