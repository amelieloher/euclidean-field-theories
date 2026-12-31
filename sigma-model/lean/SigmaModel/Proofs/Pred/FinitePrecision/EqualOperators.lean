module
public import SigmaModel.Statements.Pred.MatrixFacts
public import SigmaModel.Proofs.Drift.Schur.CovarianceStructure
public import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-! Operator identities for CutEqualGrid, P2:L2998–3006, L3240–3247,
L3477–3481. -/

public section

namespace SigmaModel.PredFinite
open Compact SigmaModel.Pred ObsFold
open scoped Matrix

theorem equal_precision {g : Grid} {φ : ℝ → ℝ}
    (hi : ∀ x, g.liftIndex x = (ordinaryGrid φ g.L).index x)
    (hq : ∀ Y x, g.liftQ φ Y x = (ordinaryGrid φ g.L).avg Y x)
    (κ : Lattice → ℝ) (x y : Lattice) :
    g.liftA φ (convKer κ) x y = (ordinaryGrid φ g.L).precision κ x y := by
  simp only [Grid.liftA, StepGrid.precision, hi, hq, convKer]
  split_ifs with h <;> simp_all

private theorem ordinary_mat_smul (φ : ℝ → ℝ) (L : ℕ) (z : Lattice) :
    (ordinaryGrid φ L).mat *ᵥ z = L • z := by
  funext j
  rw [ordinary_mulVec]
  simp

theorem equal_covariance {g : Grid} {φ : ℝ → ℝ} {D : ℕ → ℝ}
    (hg : (ordinaryGrid φ g.L).IsRegular D)
    (hi : ∀ x, g.liftIndex x = (ordinaryGrid φ g.L).index x)
    (hq : ∀ Y x, g.liftQ φ Y x = (ordinaryGrid φ g.L).avg Y x)
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hκ : Summable (fun x => |κ x|)) (hc : (ordinaryGrid φ g.L).IsCovariance κ C) :
    g.IsLiftInverse φ (convKer κ) C ∧
      (∀ x y z, C (x + g.L • z) (y + g.L • z) = C x y) ∧
      (∀ x Y, g.liftP φ C x Y = (ordinaryGrid φ g.L).pred C x Y) ∧
      ∀ Y Z, LiftSchur g φ C Y Z = convKer ((ordinaryGrid φ g.L).nextForm C) Y Z := by
  let s := ordinaryGrid φ g.L
  have ha := DriftSchur.precision_abs_of_summable hg hκ
  have hca := cov_abs hc
  have he := equal_precision hi hq κ
  have htrans (z x y : Lattice) : C (x + s.mat *ᵥ z) (y + s.mat *ᵥ z) = C x y :=
    DriftSchur.covariance_translate hg.lawful ha hc z x y
  have hp : ∀ x Y, g.liftP φ C x Y = s.pred C x Y := by
    intro x Y
    rw [pred_eq hg.lawful]
    simp only [Grid.liftP, kerMul, kerT, hq]
  refine ⟨?_, ?_, hp, ?_⟩
  · intro x y
    simp only [he]
    have h₁ := ((ha.mul hca).1 x y).of_norm.hasSum
    have h₂ := ((hca.mul ha).1 x y).of_norm.hasSum
    have hr := congrFun (congrFun hc.right x) y
    have hl := congrFun (congrFun hc.left x) y
    change (∑' z, s.precision κ x z * C z y) = kerOne x y at hr
    change (∑' z, C x z * s.precision κ z y) = kerOne x y at hl
    rw [hr] at h₁
    rw [hl] at h₂
    by_cases h : x = y <;> simpa [kerOne, h] using And.intro h₁ h₂
  · intro x y z
    rw [← ordinary_mat_smul]
    exact htrans z x y
  · intro Y Z
    unfold LiftSchur
    change kerOne Y Z - kerMul (g.liftQ φ) (g.liftP φ C) Y Z = _
    simp only [kerMul, hq, hp]
    let e := Equiv.addLeft (s.mat *ᵥ Y)
    rw [← e.tsum_eq (fun x => s.avg Y x * s.pred C x Z)]
    have hshift (k : Lattice) : s.pred C (e k) Z = s.pred C k (Z-Y) := by
      have h := DriftSchur.prediction_translate hg.lawful ha hc Y k (Z-Y)
      simpa [e, add_comm (s.mat *ᵥ Y) k] using h
    have havg (k : Lattice) : s.avg Y (e k) = s.weight k := by
      simp [StepGrid.avg, e]
    simp only [hshift, havg]
    rw [tsum_eq_sum (s := s.block)]
    · by_cases h : Y = Z
      · subst Z
        simp [s, kerOne, convKer, StepGrid.nextForm]
      · have hn : Z - Y ≠ 0 := fun hz => h (sub_eq_zero.mp hz).symm
        simp [s, kerOne, convKer, StepGrid.nextForm, h, hn]
    · intro k hk
      have hz : s.index k ≠ 0 := fun h => hk ((mem_block hg.lawful k).mpr h)
      simp [StepGrid.weight, StepGrid.rawWeight, hz]

end SigmaModel.PredFinite



