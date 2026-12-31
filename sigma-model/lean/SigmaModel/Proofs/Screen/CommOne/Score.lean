module

public import SigmaModel.Statements.Screen.Pair
public import SigmaModel.Proofs.Screen.Commutators.Plane
import Mathlib.Tactic.Ring

/-!
# Score fields at L6044–L6049
Linearity of the score in the translate and expansion in the coordinate planes.
-/

public section

namespace SigmaModel.ScreenCommOne

open FormCalc Bg
open scoped InnerProductSpace

private theorem continuous_exterior {n t w : ℕ} (X : Finset (Site t w)) (x : X) :
    Continuous fun q : Config (Site t w) n => exteriorField X q x := by
  unfold exteriorField
  refine continuous_finsetSum _ fun i _ => Continuous.add ?_ ?_
  all_goals
    split
    · exact continuous_const
    · exact continuous_subtype_val.comp (continuous_apply _)

/-- A finite box score depends continuously on the full spin configuration. -/
theorem continuous_score {n t w : ℕ} (β : ℝ) (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) :
    Continuous (screenBoxScore β X A f : Config (Site t w) n → ℝ) := by
  have hu (x : X) : Continuous fun q : Config (Site t w) n =>
      (q x.val : Amb n) := continuous_subtype_val.comp (continuous_apply _)
  have hA : Continuous (Matrix.toEuclideanLin A : Amb n → Amb n) :=
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
  have h (x y : X) : Continuous fun q : Config (Site t w) n =>
      ⟪Matrix.toEuclideanLin A (q x.val : Amb n), (q y.val : Amb n)⟫_ℝ :=
    (hA.comp (hu x)).inner (hu y)
  have hg (x : X) : Continuous fun q : Config (Site t w) n =>
      ⟪Matrix.toEuclideanLin A (q x.val : Amb n), exteriorField X q x⟫_ℝ :=
    (hA.comp (hu x)).inner (continuous_exterior X x)
  unfold screenBoxScore rotScore
  change Continuous fun q : Config (Site t w) n =>
    -(β * ((∑ x : X, ∑ y : X, bondCount Subtype.val x y * (f x - f y) *
      ⟪Matrix.toEuclideanLin A (q x.val : Amb n), (q y.val : Amb n)⟫_ℝ) / 2 +
      ∑ x : X, f x * ⟪Matrix.toEuclideanLin A (q x.val : Amb n), exteriorField X q x⟫_ℝ))
  exact (continuous_const.mul
    (((continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_const.mul (h x y)).div_const 2).add
      (continuous_finsetSum _ fun x _ => continuous_const.mul (hg x)))).neg

/-- Score differences are scores of the difference of the two profiles. -/
theorem score_sub {n t w : ℕ} (β : ℝ) (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f g : Site t w → ℝ) (q : Config (Site t w) n) :
    screenBoxScore β X A (fun x => f x - g x) q =
      screenBoxScore β X A f q - screenBoxScore β X A g q := by
  let P (f : Site t w → ℝ) := ∑ x : X, ∑ y : X, bondCount Subtype.val x y *
    (f x - f y) * ⟪Matrix.toEuclideanLin A (q x.val : Amb n), (q y.val : Amb n)⟫_ℝ
  let E (f : Site t w → ℝ) := ∑ x : X, f x *
    ⟪Matrix.toEuclideanLin A (q x.val : Amb n), exteriorField X q x⟫_ℝ
  change -(β * (P (fun x => f x - g x) / 2 + E (fun x => f x - g x))) =
    -(β * (P f / 2 + E f)) - -(β * (P g / 2 + E g))
  have h (x : X) :
      (∑ y : X, bondCount Subtype.val x y * (f x - g x - (f y - g y)) *
        ⟪Matrix.toEuclideanLin A (q x.val : Amb n), (q y.val : Amb n)⟫_ℝ) =
      (∑ y : X, bondCount Subtype.val x y * (f x - f y) *
        ⟪Matrix.toEuclideanLin A (q x.val : Amb n), (q y.val : Amb n)⟫_ℝ) -
      (∑ y : X, bondCount Subtype.val x y * (g x - g y) *
        ⟪Matrix.toEuclideanLin A (q x.val : Amb n), (q y.val : Amb n)⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hp : P (fun x => f x - g x) = P f - P g := by
    simp only [P, h, Finset.sum_sub_distrib]
  have he : E (fun x => f x - g x) = E f - E g := by
    simp only [E, sub_mul, Finset.sum_sub_distrib]
  rw [hp, he]
  ring

/-- The score times a coordinate rotation used in the score-pair estimate. -/
@[expose] noncomputable def scoreField {n t w : ℕ} (β : ℝ) (X : Finset (Site t w))
    (A A' : Matrix (Fin n) (Fin n) ℝ) (T : Finset (Finset (Site t w)))
    (f : Finset (Site t w) → Site t w → ℝ) (q : Config (Site t w) n)
    (I : Idx (Site t w) n 1) : ℂ :=
  (↑(∑ D ∈ T, if (I 0).1 ∈ D then
    screenBoxScore β X A (f D) q * rotField A' q (I 0).1 (I 0).2 else 0) : ℂ)

theorem continuous_scoreField {n t w : ℕ} (β : ℝ) (X : Finset (Site t w))
    (A A' : Matrix (Fin n) (Fin n) ℝ) (T : Finset (Finset (Site t w)))
    (f : Finset (Site t w) → Site t w → ℝ) (I : Idx (Site t w) n 1) :
    Continuous fun q => scoreField β X A A' T f q I := by
  have hr : Continuous fun q : Config (Site t w) n => rotField A' q (I 0).1 (I 0).2 :=
    (PiLp.continuous_apply 2 _ _).comp
      ((Matrix.toEuclideanLin A').continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp (continuous_apply _)))
  unfold scoreField
  refine Complex.continuous_ofReal.comp (continuous_finsetSum _ fun D _ => ?_)
  split
  · exact (continuous_score β X A (f D)).mul hr
  · exact continuous_const

/-- Expand a matrix commutator in plane rotations, using L6029–L6031. -/
theorem comm_rotation {n : ℕ} (hn : 3 ≤ n) {a b : Fin n × Fin n}
    (ha : a ∈ planes n) (hb : b ∈ planes n) {ι : Type*}
    (q : Config ι n) (x : ι) (i : Fin n) :
    rotField (screenComm (planeGen a.1 a.2) (planeGen b.1 b.2)) q x i =
      ∑ c ∈ planes n,
        (((planeGen a.1 a.2).transpose *
          screenComm (planeGen b.1 b.2) (planeGen c.1 c.2)).trace / 2) *
          rotField (planeGen c.1 c.2) q x i := by
  have h := (ScreenPlaneCommutators.proof n hn a ha).1 b hb
  rw [← h]
  unfold rotField
  simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

end SigmaModel.ScreenCommOne
