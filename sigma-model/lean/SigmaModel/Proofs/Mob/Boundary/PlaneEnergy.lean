module

public import SigmaModel.Proofs.Mob.Boundary.BallMoment
public import SigmaModel.Defs.Mob.Waves
public import SigmaModel.Proofs.FormCalc.Score.Scaling
public import SigmaModel.Proofs.Cost.PathLength.Rotations

/-!
# Uniform label-energy estimates for rotation matrices

L5580–L5592. The trace of the label energy provides an envelope even when the
rotation depends on the exterior. The basis expansion follows the proof in
`SigmaModel/Proofs/Cost/ExteriorTwo/RotationCostTrace.lean` of this repository.
-/

public section

namespace SigmaModel.MobBoundary

open MeasureTheory FormCalc CostTraceLow CostExteriorTwo ScreenBallEnergy
open scoped Matrix

noncomputable section

private theorem plane_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) :
    A = ∑ p ∈ planes n, A p.1 p.2 • planeGen p.1 p.2 := by
  classical
  have h := ((LabelBasis.proof Unit n).1 (fun _ => A) (fun _ => hA)).1 ()
  rw [Fintype.sum_prod_type] at h
  simp [unitRot, labelCoeff] at h
  have he : (∑ p : {p : Fin n × Fin n // p.1 < p.2},
      A p.val.1 p.val.2 • planeGen p.val.1 p.val.2) =
      ∑ p ∈ planes n, A p.1 p.2 • planeGen p.1 p.2 := by
    simpa [planes] using (Finset.sum_subtype_eq_sum_filter
      (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p => p.1 < p.2)
      (fun p => A p.1 p.2 • planeGen p.1 p.2))
  exact h.trans he

private theorem boxArr_expansion {n R : ℕ} (Q D : Finset (Site R R))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    boxArr Q (rotationOn D A) η = fun q I =>
      ∑ p ∈ planes n, A p.1 p.2 * boxArr Q (rotationOn D (planeGen p.1 p.2)) η q I := by
  classical
  funext q I
  let x := (I 0).1.val
  let v : Amb n := glue Q q η x
  let e : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    (if x ∈ D then 1 else 0 : ℝ) •
      (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (I 0).2).comp
        ((LinearMap.applyₗ v).comp Matrix.toEuclideanLin.toLinearMap)
  change e A = ∑ p ∈ planes n, A p.1 p.2 • e (planeGen p.1 p.2)
  conv_lhs => rw [plane_expansion A hA]
  simp only [map_sum, map_smul]

private theorem boxCls_expansion {n R : ℕ} (hn : 0 < n) (β : ℝ)
    (Q D : Finset (Site R R)) (η : Config (Site R R) n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    boxCls β Q (rotationOn D A) η =
      ∑ p ∈ planes n, A p.1 p.2 • boxCls β Q (rotationOn D (planeGen p.1 p.2)) η := by
  classical
  let W (p : Fin n × Fin n) (q : Config Q n) (I : Idx Q n 1) :=
    A p.1 p.2 * boxArr Q (rotationOn D (planeGen p.1 p.2)) η q I
  have hc (p : Fin n × Fin n) :
      IsClass (boxCls β Q (rotationOn D (planeGen p.1 p.2)) η)
        (boxArr Q (rotationOn D (planeGen p.1 p.2)) η) := by
    rw [← supportedField_eq_rotationOn]
    exact supportedRotation_class hn β Q D _ (CostPathLength.plane_skew ..) η
  have hc' (p : Fin n × Fin n) :
      IsClass (A p.1 p.2 • boxCls β Q (rotationOn D (planeGen p.1 p.2)) η) (W p) :=
    cls_smul_of_class (hc p) _
  unfold boxCls
  rw [boxArr_expansion Q D η A hA,
    CostBudget.cls_finsetSum _ W (fun p _ => FormCalc.Subdivision.class_memLp (hc' p))]
  exact Finset.sum_congr rfl fun p _ => cls_of_class (hc' p)

private theorem restrictedCost_smul {ι : Type} [Fintype ι] {n : ℕ}
    {ν : Measure (Config ι n)} (w : ι → ℝ) (S : Finset ι)
    (c : ℝ) (V : FormSp ℝ ν 1) :
    restrictedCost w S (c • V) = c ^ 2 * restrictedCost w S V := by
  unfold restrictedCost
  simp only [labelCost_smul, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

theorem rotationEnergy_le_plane_sum {n R : ℕ} (hn : 0 < n) (β h : ℝ)
    (Q D : Finset (Site R R)) (S : Finset Q) (η : Config (Site R R) n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (hentry : ∀ i j, |A i j| ≤ 2) :
    rotationEnergy β h Q D S A η ≤
      (4 * (planes n).card) * ∑ p ∈ planes n,
        rotationEnergy β h Q D S (planeGen p.1 p.2) η := by
  let ν := condLaw β Q η
  let w : Q → ℝ := fun _ => h / √β
  let V (p : Fin n × Fin n) := boxCls β Q (rotationOn D (planeGen p.1 p.2)) η
  let U := boxCls β Q (rotationOn D A) η
  let s := planes n
  let E p := restrictedCost w S (V p)
  have hE (p : Fin n × Fin n) : 0 ≤ E p := restrictedCost_nonneg SitePairBounds.proof _ _ _
  have hU : U = ∑ p ∈ s, A p.1 p.2 • V p := boxCls_expansion hn β Q D η A hA
  have h := restrictedCost_sum_sqrt SitePairBounds.proof w S s
    (fun p => A p.1 p.2 • V p)
  rw [← hU] at h
  simp_rw [restrictedCost_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at h
  have hs := Real.sum_mul_le_sqrt_mul_sqrt s (fun p => |A p.1 p.2|) (fun p => √(E p))
  simp_rw [sq_abs, Real.sq_sqrt (hE _)] at hs
  have h' : √(restrictedCost w S U) ≤ √(∑ p ∈ s, A p.1 p.2 ^ 2) * √(∑ p ∈ s, E p) :=
    h.trans hs
  have hM : (∑ p ∈ s, A p.1 p.2 ^ 2) ≤ 4 * (s.card : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ s, (4 : ℝ) := Finset.sum_le_sum fun p _ => by
        rw [← sq_abs]
        nlinarith [hentry p.1 p.2, abs_nonneg (A p.1 p.2)]
      _ = _ := by simp [mul_comm]
  unfold rotationEnergy
  change restrictedCost w S U ≤ 4 * (s.card : ℝ) * ∑ p ∈ s, E p
  have hsum : 0 ≤ ∑ p ∈ s, E p := Finset.sum_nonneg fun p _ => hE p
  have h0 := (pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2)
  rw [Real.sq_sqrt (restrictedCost_nonneg SitePairBounds.proof _ _ _), mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt hsum] at h0
  exact h0.trans (mul_le_mul_of_nonneg_right hM hsum)

theorem mobTrialRotation_skew {n : ℕ} (e : Amb n) :
    (mobTrialRotation e).transpose = -mobTrialRotation e := by
  simp [mobTrialRotation, Matrix.transpose_sub, Matrix.transpose_vecMulVec, neg_sub]

theorem mobTrialRotation_entry {n : ℕ} (e : Amb n) (he : ‖e‖ ≤ 1) (i j : Fin n) :
    |mobTrialRotation e i j| ≤ 2 := by
  have hcoord (i : Fin n) : |e i| ≤ 1 :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le e i : |e i| ≤ ‖e‖).trans he
  change |(if i.val = 0 then (1 : ℝ) else 0) * e j -
    e i * (if j.val = 0 then (1 : ℝ) else 0)| ≤ 2
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hunit (k : Fin n) : |(if k.val = 0 then (1 : ℝ) else 0)| ≤ 1 := by
    split <;> norm_num
  exact (add_le_add (mul_le_mul (hunit i) (hcoord j) (abs_nonneg _) zero_le_one)
    (mul_le_mul (hcoord i) (hunit j) (abs_nonneg _) zero_le_one)).trans (by norm_num)

theorem meanDir_norm_le {ι : Type*} {n : ℕ} (q : Config ι n) (S : Finset ι) :
    ‖meanDir q S‖ ≤ 1 := by
  unfold meanDir
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  by_cases h : ‖∑ x ∈ S, (q x : Amb n)‖ = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

end

end SigmaModel.MobBoundary

