module

public import SigmaModel.Statements.Pred.Forms
public import SigmaModel.Statements.Pred.Lift
import SigmaModel.Proofs.Pred.Forms.BlockEnergy
import SigmaModel.Proofs.Pred.Forms.RowMoments

/-! The form comparison and the lifted discrepancy in CutForms, P2:L2384–2404. -/

public section

namespace SigmaModel.Pred.Forms

open Compact
open scoped Matrix

private theorem stripWeight_le {g : Grid} {α D : ℝ} (hα : 0 < α) (hD : 0 ≤ D)
    (x : g.X) : stripWeight g.L α D x ≤ 1 + D := by
  unfold stripWeight
  have h1 : Real.exp (-α * cutDistance x / g.L) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h2 : Real.exp (-α * cutDistance x) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_left h2 hD]

/-- Uniform exponential entry bound for the discrepancy. -/
theorem strip_entries {g : Grid} {α A D r : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (K J : Matrix g.X g.X ℝ) (h : StripBound g.L α A D r K J) :
    ∀ x y, |(K-J) x y| ≤ A * (1+D) / g.L * Real.exp (-r * siteDist x y) := by
  intro x y
  rw [Matrix.sub_apply]
  refine (h x y).trans ?_
  calc
    _ ≤ A / g.L * (1+D) * Real.exp (-r * siteDist x y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (stripWeight_le hα hD x) (by positivity))
        (Real.exp_nonneg _)
    _ = _ := by ring

private theorem quadratic_sub {X : Type*} [Fintype X] (K J : Matrix X X ℝ) (f : X → ℝ) :
    quadratic (K-J) f = quadratic K f - quadratic J f := by
  simp only [quadratic, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- Finite and lifted form bounds from the two component form bounds. -/
theorem compare_forms {g : Grid} {c B η : ℝ} {K J : Matrix g.X g.X ℝ}
    {κ : Lattice → ℝ} (hη : η ≤ c/2) (hη' : η ≤ 1)
    (hfinite : ∀ f, c * dirichlet f ≤ quadratic J f ∧ quadratic J f ≤ B * dirichlet f)
    (hplane : ∀ f : Lattice → ℝ, (Function.support f).Finite →
      c * planeDirichlet f ≤ planeQuadratic (convKer κ) f ∧
        planeQuadratic (convKer κ) f ≤ B * planeDirichlet f)
    (hpert : ∀ f, |quadratic (K-J) f| ≤ η * dirichlet f)
    (hpertp : ∀ f : Lattice → ℝ, (Function.support f).Finite →
      |planeQuadratic (shortestLift g.fine (K-J)) f| ≤ η * planeDirichlet f) :
    (∀ f, c/2 * dirichlet f ≤ quadratic K f ∧ quadratic K f ≤ (B+1) * dirichlet f) ∧
    ∀ f : Lattice → ℝ, (Function.support f).Finite →
      c/2 * planeDirichlet f ≤ planeQuadratic (convKer κ + shortestLift g.fine (K-J)) f ∧
      planeQuadratic (convKer κ + shortestLift g.fine (K-J)) f ≤ (B+1) * planeDirichlet f := by
  constructor
  · intro f
    have hd : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h := abs_le.mp (hpert f)
    rw [quadratic_sub] at h
    have h₁ := mul_le_mul_of_nonneg_right hη hd
    have h₂ := mul_le_mul_of_nonneg_right hη' hd
    obtain ⟨hl, hu⟩ := hfinite f
    constructor <;> linarith
  · intro f hf
    have hd : 0 ≤ planeDirichlet f := tsum_nonneg fun _ => sq_nonneg _
    have h := abs_le.mp (hpertp f hf)
    rw [planeQuadratic_add _ _ _ hf]
    have h₁ := mul_le_mul_of_nonneg_right hη hd
    have h₂ := mul_le_mul_of_nonneg_right hη' hd
    obtain ⟨hl, hu⟩ := hplane f hf
    constructor <;> linarith

theorem fold_add_rows {R : ℕ} (K J : Lattice → Lattice → ℝ)
    (hK : ∀ x, Summable (K x)) (hJ : ∀ x, Summable (J x)) :
    planeFold R (K+J) = planeFold R K + planeFold R J := by
  ext x y
  rw [Matrix.add_apply]
  unfold planeFold foldKernel
  exact ((hK _).subtype _).tsum_add ((hJ _).subtype _)

/-- The lift keeps symmetry, zero row sums, periodicity and the prescribed fold. -/
theorem lifted_algebra (hLift : CutShortestLift.Stmt) {g : Grid} (hfine : 3 ≤ g.fine)
    (κ : Lattice → ℝ) (K : Matrix g.X g.X ℝ)
    (hκ : ∀ x y, convKer κ x y = convKer κ y x)
    (hκsum : ∀ x, HasSum (convKer κ x) 0)
    (hsym : K.transpose = K) (hsum : ∀ x, ∑ y, K x y = 0)
    (hJsym : (planeFold g.fine (convKer κ)).transpose = planeFold g.fine (convKer κ))
    (hJsum : ∀ x, ∑ y, planeFold g.fine (convKer κ) x y = 0) :
    let Kp := liftedK g.fine κ K
    (∀ x y, Kp x y = Kp y x) ∧ (∀ x, HasSum (Kp x) 0) ∧
      PlanePeriodic g Kp ∧ planeFold g.fine Kp = K := by
  let J := planeFold g.fine (convKer κ)
  let D := K-J
  have hDsym : D.transpose = D := by rw [show D = K-J from rfl, Matrix.transpose_sub, hsym, hJsym]
  have hDsum (x : g.X) : ∑ y, D x y = 0 := by
    simp [D, J, Matrix.sub_apply, Finset.sum_sub_distrib, hsum, hJsum]
  obtain ⟨_, _, hfold, hperiod, hsymm, hrow, _⟩ := hLift g.fine hfine D
  have hr := hrow hDsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    change convKer κ x y + shortestLift g.fine D x y =
      convKer κ y x + shortestLift g.fine D y x
    rw [hκ, hsymm hDsym]
  · intro x
    change HasSum (fun y => convKer κ x y + shortestLift g.fine D x y) 0
    simpa only [zero_add] using (hκsum x).add (hr x)
  · intro x y z
    change convKer κ (x+g.fine • z) (y+g.fine • z) +
      shortestLift g.fine D (x+g.fine • z) (y+g.fine • z) =
      convKer κ x y + shortestLift g.fine D x y
    rw [hperiod]
    simp [convKer]
  · unfold liftedK
    rw [fold_add_rows _ _ (fun x => (hκsum x).summable) (fun x => (hr x).summable)]
    change J + planeFold g.fine (shortestLift g.fine D) = K
    rw [hfold]
    dsimp [D]
    abel

theorem entry_add_bound {b u r s t : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hr : t ≤ r) (hs : t ≤ s) (d : ℕ) (x y : ℝ)
    (hx : |x| ≤ b * Real.exp (-r*d)) (hy : |y| ≤ u * Real.exp (-s*d)) :
    |x+y| ≤ (b+u) * Real.exp (-t*d) := by
  have h1 : Real.exp (-r*d) ≤ Real.exp (-t*d) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have h2 : Real.exp (-s*d) ≤ Real.exp (-t*d) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (hx.trans (mul_le_mul_of_nonneg_left h1 hb))
    (hy.trans (mul_le_mul_of_nonneg_left h2 hu)))

end SigmaModel.Pred.Forms
