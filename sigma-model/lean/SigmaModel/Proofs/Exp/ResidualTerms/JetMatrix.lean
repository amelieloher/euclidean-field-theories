module

public import SigmaModel.Proofs.Exp.ResidualTerms.JetBudget
public import SigmaModel.Proofs.Exp.ResidualTerms.MatrixBudget

/-!
# Matrix derivative budgets on support coefficients (L1625–L1628)

The coefficientwise product estimate applies before summing any matrix index.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jetMass_zero (q : ℝ) (r : ℕ) (z : E) :
    jetMass (I := I) q r z (fun _ _ => 0) = 0 := by
  simp [jetMass, coefficient, Bg.jetNorm, Bg.jetNormOver]

theorem jetMass_sum {K : Type*} (q : ℝ) (hq : 0 ≤ q) (r : ℕ) (z : E)
    (S : Finset K) (f : K → E → Finset I → ℝ)
    (hf : ∀ k ∈ S, ∀ R, ContDiffAt ℝ r (fun v => f k v R) z) :
    jetMass q r z (fun v R => ∑ k ∈ S, f k v R) ≤ ∑ k ∈ S, jetMass q r z (f k) := by
  induction S using Finset.induction_on with
  | empty => simp [jetMass_zero]
  | insert k S hk ih =>
    simp_rw [Finset.sum_insert hk]
    have h := fun l hl => hf l (Finset.mem_insert_of_mem hl)
    exact (jetMass_add q hq r z (f k) _ (hf k (Finset.mem_insert_self _ _))
      (fun R => ContDiffAt.sum fun l hl => h l hl R)).trans (add_le_add_right (ih h) _)

/-- Matrix entries are smooth at the expansion point for every block restriction. -/
def SmoothMatrix (r : ℕ) (z : E) (F : E → Finset I → Matrix J J ℝ) : Prop :=
  ∀ R i j, ContDiffAt ℝ r (fun v => F v R i j) z

omit [Fintype I] [DecidableEq I] in
theorem SmoothMatrix.mul {r : ℕ} {z : E} {F G : E → Finset I → Matrix J J ℝ}
    (hf : SmoothMatrix r z F) (hg : SmoothMatrix r z G) :
    SmoothMatrix r z (fun v R => F v R * G v R) := by
  intro R i j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (hf R i k).mul (hg R k j)

/-- A uniform absolute row bound including the derivatives of each support coefficient. -/
def JetRowBound (q : ℝ) (r : ℕ) (z : E) (F : E → Finset I → Matrix J J ℝ)
    (B : ℝ) : Prop :=
  SmoothMatrix r z F ∧ ∀ i, ∑ j, jetMass q r z (fun v R => F v R i j) ≤ B

theorem JetRowBound.mono {q a b : ℝ} {r : ℕ} {z : E} {F : E → Finset I → Matrix J J ℝ}
    (h : JetRowBound q r z F a) (hab : a ≤ b) : JetRowBound q r z F b :=
  ⟨h.1, fun i => (h.2 i).trans hab⟩

theorem JetRowBound.add {q a b : ℝ} {r : ℕ} {z : E} {F G : E → Finset I → Matrix J J ℝ}
    (hq : 0 ≤ q) (hf : JetRowBound q r z F a) (hg : JetRowBound q r z G b) :
    JetRowBound q r z (fun v R => F v R + G v R) (a + b) := by
  refine ⟨fun R i j => (hf.1 R i j).add (hg.1 R i j), fun i => ?_⟩
  refine (Finset.sum_le_sum fun j _ => jetMass_add q hq r z _ _
    (fun R => hf.1 R i j) (fun R => hg.1 R i j)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (hf.2 i) (hg.2 i)

theorem JetRowBound.mul {q a b : ℝ} {r : ℕ} {z : E} {F G : E → Finset I → Matrix J J ℝ}
    (hq : 1 ≤ q) (hf : JetRowBound q r z F a) (hg : JetRowBound q r z G b) :
    JetRowBound q r z (fun v R => F v R * G v R) (a * b) := by
  refine ⟨hf.1.mul hg.1, fun i => ?_⟩
  calc
    _ ≤ ∑ j, ∑ k, jetMass q r z (fun v R => F v R i k * G v R k j) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [Matrix.mul_apply]
      exact jetMass_sum q (zero_le_one.trans hq) r z _ _
        (fun k _ R => (hf.1 R i k).mul (hg.1 R k j))
    _ ≤ ∑ j, ∑ k, jetMass q r z (fun v R => F v R i k) *
        jetMass q r z (fun v R => G v R k j) := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        jetMass_mul q hq r z _ _ (fun R => hf.1 R i k) (fun R => hg.1 R k j)
    _ = ∑ k, jetMass q r z (fun v R => F v R i k) *
        ∑ j, jetMass q r z (fun v R => G v R k j) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ k, jetMass q r z (fun v R => F v R i k) * b := by
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hg.2 k) (jetMass_nonneg _ (zero_le_one.trans hq) _ _ _)
    _ = _ * b := by rw [Finset.sum_mul]
    _ ≤ a * b := by
      apply mul_le_mul_of_nonneg_right (hf.2 i)
      exact (Finset.sum_nonneg fun j _ =>
        jetMass_nonneg _ (zero_le_one.trans hq) _ _ _).trans (hg.2 i)

private theorem jet_const (r : ℕ) (z : E) (a : ℝ) :
    Bg.jetNorm r (fun _ : E => a) z = |a| := by
  unfold Bg.jetNorm Bg.jetNormOver
  rw [Finset.sum_eq_single 0]
  · simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  · intro k _ hk
    rw [iteratedFDeriv_const_of_ne hk]
    simp
  · simp

theorem jetMass_const (q : ℝ) (r : ℕ) (z : E) (f : Finset I → ℝ) :
    jetMass q r z (fun _ => f) = mass q f := by
  unfold jetMass mass
  simp_rw [jet_const]

theorem RowBound.toJet {q a : ℝ} {F : Finset I → Matrix J J ℝ}
    (h : RowBound q F a) (r : ℕ) (z : E) :
    JetRowBound q r z (fun _ => F) a := by
  refine ⟨fun _ _ _ => contDiffAt_const, fun i => ?_⟩
  simpa only [jetMass_const] using h i

theorem jetMass_mask (q : ℝ) (r : ℕ) (z : E) (f : E → ℝ) (Q : Finset I) :
    jetMass q r z (fun v R => if Q ⊆ R then f v else 0) =
      q ^ Q.card * Bg.jetNorm r f z := by
  unfold jetMass
  simp_rw [coefficient_mask]
  rw [Finset.sum_eq_single Q]
  · simp
  · intro P _ hp
    have h : Q ≠ P := Ne.symm hp
    simp [h, Bg.jetNorm, Bg.jetNormOver]
  · simp

theorem JetRowBound.entry_mul {q a b : ℝ} {r : ℕ} {z : E}
    {F : E → Finset I → Matrix J J ℝ} (hq : 1 ≤ q) (hF : JetRowBound q r z F a)
    (g : J → J → E → ℝ) (hg : ∀ i j, ContDiffAt ℝ r (g i j) z)
    (hgb : ∀ i j, Bg.jetNorm r (g i j) z ≤ b) :
    JetRowBound q r z (fun v R i j => F v R i j * g i j v) (a * b) := by
  refine ⟨fun R i j => (hF.1 R i j).mul (hg i j), fun i => ?_⟩
  have he (j : J) : jetMass q r z (fun v : E => fun _ : Finset I => g i j v) =
      Bg.jetNorm r (g i j) z := by
    simpa using jetMass_mask q r z (g i j) (∅ : Finset I)
  calc
    _ ≤ ∑ j, jetMass q r z (fun v R => F v R i j) * b := by
      apply Finset.sum_le_sum
      intro j _
      refine (jetMass_mul q hq r z _ _ (fun R => hF.1 R i j) (fun _ => hg i j)).trans ?_
      rw [he j]
      exact mul_le_mul_of_nonneg_left (hgb i j)
        (jetMass_nonneg _ (zero_le_one.trans hq) _ _ _)
    _ = _ * b := by rw [Finset.sum_mul]
    _ ≤ a * b := by
      apply mul_le_mul_of_nonneg_right (hF.2 i)
      exact (Bg.JetNormNonneg.proof r _ z).trans (hgb i i)

variable [DecidableEq J]

theorem JetRowBound.one (q : ℝ) (r : ℕ) (z : E) :
    JetRowBound (I := I) (J := J) q r z (fun _ _ => 1) 1 :=
  (RowBound.one q).toJet r z

theorem JetRowBound.pow {q a : ℝ} {r : ℕ} {z : E} {F : E → Finset I → Matrix J J ℝ}
    (hq : 1 ≤ q) (hF : JetRowBound q r z F a) (k : ℕ) :
    JetRowBound q r z (fun v R => F v R ^ k) (a ^ k) := by
  induction k with
  | zero => simpa using JetRowBound.one (I := I) (J := J) q r z
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hq hF

end SigmaModel.ResidualWalks
