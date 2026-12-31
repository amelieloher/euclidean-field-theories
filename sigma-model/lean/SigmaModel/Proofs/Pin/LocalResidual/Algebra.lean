module

public import SigmaModel.Statements.Pin.Local
public import SigmaModel.Proofs.Lift.Growth.WordBounds
public import SigmaModel.Proofs.Lift.Gluing.Derivative

/-! Local algebra for the source and input divergence, L4402 and L4555. -/

public section

open scoped Matrix RealInnerProductSpace Topology
namespace SigmaModel.PinLocalResidual

open Bg

theorem basisDeriv_const {G : Type} {n : ℕ} (a : LiftLabel G n) (q : Config G n) (c : ℝ) :
    liftBasisDeriv a (fun _ => c) q = 0 := by
  simp [liftBasisDeriv, locWordDeriv, iteratedFDeriv_succ_const]

theorem basisDeriv_of_site_const {G : Type} [DecidableEq G] {n : ℕ}
    (a : LiftLabel G n) (q : Config G n) (f : Config G n → ℝ)
    (h : ∀ t : Sph n, f (Function.update q a.1 t) = f q) :
    liftBasisDeriv a f q = 0 := by
  rw [← basisDeriv_const a q (f q)]
  apply LiftGluingTools.basisDeriv_congr a a q q f (fun _ => f q) 0
  exact Filter.Eventually.of_forall fun t => by
    rw [LiftGluingTools.siteCurve_update, h, add_zero]

theorem generator_bound {G : Type} {n : ℕ} (a : LiftLabel G n → ℝ) (x : G) :
    ‖liftGenerator a x‖ ≤ ∑ τ : RotPlane n, |a (x,τ)| := by
  unfold liftGenerator
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (LiftGrowth.plane_unit τ).2

theorem generator_eval_bound {G : Type} {n : ℕ} (a : LiftLabel G n → ℝ)
    (x : G) (q : Sph n) :
    ‖liftGenerator a x q‖ ≤ ∑ τ : RotPlane n, |a (x,τ)| := by
  exact ((liftGenerator a x).le_opNorm (q : Amb n)).trans (by simpa using generator_bound a x)

theorem generator_zero_at {G : Type} {n : ℕ} (a : LiftLabel G n → ℝ) (x : G)
    (h : ∀ τ, a (x,τ) = 0) : liftGenerator a x = 0 := by
  unfold liftGenerator
  apply Finset.sum_eq_zero
  intro τ _
  rw [h]
  exact zero_smul ℝ (planeGenerator τ)

theorem planeCoord_bound {n : ℕ} (τ : RotPlane n) (A : Amb n →L[ℝ] Amb n) :
    |liftPlaneCoord τ A| ≤ ‖A‖ := by
  change |(A (EuclideanSpace.single τ.1.1 1)) τ.1.2| ≤ _
  exact (PiLp.norm_apply_le _ _).trans (by simpa using A.le_opNorm (EuclideanSpace.single τ.1.1 1))

theorem comm_bound {G : Type} {n : ℕ} (A B : LiftLabel G n → ℝ) (a : LiftLabel G n) :
    |pinComm A B a| ≤ 2 * (∑ τ, |A (a.1,τ)|) * (∑ τ, |B (a.1,τ)|) := by
  unfold pinComm
  calc
    _ ≤ ‖liftGenerator A a.1 * liftGenerator B a.1 -
        liftGenerator B a.1 * liftGenerator A a.1‖ := planeCoord_bound _ _
    _ ≤ ‖liftGenerator A a.1‖ * ‖liftGenerator B a.1‖ +
        ‖liftGenerator B a.1‖ * ‖liftGenerator A a.1‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ _ := by
      rw [mul_comm (‖liftGenerator B a.1‖), ← two_mul, mul_assoc]
      gcongr
      · exact generator_bound A _
      · exact generator_bound B _

theorem comm_zero_at {G : Type} {n : ℕ} (A B : LiftLabel G n → ℝ) (a : LiftLabel G n)
    (h : (∀ τ, A (a.1,τ) = 0) ∨ (∀ τ, B (a.1,τ) = 0)) :
    pinComm A B a = 0 := by
  rcases h with h | h
  · simp [pinComm, generator_zero_at A a.1 h, liftPlaneCoord, spinMatrix]
  · simp [pinComm, generator_zero_at B a.1 h, liftPlaneCoord, spinMatrix]

open Classical in
theorem pinBasis_apply {I : Type*} (a b : I) :
    pinBasis a b = if b = a then 1 else 0 := by
  simp [pinBasis, Pi.single_apply]

theorem pinBasis_sum_abs {G : Type} {n : ℕ} (a : LiftLabel G n) (x : G) :
    (∑ τ : RotPlane n, |pinBasis a (x,τ)|) ≤ 1 := by
  classical
  by_cases h : x = a.1
  · subst x
    simp [pinBasis_apply, Prod.ext_iff, apply_ite abs]
  · simp [pinBasis_apply, Prod.ext_iff, h]

theorem pinBasis_zero_site {G : Type} {n : ℕ} (a : LiftLabel G n) (x : G)
    (h : x ≠ a.1) (τ : RotPlane n) : pinBasis a (x,τ) = 0 := by
  classical
  simp [pinBasis_apply, Prod.ext_iff, h]

theorem pinComm_basis_range {G : Type} {n : ℕ} (a b c : LiftLabel G n)
    (h : c.1 ≠ a.1 ∨ c.1 ≠ b.1) : pinComm (pinBasis a) (pinBasis b) c = 0 :=
  comm_zero_at _ _ _ (h.imp (pinBasis_zero_site a c.1) (pinBasis_zero_site b c.1))

theorem pinComm_basis_bound {G : Type} {n : ℕ} (a b c : LiftLabel G n) :
    |pinComm (pinBasis a) (pinBasis b) c| ≤ 2 := by
  refine (comm_bound _ _ _).trans ?_
  calc
    _ ≤ (2:ℝ) * 1 * 1 := by
      gcongr
      · exact pinBasis_sum_abs a _
      · exact pinBasis_sum_abs b _
    _ = _ := by ring

private theorem spinMatrix_entry_bound {n : ℕ} (A : Amb n →L[ℝ] Amb n) (i j : Fin n) :
    |spinMatrix A i j| ≤ ‖A‖ := by
  change |(A (EuclideanSpace.single j 1)) i| ≤ _
  exact (PiLp.norm_apply_le _ _).trans (by simpa using A.le_opNorm (EuclideanSpace.single j 1))

theorem vertical_basis_bound {G : Type} {n : ℕ} (a b : LiftLabel G n) (q : Config G n) :
    |pinVertical q (pinBasis a) b| ≤ 1 + 2*n := by
  let A := liftGenerator (pinBasis a) b.1
  let v := (q b.1 : Amb n)
  have hA : ‖A‖ ≤ 1 := (generator_bound _ _).trans (pinBasis_sum_abs a b.1)
  have hv (i : Fin n) : |v i| ≤ 1 := by
    exact (PiLp.norm_apply_le v i).trans (by simp [v])
  have ha (i j : Fin n) : |spinMatrix A i j| ≤ 1 :=
    (spinMatrix_entry_bound A i j).trans hA
  have hm (i : Fin n) : |(spinMatrix A *ᵥ (fun j => v j)) i| ≤ n := by
    unfold Matrix.mulVec dotProduct
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin n, (1:ℝ) :=
        Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact (mul_le_mul (ha i j) (hv j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = _ := by simp
  change |FormCalc.verticalPart v (spinMatrix A) b.2.1.2 b.2.1.1| ≤ _
  unfold FormCalc.verticalPart FormCalc.horizontalPart
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
  refine (abs_sub _ _).trans (add_le_add (ha _ _) ((abs_sub _ _).trans ?_))
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (hm b.2.1.2) (hv b.2.1.1) (abs_nonneg _) (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul (hv b.2.1.2) (hm b.2.1.1) (abs_nonneg _) zero_le_one
  linarith

theorem vertical_basis_range {G : Type} {n : ℕ} (a b : LiftLabel G n) (q : Config G n)
    (h : b.1 ≠ a.1) : pinVertical q (pinBasis a) b = 0 := by
  have hA := generator_zero_at (pinBasis a) b.1 (pinBasis_zero_site a b.1 h)
  simp [pinVertical, hA, spinMatrix, FormCalc.verticalPart, FormCalc.horizontalPart,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]

theorem kernel_basis {X Y : Type} [Fintype Y] {n : ℕ}
    (U : Matrix (LiftLabel X n) (LiftLabel Y n) ℝ) (a : LiftLabel Y n) (x : LiftLabel X n) :
    (U *ᵥ pinBasis a) x = U x a := by
  classical
  simp [Matrix.mulVec, dotProduct, pinBasis_apply, mul_ite]

theorem basisDeriv_left_joint {X Y : Type} {n : ℕ}
    (f : Config X n → Config Y n → ℝ) (q : Config X n) (V : Config Y n) (a : LiftLabel X n) :
    liftBasisDeriv a (fun r => f r V) q =
      liftBasisDeriv (Sum.inl a.1,a.2)
        (fun r : Config (X ⊕ Y) n => f (r ∘ Sum.inl) (r ∘ Sum.inr)) (Sum.elim q V) := by
  classical
  apply LiftGluingTools.basisDeriv_congr _ _ _ _ _ _ 0
  apply Filter.Eventually.of_forall
  intro t
  rw [add_zero]
  congr 1
  · funext y
    apply Subtype.ext
    simp only [Function.comp_apply]
    rw [LocScore.siteCurve_apply a.1 (Bg.Harmonics.plane_skew a.2),
      LocScore.siteCurve_apply (Sum.inl a.1) (Bg.Harmonics.plane_skew a.2)]
    simp
  · funext y
    apply Subtype.ext
    simp [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew a.2), Function.comp_apply]

theorem basisDeriv_right_joint {X Y : Type} {n : ℕ}
    (f : Config X n → Config Y n → ℝ) (q : Config X n) (V : Config Y n) (a : LiftLabel Y n) :
    liftBasisDeriv a (f q) V =
      liftBasisDeriv (Sum.inr a.1,a.2)
        (fun r : Config (X ⊕ Y) n => f (r ∘ Sum.inl) (r ∘ Sum.inr)) (Sum.elim q V) := by
  classical
  apply LiftGluingTools.basisDeriv_congr _ _ _ _ _ _ 0
  apply Filter.Eventually.of_forall
  intro t
  rw [add_zero]
  congr 1
  · funext y
    apply Subtype.ext
    simp [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew a.2), Function.comp_apply]
  · funext y
    apply Subtype.ext
    simp only [Function.comp_apply]
    rw [LocScore.siteCurve_apply a.1 (Bg.Harmonics.plane_skew a.2),
      LocScore.siteCurve_apply (Sum.inr a.1) (Bg.Harmonics.plane_skew a.2)]
    simp

end SigmaModel.PinLocalResidual

