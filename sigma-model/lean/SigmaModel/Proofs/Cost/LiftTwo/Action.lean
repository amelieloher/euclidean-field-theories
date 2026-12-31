module

public import SigmaModel.Proofs.Cost.LiftTwo.Algebra
public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Proofs.Loc.Reflection.Density
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable

/-! The ordered-pair action in L4804 and linearity under the forward average, L4915. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.CostLiftTwo

open FormCalc

noncomputable section

variable {n J : ℕ} {X : TorusChain}

/-- Evaluation of the unit plane generators in microscopic spin coordinates. -/
def rotEval {G : Type*} (q : Config G n) : Matrix (G × Fin n) (LiftLabel G n) ℝ :=
  Matrix.of fun x a => liftGenerator (pinBasis a) x.1 (q x.1) x.2

open Classical in
theorem basis_eval {G : Type*} (q : Config G n) (x : G × Fin n) (a : LiftLabel G n) :
    rotEval q x a = if x.1 = a.1 then Bg.planeGenerator a.2 (q x.1) x.2 else 0 := by
  classical
  rcases a with ⟨y, τ⟩
  simp only [rotEval, Matrix.of_apply, liftGenerator, sum_apply,
    smul_apply, pinBasis]
  by_cases h : x.1 = y
  · subst y
    simp [Pi.single_apply, Prod.mk.injEq]
  · simp [h]

theorem generator_eval {G : Type*} [Fintype G] (q : Config G n)
    (A : LiftLabel G n → ℝ) (x : G × Fin n) :
    liftGenerator A x.1 (q x.1) x.2 = ∑ a, rotEval q x a * A a := by
  classical
  simp only [liftGenerator, sum_apply, smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [basis_eval]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.sum_eq_single x.1]
  · simp; ring
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem wedge_matrix {G A : Type*} [Fintype A] (M : Matrix (G × Fin n) A ℝ)
    (C : Matrix A A ℝ) (I : Idx G n 2) :
    rotWedge (fun a x => M x a) C I =
      (liftTensor M C (I 0) (I 1) - liftTensor M C (I 1) (I 0)) / 2 := by
  simp only [rotWedge, wedgeArr, Bg.wedgeCoeffs, tensor_entry, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;>
    apply Finset.sum_congr rfl <;> intro b _ <;> ring

theorem pinTwo_eval {G : Type*} [Fintype G] (q : Config G n)
    (C : Matrix (LiftLabel G n) (LiftLabel G n) ℝ) (I : Idx G n 2) :
    pinTwo C q I =
      (liftTensor (rotEval q) C (I 0) (I 1) - liftTensor (rotEval q) C (I 1) (I 0)) / 2 :=
  wedge_matrix _ C I

theorem costAction_eq {R : ℕ} [NeZero R] {A : Type*} [Fintype A]
    (P : Matrix (LiftLabel (Site R R) n) A ℝ) (F : Matrix A A ℝ)
    (q : Config (Site R R) n) : costTwoAction P F q = pinTwo (liftTensor P F) q := by
  classical
  have h (a : A) (x : Site R R × Fin n) :
      liftGenerator (P *ᵥ Pi.single a 1) x.1 (q x.1) x.2 = (rotEval q * P) x a := by
    rw [generator_eval, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  funext I
  unfold costTwoAction
  simp_rw [h]
  rw [wedge_matrix, pinTwo_eval, tensor_comp]

theorem pinTwo_sum {G : Type*} [Fintype G] {A : Type*} (s : Finset A)
    (C : A → Matrix (LiftLabel G n) (LiftLabel G n) ℝ) (q : Config G n)
    (I : Idx G n 2) :
    pinTwo (∑ a ∈ s, C a) q I = ∑ a ∈ s, pinTwo (C a) q I := by
  classical
  simp only [pinTwo, rotWedge, Matrix.sum_apply, Finset.sum_mul, Finset.sum_div]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := s)]

/-- The copy matrix reads both ancestor labels. -/
theorem copied_tensor {t : ℕ → ℕ} [∀ i, NeZero (t i)]
    (g : ℕ → StepGrid) (k : ℕ)
    (F : Matrix (LiftLabel ((rectChain t t).Grp k) n)
      (LiftLabel ((rectChain t t).Grp k) n) ℝ) :
    liftTensor ((rectChain t t).liftCopy g 0 k)
        (F.submatrix
          (fun a => (cast (congrArg (rectChain t t).Grp (Nat.zero_add k)) a.1, a.2))
          (fun a => (cast (congrArg (rectChain t t).Grp (Nat.zero_add k)) a.1, a.2))) =
      readTensor (ancestorLabel g k) F := by
  classical
  let f (a : LiftLabel ((rectChain t t).Grp 0) n) :=
    ((rectChain t t).liftAncestor g 0 k a.1, a.2)
  have h : (rectChain t t).liftCopy (n := n) g 0 k =
      Matrix.of fun a b => if f a = b then 1 else 0 := by
    ext a b
    rcases b with ⟨y, τ⟩
    simp only [TorusChain.liftCopy, liftPlaneKernel, Matrix.of_apply, f, Prod.mk.injEq]
    by_cases he : a.2 = τ <;> simp [he]
  rw [h, tensor_read]
  rfl

/-- Measurable rotation evaluation is bounded on the finite spin product. -/
theorem rotEval_continuous {G : Type*} [Fintype G] (a : LiftLabel G n)
    (x : G × Fin n) :
    Continuous (fun q : Config G n => rotEval q x a) := by
  unfold rotEval
  change Continuous (fun q : Config G n => liftGenerator (pinBasis a) x.1 (q x.1) x.2)
  fun_prop

theorem rotEval_bounded {G : Type*} [Fintype G] (a : LiftLabel G n) (x : G × Fin n) :
    ∃ C : ℝ, ∀ q : Config G n, ‖rotEval q x a‖ ≤ C := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (rotEval_continuous a x).continuousOn
  exact ⟨C, fun q => hC q trivial⟩

/-- Evaluation of a coefficient field with finite moments preserves those moments. -/
theorem pinTwo_memLp {Ω G : Type*} [Fintype G] [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ)
    (q : Ω → Config G n) (hq : Measurable q)
    (C : Ω → Matrix (LiftLabel G n) (LiftLabel G n) ℝ)
    (hC : ∀ a b, MemLp (fun ω => C ω a b) (ENNReal.ofReal p) μ) (I : Idx G n 2) :
    MemLp (fun ω => pinTwo (C ω) (q ω) I) (ENNReal.ofReal p) μ := by
  classical
  have hm (x y : G × Fin n) (a b : LiftLabel G n) :
      MemLp (fun ω => rotEval (q ω) x a * rotEval (q ω) y b * C ω a b)
        (ENNReal.ofReal p) μ := by
    obtain ⟨A, hA⟩ := rotEval_bounded a x
    obtain ⟨B, hB⟩ := rotEval_bounded b y
    have hma := (rotEval_continuous a x).measurable.comp hq
    have hmb := (rotEval_continuous b y).measurable.comp hq
    -- Dominate the product by the constant multiple of the coefficient.
    apply ((hC a b).const_mul (max A 0 * max B 0)).mono
      ((hma.mul hmb).aemeasurable.mul (hC a b).aemeasurable).aestronglyMeasurable
    filter_upwards [] with ω
    change ‖rotEval (q ω) x a * rotEval (q ω) y b * C ω a b‖ ≤
      ‖max A 0 * max B 0 * C ω a b‖
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ max A 0 * max B 0)]
    gcongr
    · exact (hA (q ω)).trans (le_max_left _ _)
    · exact (hB (q ω)).trans (le_max_left _ _)
  simp_rw [pinTwo_eval, tensor_entry, div_eq_mul_inv]
  apply MemLp.mul_const
  apply MemLp.sub
  · exact memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun b _ => hm _ _ a b
  · exact memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun b _ => hm _ _ a b

end
end SigmaModel.CostLiftTwo
