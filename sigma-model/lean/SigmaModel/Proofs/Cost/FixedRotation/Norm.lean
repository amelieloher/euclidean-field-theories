module

public import SigmaModel.Proofs.Cost.FixedRotation.Arrays
public import SigmaModel.Proofs.Cost.PathLength.LossNorm
public import SigmaModel.Proofs.Cost.Adjoint.SlowTest
public import SigmaModel.Proofs.Cost.Copied.Pairing

/-! Slow-norm calculus for the finite sum at L4953–L4961. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal InnerProductSpace
namespace SigmaModel.CostFixedRotation

open FormCalc CostTraceLow Bg CostAdjoint

variable {n R : ℕ} [NeZero R] {β r m : ℝ}
local notation "Ω" => Config (Site R R) n
local notation "ν" => torusLaw β R R n
local notation "Field" => Ω → Idx (Site R R) n 1 → ℝ

theorem cls_smul {ι : Type} [Fintype ι] {d : ℕ} {μ : Measure (Config ι n)}
    (c : ℝ) (W : Config ι n → Idx ι n d → ℝ)
    (hW : MemLp (fun q => arr (W q)) 2 μ) :
    cls μ (c • W) = c • cls μ W := by
  have he : (fun q => arr ((c • W) q)) = c • (fun q => arr (W q)) := by
    funext q
    apply PiLp.ext
    intro I
    simp [arr, mul_left_comm]
  have hm : MemLp (fun q => arr ((c • W) q)) 2 μ := he ▸ hW.const_smul c
  simp only [cls, dite_eq_left hm, dite_eq_left hW, ← map_smul]
  congr 1
  exact Lp.ext (by
    filter_upwards [hm.coeFn_toLp, hW.coeFn_toLp, Lp.coeFn_smul c (hW.toLp _)] with q h₁ h₂ h₃
    rw [h₁, h₃]
    change arr ((c • W) q) = c • ((hW.toLp _) q)
    rw [h₂]
    exact congrFun he q)

theorem slowNorm_smul {Q : Finset (Site R R)} (c : ℝ) (U : Field)
    (hn : 0 < n) (hU : ∀ I, Measurable (fun q => U q I) ∧ ∃ C, ∀ q, ‖U q I‖ ≤ C) :
    slowNorm β r Q m (c • U) ν = ENNReal.ofReal |c| * slowNorm β r Q m U ν := by
  unfold slowNorm
  have he (η : Ω) : (boxPair β r Q (c • U) η).fst = c • (boxPair β r Q U η).fst := by
    have h := box_memLp hn β Q U hU η
    have he' : boxArr Q (c • U) η = c • boxArr Q U η := rfl
    simp only [boxPair, boxCls, he', cls_smul c _ h, minPair]
    have he'' : WithLp.toLp 2 (c • cls (condLaw β Q η) (boxArr Q U η),
        (0 : FormSp ℝ (condLaw β Q η) 2)) =
        c • WithLp.toLp 2 (cls (condLaw β Q η) (boxArr Q U η),
          (0 : FormSp ℝ (condLaw β Q η) 2)) := by
      apply WithLp.ofLp_injective 2
      simp
    rw [he'', map_smul]
    rfl
  simp_rw [he, norm_smul, Real.norm_eq_abs]
  change eLpNorm (|c| • fun η => ‖(boxPair β r Q U η).fst‖) _ _ = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (abs_nonneg c)]

/-- A bound against all graph tests gives the corresponding slow norm bound. -/
theorem slowNorm_of_label (hDual : NormDual.Stmt) (hn : 0 < n) (hβ : 0 < β)
    (hr : 0 < r) (hm : 1 < m) (Q : Finset (Site R R)) (U : Field)
    (hU : ∀ I, Measurable (fun q => U q I) ∧ ∃ C, ∀ q, ‖U q I‖ ≤ C)
    (C : ℝ) (hC : 0 ≤ C)
    (hPair : ∀ v, IsExteriorWeight ν Q m v →
      ∀ (V : Field) (dV : Ω → Idx (Site R R) n 2 → ℝ),
      Measurable V → Measurable dV →
      (∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η) ∧
        IsClass (boxCls β Q dV η) (boxArr Q dV η) ∧
        WithLp.toLp 2 (boxCls β Q V η, boxCls β Q dV η) ∈
          extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1) →
      costOneTestNorm β Q V dV ≤ 1 → |costBoxPairing β Q v U V| ≤ C) :
    slowNorm β r Q (2*m) U ν ≤ ENNReal.ofReal C := by
  have hM : Measurable U := Measurable.of_eval fun I => (hU I).1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn β R R
  have hμ := (Bg.TorusDisintegration.proof n hn β R R).2 Q
  have hEq (W : Field) (η : Ω) :
      boxArr Q W η (Q.restrict η) = fun I => W η (idxIn Q I) := by
    have h : glue Q (Q.restrict η) η = η := by
      funext x
      by_cases hx : x ∈ Q <;> simp [glue, hx]
    funext I
    change W (glue Q (Q.restrict η) η) (idxIn Q I) = _
    rw [h]
  have hloc : MemLp (fun η => arr (boxArr Q U η (Q.restrict η))) 2 ν := by
    simp_rw [hEq]
    apply MemLp.of_eval_piLp
    intro I
    obtain ⟨h,C,hC'⟩ := hU (idxIn Q I)
    simpa [arr] using MemLp.of_bound h.aestronglyMeasurable C
      (Filter.Eventually.of_forall hC')
  apply ((hDual ℝ n 1 R R hn β r hβ hr Q ν hμ m hm U hM hloc).2.2.2 C hC).2
  intro v hv Φ hΦ hΦnorm
  simp_rw [hEq] at hΦnorm
  obtain ⟨V,dV,hV,hdV,_,_,hrep,hnorm,_⟩ :=
    CostAdjoint.exists_slow_test (β := β) (r := r) Q hn Φ hΦ hΦnorm
  have hg (η : Ω) : WithLp.toLp 2 (boxCls β Q V η, boxCls β Q dV η) ∈
      extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1 := by
    rw [(hrep η).2.2.1, (hrep η).2.2.2]
    change boxPair β r Q Φ η ∈ _
    exact Submodule.starProjection_apply_mem _ _
  have hb := hPair v hv V dV hV hdV
    (Filter.Eventually.of_forall fun η => ⟨(hrep η).1, (hrep η).2.1, hg η⟩) hnorm
  change |∫ η, Real.sqrt (v η) * ⟪(boxPair β r Q Φ η).fst, boxCls β Q U η⟫_ℝ ∂ν| ≤ C
  have he : (fun η => Real.sqrt (v η) * ⟪(boxPair β r Q Φ η).fst, boxCls β Q U η⟫_ℝ) =
      fun η => Real.sqrt (v η) * ⟪boxCls β Q V η, boxCls β Q U η⟫_ℝ := by
    funext η
    rw [(hrep η).2.2.1]
  rw [he]
  exact hb

section History

variable {J L : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "G" => Site (t 0) (t 0)
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n

/-- The unaveraged form of an array lifted to the microscopic sites. -/
noncomputable def liftedForm (D : ℕ → LiftStepData n L) {i : ℕ} (F : FutureArray X n J i)
    (q : Ξ) : Idx G n 1 → ℝ :=
  pinOne ((X).pinProduct D 0 i q *ᵥ F.coeff q) (q 0)

private theorem pinOne_sum {G' : Type} {ι : Type} [Fintype ι]
    (A : ι → LiftLabel G' n → ℝ) (q : Config G' n) :
    pinOne (∑ i, A i) q = ∑ i, pinOne (A i) q := by
  classical
  funext I
  simp only [pinOne, oneArr, liftGenerator, sum_apply, smul_apply, Finset.sum_apply]
  change (EuclideanSpace.proj (I 0).2) (∑ τ : Bg.RotPlane n,
      (∑ i, A i ((I 0).1,τ)) • Bg.planeGenerator τ (q (I 0).1)) =
    ∑ i, (EuclideanSpace.proj (I 0).2) (∑ τ : Bg.RotPlane n,
      A i ((I 0).1,τ) • Bg.planeGenerator τ (q (I 0).1))
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_comm

private theorem pinOne_add {G' : Type} (A B : LiftLabel G' n → ℝ) (q : Config G' n) :
    pinOne (A+B) q = pinOne A q + pinOne B q := by
  let F : Fin 2 → LiftLabel G' n → ℝ := ![A,B]
  simpa [F, Fin.sum_univ_two] using pinOne_sum F q

private theorem pinOne_smul {G' : Type} (c : ℝ) (A : LiftLabel G' n → ℝ) (q : Config G' n) :
    pinOne (c • A) q = c • pinOne A q := by
  funext I
  simp only [pinOne, oneArr,liftGenerator, sum_apply, smul_apply, Pi.smul_apply, smul_eq_mul]
  change (EuclideanSpace.proj (I 0).2) (∑ τ : Bg.RotPlane n,
      (c * A ((I 0).1,τ)) • Bg.planeGenerator τ (q (I 0).1)) =
    c * (EuclideanSpace.proj (I 0).2) (∑ τ : Bg.RotPlane n,
      A ((I 0).1,τ) • Bg.planeGenerator τ (q (I 0).1))
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem liftArray_exists (D : ℕ → LiftStepData n L) {k : ℕ} (hk : k ≤ J)
    (hs : ∀ l < k, LiftSmoothKernel ((D l).kernel X l)) (F : FutureArray X n J k) :
    ∀ i ≤ k, ∃ A : FutureArray X n J i, ∀ q : Ξ,
      A.coeff q = (X).pinProduct D i k q *ᵥ F.coeff q := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨F, fun q => ?_⟩
    have h : (X).pinProduct D k k q = 1 := by
      classical
      rw [TorusChain.pinProduct, dite_eq_left rfl]
      ext a b
      rw [Matrix.submatrix_apply, id_eq]
      have he : cast (congrArg (fun j => LiftLabel ((X).Grp j) n) (rfl : k = k)) b = b := by
        rfl
      rw [he]
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    rw [h, Matrix.one_mulVec]
  | of_succ i hi ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨A.liftStep D (hi.trans_le hk) (hs i hi), fun q => ?_⟩
    rw [CostLiftOne.pinProduct_first D q hi, ← Matrix.mulVec_mulVec, ← hA q]
    unfold FutureArray.liftStep
    rw [TorusChain.liftHistoryStep, dite_eq_left (hi.trans_le hk)]

theorem liftedForm_continuous (D : ℕ → LiftStepData n L) {i : ℕ} (hi : i ≤ J)
    (hs : ∀ l < i, LiftSmoothKernel ((D l).kernel X l)) (F : FutureArray X n J i) :
    Continuous (liftedForm D F) := by
  obtain ⟨A,hA⟩ := liftArray_exists D hi hs F 0 (Nat.zero_le i)
  have he : liftedForm D F = fun q => pinOne (A.coeff q) (q 0) := by
    funext q
    unfold liftedForm
    rw [← hA q]
  rw [he]
  apply continuous_pi
  intro I
  unfold pinOne oneArr liftGenerator
  simp only [sum_apply, smul_apply]
  change Continuous (fun q : Ξ => (EuclideanSpace.proj (I 0).2)
    (∑ τ : Bg.RotPlane n, A.coeff q ((I 0).1,τ) •
      Bg.planeGenerator τ (q 0 (I 0).1)))
  apply (EuclideanSpace.proj (I 0).2).continuous.comp
  apply continuous_finsetSum
  intro τ _
  exact (A.continuous_coeff _).smul ((Bg.planeGenerator τ).continuous.comp
    (continuous_subtype_val.comp ((continuous_apply _).comp (continuous_apply 0))))

theorem liftedForm_scale (D : ℕ → LiftStepData n L) {i : ℕ} (F : FutureArray X n J i)
    (c : ℝ) (q : Ξ) :
    liftedForm D (F.scale c) q = c • liftedForm D F q := by
  unfold liftedForm
  change pinOne ((X).pinProduct D 0 i q *ᵥ (c • F.coeff q)) (q 0) = _
  let η : Config G n := q 0
  change pinOne ((X).pinProduct D 0 i q *ᵥ (c • F.coeff q)) η =
    c • pinOne ((X).pinProduct D 0 i q *ᵥ F.coeff q) η
  have he : (X).pinProduct D 0 i q *ᵥ (c • F.coeff q) =
      c • ((X).pinProduct D 0 i q *ᵥ F.coeff q) := by
    ext a
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  rw [he, pinOne_smul]

theorem liftedForm_split (D : ℕ → LiftStepData n L) {i : ℕ} (hi : i ≤ J)
    (F : FutureArray X n J i) (q : Ξ) :
    liftedForm D F q = liftedForm D (F.horizontal hi) q + liftedForm D (F.vertical hi) q := by
  have he := split_coeffs (q ⟨i,by omega⟩) (F.coeff q)
  rw [← F.horizontal_eq hi q] at he
  change (F.horizontal hi).coeff q + (F.vertical hi).coeff q = F.coeff q at he
  unfold liftedForm
  let η : Config G n := q 0
  change pinOne ((X).pinProduct D 0 i q *ᵥ F.coeff q) η =
    pinOne ((X).pinProduct D 0 i q *ᵥ (F.horizontal hi).coeff q) η +
      pinOne ((X).pinProduct D 0 i q *ᵥ (F.vertical hi).coeff q) η
  rw [← pinOne_add, ← Matrix.mulVec_add, he]

theorem liftHatOne_eq (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    {i : ℕ} (F : FutureArray X n J i) :
    (X).pinHatOne D g b i F.coeff = hatArray X g b (liftedForm D F) := rfl

theorem liftedForm_telescope (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid)
    {k : ℕ} (F : FutureArray X n J k) (hk : k ≤ J)
    (hs : ∀ l < k, LiftSmoothKernel ((D l).kernel X l)) (q : Ξ) :
    CostLiftOne.copyForm g k (fun a q => F.coeff q a) q =
      liftedForm D F q + ∑ l : Fin k, liftedForm D (F.defect D g hk l.isLt (hs l l.isLt)) q := by
  have he := copy_telescope D g k (fun a q => F.coeff q a) q
  unfold liftedForm CostLiftOne.copyForm
  let η : Config G n := q 0
  change pinOne (CostLiftOne.readCopy g k (fun a => F.coeff q a)) η =
    pinOne ((X).pinProduct D 0 k q *ᵥ F.coeff q) η + ∑ l : Fin k,
      pinOne ((X).pinProduct D 0 l q *ᵥ (F.defect D g hk l.isLt (hs l l.isLt)).coeff q) η
  rw [he, pinOne_add, pinOne_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [FutureArray.defect_eq]

end History
end SigmaModel.CostFixedRotation

