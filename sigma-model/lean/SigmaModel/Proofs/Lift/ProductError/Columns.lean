module

public import SigmaModel.Statements.Lift.Product
public import SigmaModel.Proofs.Lift.CopyMatrices.Proof
public import SigmaModel.Proofs.Tools.History.SmoothKernel

/-! The terminal unit column in L4244 and L4289 has bounded size and initial gradient.
The product is measurable in the future levels starting at its input. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.LiftProductError

open LiftCopyProof Classical

variable {n L J k : ℕ} [NeZero L] {X : TorusChain}

@[expose] noncomputable def column (D : ℕ → LiftStepData n L) (α : LiftLabel (X.Grp k) n)
    (j : ℕ) (q : X.LocHistory J n) : LiftLabel (X.Grp j) n → ℝ :=
  if hj : j ≤ k then
    X.liftHistoryProduct D j (k - j) q *ᵥ
      cast (congrArg (fun l => LiftLabel (X.Grp l) n → ℝ)
        (show k = j + (k - j) by omega)) (Pi.single α 1)
  else 0

private theorem cast_array (B : ∀ j, LiftLabel (X.Grp j) n → ℝ)
    {j l : ℕ} (h : j = l) :
    cast (congrArg (fun t => LiftLabel (X.Grp t) n → ℝ) h) (B j) = B l := by
  subst l
  rfl

private theorem column_eq (D : ℕ → LiftStepData n L) (α : LiftLabel (X.Grp k) n)
    (q : X.LocHistory J n) (B : ∀ j, LiftLabel (X.Grp j) n → ℝ)
    (hk : B k = Pi.single α 1) (hB : ∀ j < k,
      B j = X.liftHistoryStep D q j *ᵥ B (j + 1)) {j : ℕ} (hj : j ≤ k) :
    column D α j q = B j := by
  unfold column
  rw [dite_eq_left hj, ← hk, cast_array B (show k = j + (k - j) by omega),
    TorusChain.liftHistoryProduct]
  exact product_field _ B hB j (k-j) (by omega)

theorem column_terminal (D : ℕ → LiftStepData n L) (α : LiftLabel (X.Grp k) n)
    (q : X.LocHistory J n) : column D α k q = Pi.single α 1 := by
  obtain ⟨B, hk, hB⟩ := exists_fields (X.liftHistoryStep D q) k (Pi.single α 1)
  exact (column_eq D α q B hk hB le_rfl).trans hk

theorem column_step (D : ℕ → LiftStepData n L) (α : LiftLabel (X.Grp k) n)
    (q : X.LocHistory J n) {j : ℕ} (hj : j < k) :
    column D α j q = X.liftHistoryStep D q j *ᵥ column D α (j + 1) q := by
  obtain ⟨B, hk, hB⟩ := exists_fields (X.liftHistoryStep D q) k (Pi.single α 1)
  rw [column_eq D α q B hk hB hj.le, column_eq D α q B hk hB (by omega), hB j hj]

private theorem step_continuous (D : ℕ → LiftStepData n L) {j : ℕ}
    (hs : LiftSmoothKernel ((D j).kernel X j))
    (x : LiftLabel (X.Grp j) n) (y : LiftLabel (X.Grp (j+1)) n) :
    Continuous (fun q : X.LocHistory J n => X.liftHistoryStep D q j x y) := by
  by_cases hj : j < J
  · simp only [TorusChain.liftHistoryStep, dite_eq_left hj]
    let i : Fin J := ⟨j, hj⟩
    have hpair : Continuous (fun q : X.LocHistory J n =>
        ((q i.castSucc : Config (X.Grp j) n),
          (q i.succ : Config (X.Grp (j+1)) n))) :=
      (continuous_apply i.castSucc).prodMk (continuous_apply i.succ)
    have h := (Tools.smoothKernel_continuous hs).comp hpair
    exact (continuous_apply y).comp ((continuous_apply x).comp h)
  · simp only [TorusChain.liftHistoryStep, dite_eq_right hj]
    exact continuous_const

private theorem step_future (D : ℕ → LiftStepData n L) {j : ℕ}
    (hs : LiftSmoothKernel ((D j).kernel X j))
    (x : LiftLabel (X.Grp j) n) (y : LiftLabel (X.Grp (j+1)) n) :
    X.IsLocFuture j (fun q : X.LocHistory J n => X.liftHistoryStep D q j x y) := by
  refine ⟨(step_continuous (J := J) D hs x y).measurable, ?_⟩
  intro q q' h
  by_cases hj : j < J
  · let i : Fin J := ⟨j, hj⟩
    simp only [TorusChain.liftHistoryStep, dite_eq_left hj]
    change (D j).kernel X j (q i.castSucc) (q i.succ) x y =
      (D j).kernel X j (q' i.castSucc) (q' i.succ) x y
    rw [h i.castSucc (by simp [i]), h i.succ (by simp [i])]
  · simp only [TorusChain.liftHistoryStep, dite_eq_right hj]

theorem column_future (D : ℕ → LiftStepData n L) (α : LiftLabel (X.Grp k) n)
    (hs : ∀ j < k, LiftSmoothKernel ((D j).kernel X j)) {i : ℕ} (hi : i ≤ k) :
    X.IsLocFuture i (column (J := J) D α i) := by
  let P (j : ℕ) := X.IsLocFuture j (column (J := J) D α j)
  have hbase : P k := by
    change X.IsLocFuture k (column D α k)
    have he : column (J := J) D α k = fun _ => Pi.single α 1 :=
      funext (column_terminal D α)
    rw [he]
    exact ⟨measurable_const, fun _ _ _ => rfl⟩
  have hstep (j : ℕ) (hj : j < k) (_ : i ≤ j) (ih : P (j + 1)) : P j := by
    have hf := step_future (J := J) D (hs j hj)
    change X.IsLocFuture j (column D α j)
    change X.IsLocFuture (j + 1) (column D α (j + 1)) at ih
    refine ⟨?_, ?_⟩
    · apply Measurable.of_eval
      intro x
      simp only [column_step D α _ hj, Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ (fun y _ =>
        (hf x y).1.mul ((measurable_pi_apply y).comp ih.1))
    · intro q q' h
      rw [column_step D α q hj, column_step D α q' hj]
      have he : X.liftHistoryStep D q j = X.liftHistoryStep D q' j := by
        ext x y
        exact (hf x y).2 h
      rw [he]
      have he' : column D α (j+1) q = column D α (j+1) q' :=
        ih.2 (fun l hl => h l (Nat.le_trans (Nat.le_succ j) hl))
      rw [he']
  exact Nat.decreasingInduction' hstep hi hbase

private theorem sum_row_bound {I : Type*} [Fintype I] {w v : I → ℝ} {a R : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, v i ≤ a) (ha : 0 ≤ a)
    (hR : ∑ i, w i ≤ R) : ∑ i, w i * v i ≤ R * a := by
  calc
    _ ≤ ∑ i, w i * a := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (hw i)
    _ = (∑ i, w i) * a := (Finset.sum_mul ..).symm
    _ ≤ R * a := mul_le_mul_of_nonneg_right hR ha

/-- The row estimate of the copy lemma, using only its geometric recurrence.
This version also covers the zero-depth product. -/
theorem column_bound (D : ℕ → LiftStepData n L) (α : LiftLabel (X.Grp k) n)
    (q : X.LocHistory J n) (g : ℕ → StepGrid) {ρ H₀ : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hH : 0 ≤ H₀) (hk : k ≤ J)
    (hU : ∀ j < k, LiftStepMajorized X (g j) j ((D j).kernel X j) ρ H₀)
    {i : ℕ} (hi : i ≤ k) (x : X.Grp i) :
    ‖liftAtSite (column D α i q) x‖ ≤ 1 + 2 * H₀ / (1 - ρ) := by
  let B := fun j => column D α j q
  let G := fun j => liftSpatialGrad (X.per j).step (fun x (_ : Unit) => liftAtSite (B j) x)
  let P (j : ℕ) := (∀ x, ‖liftAtSite (B j) x‖ ≤ budget ρ H₀ (k-j)) ∧
    ∀ e, ‖G j e ()‖ ≤ 2 * ρ^(k-j)
  have hbase : P k := by
    have h (x : X.Grp k) : ‖liftAtSite (B k) x‖ ≤ 1 := by
      dsimp [B]
      rw [column_terminal]
      exact (basis_norm α x).trans (by unfold unitMass; split <;> norm_num)
    refine ⟨?_, ?_⟩
    · simpa [budget] using h
    · intro e
      simp only [G, liftSpatialGrad, Nat.sub_self, pow_zero, mul_one]
      exact (norm_sub_le _ _).trans ((add_le_add (h _) (h _)).trans (by norm_num))
  have hstep (j : ℕ) (hj : j < k) (_ : i ≤ j) (ih : P (j + 1)) : P j := by
    obtain ⟨W, H, hW, hH', rW, rH, _, _, hact⟩ := hU j hj
    let l : Fin J := ⟨j, hj.trans_le hk⟩
    have he : B j = (D j).kernel X j (q l.castSucc) (q l.succ) *ᵥ B (j+1) := by
      dsimp only [B]
      rw [column_step D α q hj]
      simp only [TorusChain.liftHistoryStep, dite_eq_left (hj.trans_le hk)]
      rfl
    have h := hact (q l.castSucc) (q l.succ) (B (j+1))
    refine ⟨?_, ?_⟩
    · intro x
      let parent := (X.per j).blockOf (g j) (X.per (j+1)) x
      have hd := (h.2 x)
      change ‖liftAtSite ((D j).kernel X j (q l.castSucc) (q l.succ) *ᵥ B (j+1)) x -
        liftAtSite (B (j+1)) parent‖ ≤ ∑ f, H x f * ‖G (j+1) f ()‖ at hd
      rw [← he] at hd
      have hsum := sum_row_bound (hH' x) ih.2 (by positivity) (rH x)
      have hz := norm_add_le (liftAtSite (B j) x - liftAtSite (B (j+1)) parent)
        (liftAtSite (B (j+1)) parent)
      rw [sub_add_cancel] at hz
      calc
        _ ≤ H₀ * (2*ρ^(k-(j+1))) + budget ρ H₀ (k-(j+1)) :=
          hz.trans (add_le_add (hd.trans hsum) (ih.1 parent))
        _ = _ := by rw [show k-j = k-(j+1)+1 by omega, budget_succ hρ']; ring
    · intro e
      have hd := h.1 e
      rw [← he] at hd
      change ‖G j e ()‖ ≤ ∑ f, W e f * ‖G (j+1) f ()‖ at hd
      exact (hd.trans (sum_row_bound (hW e) ih.2 (by positivity) (rW e))).trans_eq
        (by rw [show k-j = k-(j+1)+1 by omega, pow_succ]; ring)
  have hP : P i := Nat.decreasingInduction' hstep hi hbase
  exact (hP.1 x).trans (budget_le hρ hρ' hH _)

/-- The initial counting gradient of a unit label is bounded on every period,
including a period on which the two endpoints of an edge coincide. -/
theorem unit_initial (α : LiftLabel (X.Grp k) n) :
    Real.sqrt (∑ e, ‖liftSpatialGrad (X.per k).step
      (fun x (_ : Unit) => liftAtSite (Pi.single α (1 : ℝ)) x) e ()‖ ^ 2) ≤ 4 := by
  classical
  let T := X.per k
  let u := fun x : X.Grp k => unitMass x α.1
  have hu (x : X.Grp k) : 0 ≤ u x ∧ u x ≤ 1 := by
    unfold u unitMass
    split <;> norm_num
  have hmass : ∑ x : X.Grp k, u x = 1 := by simp [u, unitMass]
  have hshift (d : Fin 2) : ∑ x : X.Grp k, u (x + T.step d) = 1 := by
    rw [← hmass]
    exact Equiv.sum_comp (Equiv.addRight (T.step d)) u
  have he (e : EdgeOf (X.Grp k)) :
      ‖liftSpatialGrad T.step
        (fun x (_ : Unit) => liftAtSite (Pi.single α (1 : ℝ)) x) e ()‖ ^ 2 ≤
        2 * (u (e.1 + T.step e.2) + u e.1) := by
    have h := (norm_sub_le (liftAtSite (Pi.single α (1 : ℝ)) (e.1 + T.step e.2))
      (liftAtSite (Pi.single α (1 : ℝ)) e.1)).trans
      (add_le_add (basis_norm α _) (basis_norm α _))
    change ‖liftSpatialGrad T.step
      (fun x (_ : Unit) => liftAtSite (Pi.single α (1 : ℝ)) x) e ()‖ ≤
      u (e.1 + T.step e.2) + u e.1 at h
    have hn := norm_nonneg (liftSpatialGrad T.step
      (fun x (_ : Unit) => liftAtSite (Pi.single α (1 : ℝ)) x) e ())
    have hh := (hu (e.1 + T.step e.2)).2
    have hh' := (hu e.1).2
    nlinarith [mul_nonneg hn (sub_nonneg.mpr (show
      ‖liftSpatialGrad T.step
        (fun x (_ : Unit) => liftAtSite (Pi.single α (1 : ℝ)) x) e ()‖ ≤ 2 by linarith))]
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => he e)
  have htot : ∑ e : EdgeOf (X.Grp k), 2 * (u (e.1 + T.step e.2) + u e.1) = 8 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h₁ : ∑ e : EdgeOf (X.Grp k), u (e.1 + T.step e.2) = 2 := by
      rw [Fintype.sum_prod_type_right]
      simp [hshift]
    have h₂ : ∑ e : EdgeOf (X.Grp k), u e.1 = 2 := by
      rw [Fintype.sum_prod_type_right]
      simp [hmass]
    rw [h₁, h₂]
    norm_num
  rw [htot] at hsum
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num, hsum.trans (by norm_num)⟩

/-- The gradient norm of the unit column uses the same field as the growth statement. -/
theorem column_gradNorm (D : ℕ → LiftStepData n L) (α : LiftLabel (X.Grp k) n)
    (μ : Measure (X.LocHistory J n)) (p : ℝ) {i : ℕ} (hi : i ≤ k) :
    SigmaModel.Bg.MixedNorm.squareNorm μ p
      (liftSpatialGrad (X.per i).step (fun x q => liftAtSite (column D α i q) x)) =
      liftProductGradNorm X μ p D i k (Pi.single α 1) := by
  unfold liftProductGradNorm column
  simp only [dite_eq_left hi]

/-- Growth for a unit column, with the ratio of remaining strengths bounded by B. -/
theorem unit_grad_bound (D : ℕ → LiftStepData n L) (α : LiftLabel (X.Grp k) n)
    (μ : Measure (X.LocHistory J n)) (p : ℝ) {i : ℕ} (hi : i ≤ k)
    {G R B : ℝ} (hG : 0 < G) (hR : 0 ≤ R) (hRB : R ≤ B)
    (hg : liftProductGradNorm X μ p D i k (Pi.single α 1) ≤
      G * R^G * Real.sqrt (∑ e, ‖liftSpatialGrad (X.per k).step
        (fun x (_ : Unit) => liftAtSite (Pi.single α (1 : ℝ)) x) e ()‖^2)) :
    SigmaModel.Bg.MixedNorm.squareNorm μ p
      (liftSpatialGrad (X.per i).step (fun x q => liftAtSite (column D α i q) x)) ≤
      4*G * B^G := by
  rw [column_gradNorm D α μ p hi]
  refine hg.trans ?_
  have hpow := Real.rpow_le_rpow hR hRB hG.le
  have hinit := unit_initial (X := X) α
  calc
    _ ≤ G * B^G * 4 := by
      have hB : 0 ≤ B := hR.trans hRB
      gcongr
    _ = _ := by ring

/-- A column read in the future of step i gives exactly the product error formula. -/
theorem history_error_eq (D : ℕ → LiftStepData n L) (α : LiftLabel (X.Grp k) n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : Fin J) (hik : i.val < k) :
    X.liftHistoryError D g b β i
        (fun z => X.liftHistoryProduct D (i.val + 1) (k - (i.val + 1)) z *ᵥ
          cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ)
            (show k = i.val + 1 + (k - (i.val + 1)) by omega)) (Pi.single α 1)) =
      fun q => X.liftError g b β i ((D i).kernel X i) (column D α (i.val+1) q)
        (q i.castSucc) (q i.succ) := by
  funext q
  simp only [TorusChain.liftHistoryError, column, dite_eq_left (show i.val+1 ≤ k by omega)]

end SigmaModel.LiftProductError
