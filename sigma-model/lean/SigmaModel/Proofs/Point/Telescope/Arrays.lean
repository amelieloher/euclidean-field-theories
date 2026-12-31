module

public import SigmaModel.Proofs.Point.Telescope.Step
public import SigmaModel.Proofs.Point.Telescope.History

/-! Future dependence and integrability of lifted arrays and score errors, L7541–L7556. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PointTelescope

open Bg
noncomputable section

variable {X : TorusChain} {n J L : ℕ} [NeZero L]

structure LiftData (S : HistoryData X n J) where
  i : ℕ
  hi : i ≤ J
  D : ℕ → LiftStepData n L
  A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ
  future : X.IsLocFuture i A
  int : Integrable A S.μ
  kernel : ∀ k < i, KernelCOne ((D k).kernel X k)

variable {S : HistoryData X n J} (P : LiftData (L := L) S)

abbrev LiftData.level (k : ℕ) (hk : k ≤ P.i) : Fin (J+1) := ⟨k, by have := P.hi; omega⟩

def LiftData.coeff (k : ℕ) (q : X.LocHistory J n) : LiftLabel (X.Grp k) n → ℝ :=
  X.pinProduct P.D k P.i q *ᵥ P.A q

theorem LiftData.coeff_top (q : X.LocHistory J n) : P.coeff P.i q = P.A q := by
  classical
  unfold LiftData.coeff TorusChain.pinProduct
  rw [dite_eq_left rfl]
  change (1 : Matrix (LiftLabel (X.Grp P.i) n) (LiftLabel (X.Grp P.i) n) ℝ) *ᵥ _ = _
  exact Matrix.one_mulVec _

theorem LiftData.coeff_step {k : ℕ} (hk : k < P.i) (q : X.LocHistory J n) :
    P.coeff k q = X.liftHistoryStep P.D q k *ᵥ P.coeff (k+1) q := by
  unfold LiftData.coeff
  rw [CostLiftOne.pinProduct_first P.D q hk, Matrix.mulVec_mulVec]

theorem LiftData.step_eq {k : ℕ} (hk : k < P.i) (q : X.LocHistory J n) :
    X.liftHistoryStep P.D q k =
      (P.D k).kernel X k (q (P.level k hk.le)) (q (P.level (k+1) hk)) := by
  unfold TorusChain.liftHistoryStep
  rw [dite_eq_left (by have := P.hi; omega)]
  rfl

private theorem submatrix_cast_mulVec {α β γ : Type} [Fintype α] [Fintype β]
    (e : β = α) (M : Matrix γ α ℝ) (v : β → ℝ) :
    M.submatrix id (cast e) *ᵥ v = M *ᵥ cast (congrArg (fun t => t → ℝ) e) v := by
  subst β
  congr 1
  exact Subsingleton.elim _ _

theorem LiftData.coeff_eq_point (k : ℕ) (hk : k ≤ P.i) (q : X.LocHistory J n) :
    P.coeff k q = X.pointLiftedArray P.D q k P.i hk (P.A q) := by
  classical
  have he (l : ℕ) (m : ℕ) (h : l + m = P.i) :
      X.pinProduct P.D l P.i q *ᵥ P.A q =
        X.liftHistoryProduct P.D l m q *ᵥ
          cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ) h.symm) (P.A q) := by
    have hh : l ≤ P.i := by omega
    unfold TorusChain.pinProduct
    split_ifs with hz
    · have hm : m = 0 := by omega
      subst m
      subst l
      rfl
    · have hm : P.i - l = m := by omega
      subst m
      exact submatrix_cast_mulVec _ _ _
  exact he k (P.i-k) (by omega)

theorem LiftData.step_continuous {k : ℕ} (hk : k < P.i)
    (a : LiftLabel (X.Grp k) n) (d : LiftLabel (X.Grp (k+1)) n) :
    Continuous (fun q : X.LocHistory J n => X.liftHistoryStep P.D q k a d) := by
  have he : (fun q : X.LocHistory J n => X.liftHistoryStep P.D q k a d) =
      fun q => (P.D k).kernel X k (q (P.level k hk.le)) (q (P.level (k+1) hk)) a d :=
    funext fun q => congrFun (congrFun (P.step_eq hk q) a) d
  rw [he]
  have h₁ : Continuous (fun z : Config (X.Grp k) n × Config (X.Grp (k+1)) n =>
      (P.D k).kernel X k z.1 z.2 a d) := (P.kernel k hk).continuous_coeff a d
  have h₂ : Continuous (fun q : X.LocHistory J n =>
      (q (P.level k hk.le), q (P.level (k+1) hk))) :=
    (continuous_apply (P.level k hk.le)).prodMk (continuous_apply (P.level (k+1) hk))
  simpa only [Function.comp_def] using h₁.comp h₂

theorem LiftData.coeff_future (k : ℕ) (hk : k ≤ P.i) :
    X.IsLocFuture k (P.coeff k) := by
  classical
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [show P.coeff P.i = P.A from funext P.coeff_top]
    exact P.future
  | of_succ k hk ih =>
    constructor
    · apply Measurable.of_eval
      intro a
      simp_rw [P.coeff_step hk, Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun d _ => (P.step_continuous hk a d).measurable.mul
        ((measurable_pi_apply d).comp ih.1)
    · intro q p e
      rw [P.coeff_step hk, P.coeff_step hk, P.step_eq hk, P.step_eq hk,
        ih.2 (fun j hj => e j (by exact Nat.le_trans (by omega) hj))]
      rw [e (P.level k hk.le) (Nat.le_refl k), e (P.level (k+1) hk) (Nat.le_succ k)]

theorem LiftData.coeff_integrable (k : ℕ) (hk : k ≤ P.i) (a : LiftLabel (X.Grp k) n) :
    Integrable (fun q => P.coeff k q a) S.μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  induction hk using Nat.decreasingInduction with
  | self =>
    simp only [P.coeff_top]
    let ev : (LiftLabel (X.Grp P.i) n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a
    exact ev.integrable_comp P.int
  | of_succ k hk ih =>
    have he : (fun q => P.coeff k q a) =
        fun q => ∑ d, P.coeff (k+1) q d * X.liftHistoryStep P.D q k a d := by
      funext q
      rw [P.coeff_step hk]
      exact Finset.sum_congr rfl fun d _ => mul_comm _ _
    rw [he]
    exact integrable_finsetSum _ fun d _ =>
      integrable_mul_continuous (ih d) (P.step_continuous hk a d)

@[expose] def LiftData.error (k : ℕ) (hk : k < P.i) (q : X.LocHistory J n) : ℝ :=
  X.liftError S.g S.b S.β k ((P.D k).kernel X k) (P.coeff (k+1) q)
    (q (P.level k hk.le)) (q (P.level (k+1) hk))

def LiftData.errorCoeff (k : ℕ) (_hk : k < P.i)
    (d : LiftLabel (X.Grp (k+1)) n) (q : Config (X.Grp k) n) (v : Config (X.Grp (k+1)) n) : ℝ :=
  ∑ a, ((P.D k).kernel X k q v a d *
    liftBasisDeriv a (fun p => X.liftReverseAction S.g S.b S.β k p v) q -
      liftBasisDeriv a (fun p => (P.D k).kernel X k p v a d) q) +
    liftBasisDeriv d (X.liftReverseAction S.g S.b S.β k q) v

theorem LiftData.errorCoeff_continuous (k : ℕ) (hk : k < P.i)
    (d : LiftLabel (X.Grp (k+1)) n) :
    Continuous (fun z : Config (X.Grp k) n × Config (X.Grp (k+1)) n =>
      P.errorCoeff k hk d z.1 z.2) := by
  let K := P.kernel k hk
  obtain ⟨F, hF, eF⟩ := LiftTwisted.reverse_smooth (n := n)
    (by have := S.hn; omega) X S.g S.C S.b S.β k
      (fun j hj => S.regular j (by have := P.hi; omega))
  exact (continuous_finsetSum _ fun a _ =>
    ((K.continuous_coeff a d).mul (trace_continuous_left_deriv (hF.of_le (by simp)) eF a)).sub
      (trace_continuous_left_deriv (K.smooth a d) (fun q v => K.trace q v a d) a)).add
      (trace_continuous_right_deriv (hF.of_le (by simp)) eF d)

theorem LiftData.error_eq (k : ℕ) (hk : k < P.i) (q : X.LocHistory J n) :
    P.error k hk q = ∑ d, P.coeff (k+1) q d *
      P.errorCoeff k hk d (q (P.level k hk.le)) (q (P.level (k+1) hk)) :=
  (P.kernel k hk).error_eq_sum _ _ _ _

theorem LiftData.error_read_continuous (k : ℕ) (hk : k < P.i)
    (d : LiftLabel (X.Grp (k+1)) n) :
    Continuous (fun q : X.LocHistory J n =>
      P.errorCoeff k hk d (q (P.level k hk.le)) (q (P.level (k+1) hk))) := by
  have h₁ := P.errorCoeff_continuous k hk d
  have h₂ : Continuous (fun q : X.LocHistory J n =>
      (q (P.level k hk.le), q (P.level (k+1) hk))) :=
    (continuous_apply (P.level k hk.le)).prodMk (continuous_apply (P.level (k+1) hk))
  simpa only [Function.comp_def] using h₁.comp h₂

theorem LiftData.error_future (k : ℕ) (hk : k < P.i) :
    X.IsLocFuture k (P.error k hk) := by
  constructor
  · rw [show P.error k hk = fun q => ∑ d, P.coeff (k+1) q d *
        P.errorCoeff k hk d (q (P.level k hk.le)) (q (P.level (k+1) hk)) from
      funext (P.error_eq k hk)]
    exact Finset.measurable_sum _ fun d _ =>
      ((measurable_pi_apply d).comp (P.coeff_future (k+1) hk).1).mul
        (P.error_read_continuous k hk d).measurable
  · intro q p e
    have h : P.coeff (k+1) q = P.coeff (k+1) p :=
      (P.coeff_future (k+1) hk).2 (fun j hj => e j (Nat.le_trans (Nat.le_succ k) hj))
    rw [P.error_eq, P.error_eq]
    apply Finset.sum_congr rfl
    intro d _
    rw [h, e (P.level k hk.le) (Nat.le_refl k),
      e (P.level (k+1) hk) (Nat.le_succ k)]

theorem LiftData.error_integrable (k : ℕ) (hk : k < P.i) :
    Integrable (P.error k hk) S.μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  rw [show P.error k hk = fun q => ∑ d, P.coeff (k+1) q d *
      P.errorCoeff k hk d (q (P.level k hk.le)) (q (P.level (k+1) hk)) from
    funext (P.error_eq k hk)]
  exact integrable_finsetSum _ fun d _ => integrable_mul_continuous
    (P.coeff_integrable (k+1) hk d)
    (P.error_read_continuous k hk d)

end
end SigmaModel.PointTelescope



