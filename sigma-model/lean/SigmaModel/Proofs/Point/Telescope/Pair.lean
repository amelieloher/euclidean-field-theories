module

public import SigmaModel.Proofs.Point.Telescope.Arrays
public import SigmaModel.Proofs.Point.Telescope.Tests

/-! Telescoping the weak adjoint along a regular history, L7543–L7557. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PointTelescope

open Bg
noncomputable section

variable {X : TorusChain} {n J L : ℕ} [NeZero L]
variable {S : HistoryData X n J} (P : LiftData (L := L) S) (T : TestFamily S)

@[expose] def pairing (k : ℕ) (hk : k ≤ P.i) (q : X.LocHistory J n) : ℝ :=
  testDeriv (fun v => T.test k (ambientConfig v)) (q (P.level k hk)) (P.coeff k q)

theorem pairing_integrable (k : ℕ) (hk : k ≤ P.i) :
    Integrable (pairing P T k hk) S.μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  unfold pairing testDeriv
  exact integrable_finsetSum _ fun a _ => integrable_mul_continuous (P.coeff_integrable k hk a)
    ((continuous_testDeriv_coeff (T.test k) ((T.smooth k).of_le (by simp)) a).comp
      (continuous_apply (P.level k hk)))

theorem pairing_future (k : ℕ) (hk : k ≤ P.i) :
    X.IsLocFuture k (pairing P T k hk) := by
  constructor
  · unfold pairing testDeriv
    exact Finset.measurable_sum _ fun a _ =>
      ((measurable_pi_apply a).comp (P.coeff_future k hk).1).mul
        ((continuous_testDeriv_coeff (T.test k) ((T.smooth k).of_le (by simp)) a).measurable.comp
          (measurable_pi_apply (P.level k hk)))
  · intro q p e
    unfold pairing
    rw [(P.coeff_future k hk).2 e, e (P.level k hk) (Nat.le_refl k)]

/-- Updating a level strictly below the future of a function preserves its value. -/
theorem future_update_eq {E : Type*} [MeasurableSpace E] {k : ℕ}
    {F : X.LocHistory J n → E} (hF : X.IsLocFuture k F) (j : Fin (J+1))
    (hj : j.val < k) (q : X.LocHistory J n) (v : Config (X.Grp j) n) :
    F (Function.update q j v) = F q := by
  apply hF.2
  intro l hl
  exact Function.update_of_ne (by
    intro e
    subst l
    exact (not_le_of_gt hj) hl) _ _

theorem pairing_step (k : ℕ) (hk : k < P.i) :
    (∫ q, pairing P T k hk.le q ∂S.μ) -
      (∫ q, P.error k hk q * T.value k (hk.le.trans P.hi) q ∂S.μ) =
      ∫ q, pairing P T (k+1) hk q ∂S.μ := by
  classical
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let W (q : X.LocHistory J n) := P.error k hk q * T.value k (hk.le.trans P.hi) q
  have hW : Integrable W S.μ := integrable_mul_continuous (P.error_integrable k hk)
    (T.value_continuous k _)
  let H (q : X.LocHistory J n) := pairing P T k hk.le q - W q
  have hH : X.IsLocFuture k H := by
    have h₁ := pairing_future P T k hk.le
    have h₂ := future_mul (P.error_future k hk) (T.value_future k (hk.le.trans P.hi))
    exact ⟨h₁.1.sub h₂.1, fun q p e => by
      change pairing P T k hk.le q - W q = pairing P T k hk.le p - W p
      rw [h₁.2 e]
      exact congrArg (fun r => pairing P T k hk.le p - r) (h₂.2 e)⟩
  have hiH : Integrable H S.μ := (pairing_integrable P T k hk.le).sub hW
  change (∫ q, pairing P T k hk.le q ∂S.μ) - (∫ q, W q ∂S.μ) = _
  rw [← integral_sub (pairing_integrable P T k hk.le) hW]
  change (∫ q, H q ∂S.μ) = _
  let j := P.level k hk.le
  rw [future_update_integral S j H hH hiH]
  apply integral_congr_ae
  filter_upwards [] with q
  have hkj : k < J := hk.trans_le P.hi
  have he (v : Config (X.Grp k) n) :
      P.coeff (k+1) (Function.update q j v) = P.coeff (k+1) q :=
    future_update_eq (P.coeff_future (k+1) hk) j (Nat.lt_succ_self k) q v
  have hne : P.level (k+1) hk ≠ j := by
    intro e
    have := congrArg Fin.val e
    change k+1 = k at this
    omega
  have hout (v : Config (X.Grp k) n) :
      (Function.update q j v) (P.level (k+1) hk) = q (P.level (k+1) hk) :=
    Function.update_of_ne hne _ _
  have hfun (v : Config (X.Grp k) n) :
      H (Function.update q j v) =
        testDeriv (fun v => T.test k (ambientConfig v)) v
          ((P.D k).kernel X k v (q (P.level (k+1) hk)) *ᵥ P.coeff (k+1) q) -
        X.liftError S.g S.b S.β k ((P.D k).kernel X k) (P.coeff (k+1) q) v
          (q (P.level (k+1) hk)) * T.test k (ambientConfig v) := by
    unfold H pairing W LiftData.error TestFamily.value
    rw [P.coeff_step hk, P.step_eq hk, he, hout, Function.update_self]
  have heq := step_identity S.g S.C S.b S.β k (by have := S.hn; omega)
    (fun a ha => S.regular a (by omega)) (P.kernel k hk) (T.test k) (T.smooth k)
    (T.test (k+1)) (T.deriv k hkj) (P.coeff (k+1) q) (q (P.level (k+1) hk))
  change (∫ v, H (Function.update q j v) ∂pointInputLaw X S.g S.b S.β k q) = _
  rw [pointInputLaw, dite_eq_left hkj]
  simp_rw [hfun]
  exact heq

/-- The input weak divergence supplies the terminal adjoint pairing. -/
theorem pairing_top (f : X.LocHistory J n → ℝ)
    (hf : X.IsLocFuture P.i f) (hfi : Integrable f S.μ)
    (hw : ∀ᵐ q ∂S.μ, SpinWeakDivergence (pointInputLaw X S.g S.b S.β P.i q)
      (fun v x => liftGenerator (P.A (Function.update q (P.level P.i le_rfl) v)) x (v x))
      (fun v => f (Function.update q (P.level P.i le_rfl) v))) :
    (∫ q, f q * T.value P.i P.hi q ∂S.μ) =
      ∫ q, pairing P T P.i le_rfl q ∂S.μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hI := integrable_mul_continuous hfi (T.value_continuous P.i P.hi)
  rw [future_update_integral S (P.level P.i le_rfl) _
      (future_mul hf (T.value_future P.i P.hi)) hI,
    future_update_integral S (P.level P.i le_rfl) _
      (pairing_future P T P.i le_rfl) (pairing_integrable P T P.i le_rfl)]
  apply integral_congr_ae
  filter_upwards [hw] with q hq
  have htest : SpinCOne (T.test P.i) :=
    ⟨Set.univ, isOpen_univ, ((T.smooth P.i).of_le (by simp)).contDiffOn, fun _ => trivial⟩
  have h := (hq.2.2.2 (T.test P.i) htest).2.2.symm
  simp only [TestFamily.value, Function.update_self, pairing, P.coeff_top]
  simp_rw [testDeriv_fderiv _ ((T.smooth P.i).differentiable (by simp))]
  exact h

theorem history_identity (f : X.LocHistory J n → ℝ)
    (hf : X.IsLocFuture P.i f) (hfi : Integrable f S.μ)
    (hw : ∀ᵐ q ∂S.μ, SpinWeakDivergence (pointInputLaw X S.g S.b S.β P.i q)
      (fun v x => liftGenerator (P.A (Function.update q (P.level P.i le_rfl) v)) x (v x))
      (fun v => f (Function.update q (P.level P.i le_rfl) v))) :
    (∫ q, f q * T.value 0 (Nat.zero_le _) q ∂S.μ) =
      (∫ q, pairing P T 0 (Nat.zero_le _) q ∂S.μ) -
        ∫ q, (∑ k : Fin P.i, P.error k k.isLt q) * T.value 0 (Nat.zero_le _) q ∂S.μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  rw [T.propagate P.i P.hi f hf hfi, pairing_top P T f hf hfi hw]
  have htel (m : ℕ) (hm : m ≤ P.i) :
      (∫ q, pairing P T m hm q ∂S.μ) =
        (∫ q, pairing P T 0 (Nat.zero_le _) q ∂S.μ) -
          ∑ k : Fin m, ∫ q, P.error k (k.isLt.trans_le hm) q *
            T.value 0 (Nat.zero_le _) q ∂S.μ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← pairing_step P T m hm, ih (by omega), Fin.sum_univ_castSucc]
      have he := T.propagate m (by have := P.hi; omega) (P.error m hm)
        (P.error_future m hm) (P.error_integrable m hm)
      rw [← he]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  rw [htel P.i le_rfl]
  congr 1
  simp only [Finset.sum_mul]
  exact (integral_finsetSum Finset.univ fun (k : Fin P.i) _ => integrable_mul_continuous
    (P.error_integrable k k.isLt) (T.value_continuous 0 _)).symm

end
end SigmaModel.PointTelescope

