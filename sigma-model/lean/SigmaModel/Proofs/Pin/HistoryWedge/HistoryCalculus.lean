module

public import SigmaModel.Proofs.Pin.HistoryWedge.Calculus
public import SigmaModel.Proofs.Tools.History.RotationDerivative
public import SigmaModel.Proofs.Pin.HistoryWedge.Algebra
public import SigmaModel.Proofs.Cost.LiftTwo.Algebra

/-! Smooth coefficient restrictions and derivatives along the history (L4357–L4362). -/

@[expose] public section

open scoped Matrix
namespace SigmaModel.PinHistoryWedge

open Bg LocFreeMoment

noncomputable section

variable {X : TorusChain} {n L J : ℕ} [NeZero L]

open Classical in
theorem product_self (D : ℕ → LiftStepData n L) (q : X.LocHistory J n) (i : ℕ) :
    X.pinProduct D i i q = 1 := by
  classical
  rw [TorusChain.pinProduct, dite_eq_left rfl]
  rfl

theorem product_above (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    {i l : ℕ} (h : i < l) : X.pinProduct D l i q = 0 := by
  unfold TorusChain.pinProduct
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem product_smooth (D : ℕ → LiftStepData n L) (i : Fin (J + 1))
    (hs : ∀ (j : Fin J), j.val < i.val → ∀ a b,
      PinSmooth (fun q : Config (X.PinSite J) n => X.liftHistoryStep D (X.pinHistory q) j a b))
    (l : ℕ) (a : LiftLabel (X.Grp l) n) (b : LiftLabel (X.Grp i) n) :
    PinSmooth (fun q : Config (X.PinSite J) n => X.pinProduct D l i (X.pinHistory q) a b) := by
  classical
  have haux (m : ℕ) (l : ℕ) (he : i.val - l = m) :
      ∀ a : LiftLabel (X.Grp l) n, ∀ b : LiftLabel (X.Grp i) n,
      PinSmooth (fun q : Config (X.PinSite J) n => X.pinProduct D l i (X.pinHistory q) a b) := by
    induction m generalizing l with
    | zero =>
      intro a b
      by_cases hl : l = i.val
      · subst l
        simp_rw [product_self]
        exact smooth_const _
      · have hlt : i.val < l := by omega
        simp_rw [product_above D _ hlt]
        exact smooth_const _
    | succ m ih =>
      intro a b
      have hl : l < i.val := by omega
      let j : Fin J := ⟨l, by omega⟩
      simp_rw [CostLiftTwo.pinProduct_first D _ hl, Matrix.mul_apply]
      exact smooth_sum (fun c => smooth_mul (hs j hl a c) (ih (l+1) (by omega) c b))
  exact haux _ l rfl a b

theorem field_matrix_apply (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    (i : ℕ) (a : LiftLabel (X.PinSite J) n) (b : LiftLabel (X.Grp i) n) :
    X.pinFieldMatrix D i q a b = X.pinProduct D a.1.1 i q (a.1.2, a.2) b := by
  exact mulVec_basis _ _ _

theorem field_matrix_smooth (D : ℕ → LiftStepData n L) (i : Fin (J + 1))
    (hs : ∀ (j : Fin J), j.val < i.val → ∀ a b,
      PinSmooth (fun q : Config (X.PinSite J) n => X.liftHistoryStep D (X.pinHistory q) j a b))
    (a : LiftLabel (X.PinSite J) n) (b : LiftLabel (X.Grp i) n) :
    PinSmooth (fun q : Config (X.PinSite J) n => X.pinFieldMatrix D i (X.pinHistory q) a b) := by
  simp_rw [field_matrix_apply]
  exact product_smooth D i hs _ _ _

theorem field_entry (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    (i : ℕ) (A : LiftLabel (X.Grp i) n → ℝ) (x : LiftLabel (X.PinSite J) n) :
    X.pinField D i A q x = ∑ a, X.pinFieldMatrix D i q x a * A a := by
  simp only [field_matrix_apply, TorusChain.pinField, Matrix.mulVec, dotProduct]

variable (X) in
/-- Embed a single varying level into a history with every other level fixed. -/
def ambientSlice (q : X.LocHistory J n) (i : Fin (J + 1)) (v : X.Grp i → Amb n) :
    X.PinSite J → Amb n :=
  fun a => Function.update (fun l => ambientConfig (q l)) i v a.1 a.2

theorem slice_smooth (q : X.LocHistory J n) (i : Fin (J + 1)) :
    ContDiff ℝ (⊤ : ENat) ((ambientSlice X q i)) := by
  classical
  apply contDiff_pi.mpr
  rintro ⟨l, x⟩
  by_cases h : l = i
  · subst l
    simpa [ambientSlice] using
      (contDiff_apply ℝ (E := Amb n) x (n := (⊤ : ENat)))
  · simpa [ambientSlice, Function.update_of_ne h, ambientConfig] using
      (contDiff_const (c := (q l x : Amb n)) :
        ContDiff ℝ (⊤ : ENat) (fun _ : X.Grp i → Amb n => (q l x : Amb n)))

theorem slice_eq (q : X.LocHistory J n) (i : Fin (J + 1)) (v : Config (X.Grp i) n) :
    (ambientSlice X q i) (ambientConfig v) =
      ambientConfig (X.pinConfig (Function.update q i v)) := by
  classical
  funext a
  rcases a with ⟨l,x⟩
  by_cases h : l = i
  · subst l
    simp [ambientSlice, TorusChain.pinConfig, ambientConfig]
  · simp [ambientSlice, TorusChain.pinConfig, ambientConfig, Function.update_of_ne h]

theorem smooth_slice (q : X.LocHistory J n) (i : Fin (J + 1))
    (f : X.LocHistory J n → ℝ)
    (hf : PinSmooth (fun r => f (X.pinHistory r))) :
    PinSmooth (fun v => f (Function.update q i v)) := by
  obtain ⟨F, hF, he⟩ := hf
  exact ⟨F ∘ (ambientSlice X q i), hF.comp (slice_smooth q i),
    fun v => by
      rw [Function.comp_apply, slice_eq, he]
      rfl⟩

theorem flow_slice (q : X.LocHistory J n) (i : Fin (J + 1))
    (a : LiftLabel (X.Grp i) n) (t : ℝ) :
    X.pinHistory (basisFlow (⟨i, a.1⟩, a.2) (X.pinConfig q) t) =
      Function.update q i (basisFlow a (q i) t) := by
  classical
  funext l x
  by_cases h : l = i
  · subst l
    by_cases hx : x = a.1
    · subst x
      apply Subtype.ext
      simp only [TorusChain.pinHistory, Function.update_self]
      rw [basisFlow_apply ((⟨i,a.1⟩,a.2) : LiftLabel (X.PinSite J) n), basisFlow_apply a]
      rfl
    · have hne : (⟨i,x⟩ : X.PinSite J) ≠ ⟨i,a.1⟩ := by simpa
      simp only [TorusChain.pinHistory, Function.update_self]
      rw [basisFlow_ne ((⟨i,a.1⟩,a.2) : LiftLabel (X.PinSite J) n) _ _ _ hne,
        basisFlow_ne a _ _ _ hx]
      rfl
  · have hne : (⟨l,x⟩ : X.PinSite J) ≠ ⟨i,a.1⟩ := fun e => h (congrArg Sigma.fst e)
    simp only [TorusChain.pinHistory, Function.update_of_ne h]
    rw [basisFlow_ne ((⟨i,a.1⟩,a.2) : LiftLabel (X.PinSite J) n) _ _ _ hne]
    rfl

theorem deriv_slice (q : X.LocHistory J n) (i : Fin (J + 1))
    (f : X.LocHistory J n → ℝ) (hf : PinSmooth (fun r => f (X.pinHistory r)))
    (a : LiftLabel (X.Grp i) n) :
    liftBasisDeriv (⟨i,a.1⟩,a.2) (fun r => f (X.pinHistory r)) (X.pinConfig q) =
      liftBasisDeriv a (fun v => f (Function.update q i v)) (q i) := by
  apply basisDeriv_of_hasDeriv
  simp_rw [flow_slice]
  exact smooth_hasDeriv a (q i) (smooth_slice q i f hf)

theorem future_deriv_zero {E : Type*} [MeasurableSpace E]
    (f : X.LocHistory J n → E) {i : ℕ} (hf : X.IsLocFuture i f)
    (p : E → ℝ) (q : X.LocHistory J n) (l : Fin (J + 1)) (hl : l.val < i)
    (a : LiftLabel (X.Grp l) n) :
    liftBasisDeriv (⟨l,a.1⟩,a.2) (fun r => p (f (X.pinHistory r))) (X.pinConfig q) = 0 := by
  classical
  apply basisDeriv_of_hasDeriv
  simp_rw [flow_slice]
  have he (t : ℝ) : f (Function.update q l (basisFlow a (q l) t)) = f q := by
    apply hf.2
    intro j hj
    have hne : j ≠ l := fun e => by subst j; exact (not_le_of_gt hl) hj
    exact Function.update_of_ne hne _ _
  simp_rw [he]
  exact hasDerivAt_const _ _

theorem sum_history_labels (f : LiftLabel (X.PinSite J) n → ℝ) :
    (∑ a, f a) = ∑ l : Fin (J + 1), ∑ a : LiftLabel (X.Grp l) n, f (⟨l,a.1⟩,a.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  congr 1
  funext l
  exact (Fintype.sum_prod_type (fun a : LiftLabel (X.Grp l) n => f (⟨l,a.1⟩,a.2))).symm

theorem along_future (D : ℕ → LiftStepData n L) (i : Fin (J + 1))
    {E : Type*} [MeasurableSpace E] (f : X.LocHistory J n → E)
    (hf : X.IsLocFuture i.val f) (p : E → ℝ)
    (hs : PinSmooth (fun r => p (f (X.pinHistory r)))) (q : X.LocHistory J n)
    (a : LiftLabel (X.Grp i) n) :
    (∑ x, X.pinFieldMatrix D i q x a *
      liftBasisDeriv x (fun r => p (f (X.pinHistory r))) (X.pinConfig q)) =
      liftBasisDeriv a (fun v => p (f (Function.update q i v))) (q i) := by
  classical
  rw [sum_history_labels, Finset.sum_eq_single i]
  · simp_rw [field_matrix_apply, product_self, Matrix.one_apply,
      deriv_slice q i (fun r => p (f r)) hs]
    simp
  · intro l _ hne
    rcases lt_or_gt_of_ne (show l.val ≠ i.val from fun e => hne (Fin.ext e)) with h | h
    · simp_rw [future_deriv_zero f hf p q l h, mul_zero, Finset.sum_const_zero]
    · simp_rw [field_matrix_apply, product_above D q h, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero]
  · simp

end

end SigmaModel.PinHistoryWedge

