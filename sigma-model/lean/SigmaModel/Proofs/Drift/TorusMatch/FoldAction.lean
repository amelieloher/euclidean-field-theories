module

public import SigmaModel.Proofs.Drift.TorusMatch.FoldInvariant
public import SigmaModel.Proofs.Exp.BondTerms.Fold
public import SigmaModel.Proofs.Step.LowExpansion.FieldTaylor

/-!
# Evaluation of folded kernels, L2231–L2238

Absolutely summable period-covariant kernels commute with periodic fields.
The bundle is closed under the kernel operations used in the formal sample.
-/

public section

namespace SigmaModel.DriftTorusMatch

open ObsTorus ObsTorus.PeriodQuotient ObsFold

/-- The plane and quotient versions of an absolutely summable kernel,
together with their period covariance. -/
structure KernelFoldData {Γ A B A' B' : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ A A') (Q : PeriodQuotient Γ B B')
    (K : A → B → ℝ) (L : A' → B' → ℝ) : Prop where
  abs : AbsBound K
  inv : P.Invariant Q K
  fold_eq : P.fold Q K = L

namespace KernelFoldData

variable {Γ A B C A' B' C' : Type} [AddGroup Γ]
  {P : PeriodQuotient Γ A A'} {Q : PeriodQuotient Γ B B'} {U : PeriodQuotient Γ C C'}

theorem transpose {K : A → B → ℝ} {L : A' → B' → ℝ}
    (h : KernelFoldData P Q K L) : KernelFoldData Q P (kerT K) (kerT L) :=
  ⟨h.abs.transpose, h.inv.transpose, by rw [P.fold_transpose Q h.inv, h.fold_eq]⟩

theorem mul {K : A → B → ℝ} {L : A' → B' → ℝ} {J : B → C → ℝ} {M : B' → C' → ℝ}
    (hK : KernelFoldData P Q K L) (hJ : KernelFoldData Q U J M) :
    KernelFoldData P U (kerMul K J) (kerMul L M) :=
  ⟨(hK.abs.mul hJ.abs).2, hK.inv.mul hJ.inv,
    by rw [P.fold_mul Q U hK.abs hJ.abs hJ.inv, hK.fold_eq, hJ.fold_eq]⟩

theorem add {K J : A → B → ℝ} {L M : A' → B' → ℝ}
    (hK : KernelFoldData P Q K L) (hJ : KernelFoldData P Q J M) :
    KernelFoldData P Q (fun x y => K x y + J x y) (fun x y => L x y + M x y) :=
  ⟨hK.abs.add hJ.abs, fun γ x y => congrArg₂ (· + ·) (hK.inv γ x y) (hJ.inv γ x y),
    by rw [P.fold_add Q hK.abs hJ.abs, hK.fold_eq, hJ.fold_eq]⟩

theorem neg {K : A → B → ℝ} {L : A' → B' → ℝ}
    (h : KernelFoldData P Q K L) :
    KernelFoldData P Q (fun x y => -K x y) (fun x y => -L x y) := by
  have hA : AbsBound (fun x y => -K x y) := by
    obtain ⟨a,b,ha,hb,hK⟩ := h.abs
    refine ⟨a,b,ha,hb,?_⟩
    constructor
    · intro x
      simpa only [norm_neg] using hK.1 x
    · intro y
      simpa only [norm_neg] using hK.2 y
  refine ⟨hA, fun γ x y => congrArg Neg.neg (h.inv γ x y), ?_⟩
  funext x y
  change (∑' z : {z : B // Q.proj z = y}, -K (P.lift x) z) = -L x y
  rw [tsum_neg]
  exact congrArg Neg.neg (congrFun (congrFun h.fold_eq x) y)

theorem sum_rows {K : A → C → ℝ} {L : A' → C' → ℝ}
    {J : B → C → ℝ} {M : B' → C' → ℝ}
    (hK : KernelFoldData P U K L) (hJ : KernelFoldData Q U J M) :
    KernelFoldData (P.sum Q) U (Sum.elim K J) (Sum.elim L M) := by
  refine ⟨abs_sum_rows hK.abs hJ.abs, ?_, ?_⟩
  · intro γ x y
    cases x with
    | inl x => exact hK.inv γ x y
    | inr x => exact hJ.inv γ x y
  · funext x y
    cases x with
    | inl x => exact congrFun (congrFun hK.fold_eq x) y
    | inr x => exact congrFun (congrFun hJ.fold_eq x) y

/-- Evaluating a folded kernel on a finite quotient agrees with evaluation
of the original row on the pulled back field. -/
theorem action_eq {K : A → B → ℝ} {L : A' → B' → ℝ}
    (h : KernelFoldData P Q K L) [Fintype B']
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : A) (f : B' → E) :
    (∑' y, L (P.proj x) y • f y) = ∑' y, K x y • f (Q.proj y) := by
  obtain ⟨r,c,hr,hc,hA⟩ := h.abs
  have hrow : BondTerms.RowLe K r := BondTerms.rowLe_of_weighted le_rfl
    (fun _ _ => le_rfl) hA
  let b := ∑ y, ‖f y‖
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hf (y : B') : ‖f y‖ ≤ b :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ y)
  rw [← h.fold_eq]
  exact BondTerms.fold_action_at P Q hrow h.inv f hb hf x

end KernelFoldData

end SigmaModel.DriftTorusMatch
