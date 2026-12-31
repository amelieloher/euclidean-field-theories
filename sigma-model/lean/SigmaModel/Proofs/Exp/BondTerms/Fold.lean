module

public import SigmaModel.Proofs.Exp.BondTerms.Kernel
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-!
# Lifting local kernel actions to the plane (L1407)
For BondTermsSmall and TermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus ObsTorus.PeriodQuotient

variable {I J I' J' E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem fold_action (lift : I' → I) (proj : J → J') {A : I → J → ℝ} {a b : ℝ}
    (hA : RowLe A a) (f : J' → E) (hb : 0 ≤ b) (hf : ∀ j, ‖f j‖ ≤ b) (i : I') :
    action (foldKernel lift proj A) f i = action A (f ∘ proj) (lift i) := by
  have hs := (action_summable hA hb (fun j => hf (proj j)) (lift i)).of_norm
  have he := (hs.hasSum.tsum_fiberwise proj).tsum_eq
  unfold action foldKernel
  simp only [Function.comp_apply]
  rw [← he]
  apply tsum_congr
  intro j
  have hsub : Summable (fun z : {z : J // proj z = j} => A (lift i) z.val) :=
    ((hA (lift i)).1.subtype _).of_norm
  rw [← hsub.tsum_smul_const (f j)]
  apply tsum_congr
  intro z
  rw [z.property]

theorem fold_action_at {Γ : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ I I') (Q : PeriodQuotient Γ J J')
    {A : I → J → ℝ} {a b : ℝ} (hA : RowLe A a) (hi : P.Invariant Q A)
    (f : J' → E) (hb : 0 ≤ b) (hf : ∀ j, ‖f j‖ ≤ b) (i : I) :
    action (P.fold Q A) f (P.proj i) = action A (f ∘ Q.proj) i := by
  rw [PeriodQuotient.fold, fold_action _ _ hA f hb hf]
  obtain ⟨γ, hγ⟩ := (P.orbit (P.lift (P.proj i)) i).mp (P.proj_lift _)
  let e : J ≃ J :=
    { toFun := Q.shift γ
      invFun := Q.shift (-γ)
      left_inv j := by rw [← Q.add_shift, neg_add_cancel, Q.zero_shift]
      right_inv j := by rw [← Q.add_shift, add_neg_cancel, Q.zero_shift] }
  unfold action
  rw [← e.tsum_eq (fun j => A i j • (f ∘ Q.proj) j)]
  apply tsum_congr
  intro j
  change A (P.lift (P.proj i)) j • f (Q.proj j) =
    A i (Q.shift γ j) • f (Q.proj (Q.shift γ j))
  rw [Q.proj_shift]
  exact congrArg (fun c : ℝ => c • f (Q.proj j)) ((hi γ (P.lift (P.proj i)) j).symm.trans
    (congrArg (fun x => A x (Q.shift γ j)) hγ))

/-- Entries of a folded finite-range kernel vanish if every lifted column does. -/
theorem fold_eq_zero (lift : I' → I) (proj : J → J') (A : I → J → ℝ) {i : I'} {j : J'}
    (h : ∀ z, proj z = j → A (lift i) z = 0) :
    foldKernel lift proj A i j = 0 := by
  unfold foldKernel
  have he : (fun z : {z : J // proj z = j} => A (lift i) z.val) = fun _ => 0 :=
    funext fun z => h z.val z.property
  rw [he, tsum_zero]

omit [CompleteSpace E] in
theorem finite_action {A : I → J → ℝ} (f : J → E) (i : I) (S : Finset J)
    (h : ∀ j ∉ S, A i j = 0) : action A f i = ∑ j ∈ S, A i j • f j := by
  unfold action
  exact tsum_eq_sum (fun j hj => by rw [h j hj, zero_smul])

omit [CompleteSpace E] in
theorem finite_action_subtype {A : I → J → ℝ} (f : J → E) (i : I) (S : Finset J)
    (h : ∀ j ∉ S, A i j = 0) : action A f i = ∑ j : S, A i j • f j := by
  rw [finite_action f i S h, Finset.univ_eq_attach]
  exact (Finset.sum_attach S (fun j => A i j • f j)).symm

theorem fold_eq_zero_at {Γ : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ I I') (Q : PeriodQuotient Γ J J')
    {A : I → J → ℝ} (hi : P.Invariant Q A) (i : I) (j : J')
    (h : ∀ z, Q.proj z = j → A i z = 0) :
    P.fold Q A (P.proj i) j = 0 := by
  unfold PeriodQuotient.fold
  apply fold_eq_zero
  intro z hz
  obtain ⟨γ, hγ⟩ := (P.orbit (P.lift (P.proj i)) i).mp (P.proj_lift _)
  rw [← hi γ (P.lift (P.proj i)) z, hγ]
  exact h _ ((Q.proj_shift _ _).trans hz)

theorem fold_restricted_action {Γ : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ I I') (Q : PeriodQuotient Γ J J')
    {A : I → J → ℝ} {a b : ℝ} (hA : RowLe A a) (hi : P.Invariant Q A)
    (f : J' → E) (hb : 0 ≤ b) (hf : ∀ j, ‖f j‖ ≤ b) (i : I) (S : Finset J')
    (hS : ∀ j, A i j ≠ 0 → Q.proj j ∈ S) :
    (∑ j : S, P.fold Q A (P.proj i) j • f j) = action A (f ∘ Q.proj) i := by
  rw [← fold_action_at P Q hA hi f hb hf]
  apply (finite_action_subtype f (P.proj i) S _).symm
  intro j hj
  apply fold_eq_zero_at P Q hi i j
  intro z hz
  by_contra hz'
  exact hj (hz ▸ hS z hz')

end SigmaModel.BondTerms
