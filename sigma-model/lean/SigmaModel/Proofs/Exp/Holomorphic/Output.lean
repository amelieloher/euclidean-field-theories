module

public import SigmaModel.Proofs.Exp.Holomorphic.Analysis
public import SigmaModel.Proofs.Exp.Holomorphic.SelectionFamily
public import SigmaModel.Proofs.Exp.Holomorphic.LogBounds

/-! Holomorphy of the grouped logarithm and signed cover (L1680–L1694, L1714–L1719, L7030). -/

public section

namespace SigmaModel.HolomorphicOutputAux.SelectionFamily

open Bg.Polymer
open scoped Classical

variable {n : ℕ} {G' Λ : Type} [AddCommGroup G']
variable (S : Selections ℂ n G' Λ) (w : ℂ → Finset Λ → Config G' n → ℂ)
variable (T' : Periods G') (u' : ℝ) (U : Set ℂ)

variable (hw : ∀ (C : Finset Λ) (V : Config G' n),
  DifferentiableOn ℂ (fun z => w z C V) U)
variable (hU : IsOpen U)
variable (hlog : ∀ z ∈ U, LogDomain (vary S w z) T' u')

include hw in
private theorem tuple_holomorphic (sel : Tuple (Finset Λ) → Prop) (o : G')
    (P : Finset G') (E : Finset (EdgeOf G')) (c : Tuple (Finset Λ)) (V : Config G' n) :
    DifferentiableOn ℂ (fun z => (vary S w z).smoothSummand T' sel o P E c V) U := by
  let key := (∀ i, S.IsBase (c.2 i)) ∧ sel c ∧ S.tupleSupp c = P ∧
    S.tupleGraphOf T' c = E
  by_cases hk : key
  · have he (z : ℂ) : (vary S w z).smoothSummand T' sel o P E c V =
      (S.tupleAnchor c o : ℂ) *
        ((factorialWeight c * ursell (tupleGraph S.support c) : ℝ) : ℂ) *
        ∏ i, (vary S w z).weight (c.2 i) V := by
      rw [Selections.smoothSummand, ite_eq_left (show
        (∀ i, (vary S w z).IsBase (c.2 i)) ∧ sel c ∧ (vary S w z).tupleSupp c = P ∧
          (vary S w z).tupleGraphOf T' c = E from hk), Selections.tupleWeight, mul_assoc]
      rfl
    simp_rw [he]
    exact DifferentiableOn.mul (differentiableOn_const _)
      (DifferentiableOn.fun_finsetProd fun i _ => hw (c.2 i) V)
  · have he (z : ℂ) : (vary S w z).smoothSummand T' sel o P E c V = 0 := by
      rw [Selections.smoothSummand, ite_eq_right (show ¬
        ((∀ i, (vary S w z).IsBase (c.2 i)) ∧ sel c ∧ (vary S w z).tupleSupp c = P ∧
          (vary S w z).tupleGraphOf T' c = E) from hk)]
    simp_rw [he]
    exact differentiableOn_const _

include hw hU hlog in
/-- Holomorphy holds for every fixed selector of tuples. -/
theorem smoothPart_holomorphic (sel : Tuple (Finset Λ) → Prop) (o : G')
    (P : Finset G') (E : Finset (EdgeOf G')) (V : Config G' n) :
    DifferentiableOn ℂ (fun z => (vary S w z).smoothPart T' u' sel o P E V) U := by
  by_cases hV : ∀ e ∈ E, ‖T'.diff V e‖ < 4 * u'
  · have he (z : ℂ) : (vary S w z).smoothPart T' u' sel o P E V =
        -∑' c, (vary S w z).smoothSummand T' sel o P E c V := by
      rw [Selections.smoothPart, ite_eq_left hV]
    simp_rw [he]
    exact (HolomorphicAnalysis.differentiableOn_tsum_of_bounded_sums hU
      (fun c => tuple_holomorphic S w T' U hw sel o P E c V)
      (fun z hz Y => (hlog z hz).smooth sel o P E V hV Y)).neg
  · have he (z : ℂ) : (vary S w z).smoothPart T' u' sel o P E V = 0 := by
      rw [Selections.smoothPart, ite_eq_right hV]
    simp_rw [he]
    exact differentiableOn_const _

include hw hU hlog in
private theorem correction_holomorphic (l : Selections.CorrKey G') (V : Config G' n) :
    DifferentiableOn ℂ (fun z => (vary S w z).corr T' u' l V) U := by
  have hf : DifferentiableOn ℂ (fun z =>
      if T'.Short u' l.2 V then
        ∑ o ∈ l.1, (vary S w z).smoothOut T' u' o l.1 l.2 V else 0) U := by
    split_ifs
    · exact DifferentiableOn.fun_sum fun o _ =>
        smoothPart_holomorphic S w T' u' U hw hU hlog (fun _ => True) o l.1 l.2 V
    · exact differentiableOn_const _
  unfold Selections.corr
  simp_rw [← Complex.exp_eq_exp_ℂ]
  exact DifferentiableOn.sub
    (Complex.differentiable_exp.differentiableOn.comp hf (Set.mapsTo_univ _ _))
    (differentiableOn_const _)

include hw in
private theorem member_holomorphic (C : Finset Λ) (V : Config G' n) :
    DifferentiableOn ℂ (fun z => (vary S w z).member T' u' C V) U := by
  by_cases ht : S.test T' u' V C
  · have he (z : ℂ) : (vary S w z).member T' u' C V =
        (vary S w z).weight C V := by
      rw [Selections.member, ite_eq_left (show (vary S w z).test T' u' V C from ht)]
    simp_rw [he]
    exact hw C V
  · have he (z : ℂ) : (vary S w z).member T' u' C V = 0 := by
      rw [Selections.member, ite_eq_right
        (show ¬ (vary S w z).test T' u' V C from ht)]
    simp_rw [he]
    exact differentiableOn_const _

include hw hU hlog in
private theorem coverSummand_holomorphic (P : Finset G') (J : Finset (EdgeOf G'))
    (Y : Finset (Selections.CorrKey G' ⊕ Finset Λ)) (V : Config G' n) :
    DifferentiableOn ℂ (fun z => (vary S w z).coverSummand T' u' P J Y V) U := by
  let key := S.IsJoined Y ∧ supportUnion S.joinSupp Y = P ∧ Y.toRight.biUnion S.outsOf = J
  by_cases hk : key
  · have he (z : ℂ) : (vary S w z).coverSummand T' u' P J Y V =
      ∏ x ∈ Y, Sum.elim (fun l => (vary S w z).corr T' u' l V)
        (fun C => (vary S w z).member T' u' C V) x := by
      rw [Selections.coverSummand, ite_eq_left (show (vary S w z).IsJoined Y ∧
        supportUnion (vary S w z).joinSupp Y = P ∧
          Y.toRight.biUnion (vary S w z).outsOf = J from hk)]
    simp_rw [he]
    apply DifferentiableOn.fun_finsetProd
    intro x _
    cases x with
    | inl l => exact correction_holomorphic S w T' u' U hw hU hlog l V
    | inr C => exact member_holomorphic S w T' u' U hw C V
  · have he (z : ℂ) : (vary S w z).coverSummand T' u' P J Y V = 0 := by
      rw [Selections.coverSummand, ite_eq_right (show ¬ ((vary S w z).IsJoined Y ∧
        supportUnion (vary S w z).joinSupp Y = P ∧
          Y.toRight.biUnion (vary S w z).outsOf = J) from hk)]
    simp_rw [he]
    exact differentiableOn_const _

include hw hU hlog in
/-- The signed cover is a holomorphic absolutely convergent series. -/
theorem cover_holomorphic (P : Finset G') (J : Finset (EdgeOf G')) (V : Config G' n) :
    DifferentiableOn ℂ (fun z => (vary S w z).coverOut T' u' P J V) U :=
  HolomorphicAnalysis.differentiableOn_tsum_of_bounded_sums hU
    (fun Y => coverSummand_holomorphic S w T' u' U hw hU hlog P J Y V)
    (fun z hz Y => (hlog z hz).cover P J V Y)

end SigmaModel.HolomorphicOutputAux.SelectionFamily
