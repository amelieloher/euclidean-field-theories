module

public import SigmaModel.Proofs.Hist.JetLocalisation.SplitJets
public import SigmaModel.Proofs.Hist.JetLocalisation.LabelTerm

/-! The energy partition polynomial in the comparison of the two short tests, P2:L2278–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ} {r : State X Y n}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {γ : d.Collection} {E : Set d.Word}
  {A D T V : Finset (Fin m)} {P₁ : Finpartition T} {P₂ : Finpartition V}
  {g : P₁.parts → d.Word} {f : P₂.parts → d.Word}

theorem ShortSeparation.split_polynomial_sub
    (H : ShortSeparation d C P c₀ cPath α sStar M M₀ β₀ s r I v A D γ)
    (B : SplitInsertions d E r M s I A D γ P₁ P₂ g f)
    {S U : Finset (Fin m)} (hS : S ⊆ A) (hU : U ⊆ D) :
    let η := shortCollection d E r M s I γ
    let ζ := insertMany d f (insertMany d g η)
    let ξ₁ := insertMany d g (sideCollection d E r M s I A γ)
    let ξ₂ := insertMany d f (sideCollection d E r M s I D γ)
    let D₀ := shortJetBound C d.b P M s
    let e₁ := exponentialPolynomial (fun q => d.exponent q ξ₁) r I v S
    let e₂ := exponentialPolynomial (fun q => d.exponent q ξ₂) r I v U
    |e₁ * e₂| ≤ partitionCount * D₀ ^ 10 ∧
    |exponentialPolynomial (fun q => d.exponent q ζ) r I v (S ∪ U) - e₁ * e₂| ≤
      (partitionCount * D₀ ^ 10) * (9 * Real.exp (-α * s)) := by
  let η := shortCollection d E r M s I γ
  let ζ := insertMany d f (insertMany d g η)
  let ξ₁ := insertMany d g (sideCollection d E r M s I A γ)
  let ξ₂ := insertMany d f (sideCollection d E r M s I D γ)
  let D₀ := shortJetBound C d.b P M s
  let a := subsetJet (fun q => d.exponent q ξ₁) r I v
  let b := subsetJet (fun q => d.exponent q ξ₂) r I v
  let F := splitFactor A D a b
  have hη : ShortInserted d r M s η := shortCollection_shortInserted H.point H.valid I
  have hζ : ShortInserted d r M s ζ :=
    (hη.insertMany H.point g B.first).insertMany H.point f B.second
  have hξ₁ : ShortInserted d r M s ξ₁ :=
    (shortCollection_shortInserted H.point H.valid (I ∘ A.orderEmbOfFin rfl)).insertMany
      H.point g B.left
  have hξ₂ : ShortInserted d r M s ξ₂ :=
    (shortCollection_shortInserted H.point H.valid (I ∘ D.orderEmbOfFin rfl)).insertMany
      H.point f B.right
  have hD := one_le_shortJetBound (d := d) (P := P) (s := s) H.rules.positive.1
    H.rules.positive.2.1 H.scalePos
  have hm : m ≤ 9 := by rcases H.admissible.2 with h | h <;> omega
  have hF (K : Finset (Fin m)) (hK : K.Nonempty) : |F K| ≤ D₀ := by
    unfold F splitFactor
    split_ifs
    · exact H.jet_le hξ₁ hK
    · exact H.jet_le hξ₂ hK
    · rw [abs_zero]
      exact zero_le_one.trans hD
  have h1 := partition_sum_le hm (S ∪ U) F hD hF
  have h2 := partition_sum_sub_le hm (S ∪ U) _ F hD
    (mul_nonneg (zero_le_one.trans hD) (Real.exp_nonneg (-α * s))) (fun K => H.jet_le hζ)
    hF (fun K => H.split_jet_sub B (K := K))
  have he := partitionPolynomial_split H.disjoint hS hU a b
  change (∑ Q : Finpartition (S ∪ U), ∏ K ∈ Q.parts, F K) =
    exponentialPolynomial (fun q => d.exponent q ξ₁) r I v S *
      exponentialPolynomial (fun q => d.exponent q ξ₂) r I v U at he
  dsimp only
  rw [← he]
  refine ⟨h1.trans ?_, h2.trans_eq ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (show 9 ≤ 10 by decide))
      (Nat.cast_nonneg _)
  · rw [pow_succ]
    ring

end SigmaModel.HistoryJetLocalisation
