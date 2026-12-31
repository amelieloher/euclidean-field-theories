module

public import SigmaModel.Proofs.Hist.JetLocalisation.AgreementTuple
public import SigmaModel.Proofs.Hist.JetLocalisation.Integrands
import all SigmaModel.Proofs.Hist.JetInsertion.Main

/-! Agreement of two short history tests on valid collections, P2:L2260–2275. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryInsertionSmallness HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {E : Set d.Word} {γ : d.Collection}

omit [DecidableEq X] [DecidableEq Y] in
private theorem integrable_siteWeight (hp : RuleProperties d C P c₀ cPath) (x : Site R R)
    [IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)] :
    Integrable (siteWeight (d := d) c₀ x)
      (historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
  have h : Measurable (siteWeight (d := d) c₀ x) :=
    measurable_of_shape (by intro g h hgh; unfold siteWeight Word.sites; rw [hgh])
  refine Integrable.of_bound h.aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (siteWeight_nonneg _ _ _)]
  unfold siteWeight
  split_ifs
  · rw [Real.exp_le_one_iff]
    have hc := hp.positive.2.2.1
    have hb := hp.positive.2.1
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg _)
  · exact zero_le_one

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem active_with_short_exclusion (E L : Set d.Word)
    {r : State X Y n} {η : d.Collection} (ha : d.active E r η)
    (hL : ∀ g ∈ memberList η, g ∈ L) : d.active (E ∪ Lᶜ) r η := by
  refine ⟨ha.1, ha.2.1, fun g hg => ⟨?_, (ha.2.2 g hg).2⟩⟩
  simp [(ha.2.2 g hg).1, hL g hg]

omit [DecidableEq X] [DecidableEq Y] in
private theorem short_mem {r : State X Y n}
    {g : d.Word} (hg : g ∈ memberList (shortCollection d E r M s I γ)) :
    g ∈ shortHistory d M s := by
  obtain ⟨j, hj⟩ := HistoryInsertionSmallness.mem_memberList.mp hg
  exact (shortCollection_eq_inr hj).2.2.1

private theorem short_term_agreement (S S' : Setup d)
    (H : ShortAgreement d C P c₀ cPath α sStar M M₀ β₀ s S.r₀ S'.r₀ I v γ)
    (hE : MeasurableSet E) (hs : sStar ≤ s) (A : Finset (Fin m))
    (Q : Finpartition (Finset.univ \ A)) :
    let η := shortCollection d E S.r₀ M s I γ
    let D := shortJetBound C d.b P M s
    let L := C * d.b ^ (P + 1) * (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
    |insertionTerm d E (shortHistory d M s) S.r₀ I v η Q -
      insertionTerm d E (shortHistory d M s) S'.r₀ I v η Q| ≤
      partitionCount * D ^ 10 * (9 + L) * Real.exp (-α * s) := by
  classical
  let hp := H.point
  let η := shortCollection d E S.r₀ M s I γ
  let L := shortHistory d M s
  let E₀ := E ∪ Lᶜ
  let Λ := (partitionCount : ℝ) * shortJetBound C d.b P M s ^ 10 *
    (9 + C * d.b ^ (P + 1) * (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card) *
      Real.exp (-α * s)
  have hC := hp.rules.positive.1
  have hb := hp.rules.positive.2.1
  have hD := one_le_shortJetBound (P := P) (s := s) hC hb H.hM
  have hΛ : 0 ≤ Λ := by
    have hC0 := zero_le_one.trans hC
    have hb0 := zero_le_one.trans hb
    have hD0 := zero_le_one.trans hD
    dsimp only [Λ]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hD0 _))
      (by positivity)) (Real.exp_nonneg _)
  have hL (g : d.Word) (hg : g ∈ memberList η) : g ∈ L := short_mem hg
  have ha := active_shortCollection E M s I hp.base H.valid
  have hη : η = shortCollection d E S'.r₀ M s I γ :=
    shortCollection_congr hp.rules E H.size I H.spatial H.valid
  have ha' : d.active E S'.r₀ η := hη ▸
    active_shortCollection E M s I H.hr' H.valid
  have ha₀ := active_with_short_exclusion E L ha hL
  have ha₀' := active_with_short_exclusion E L ha' hL
  have hE₀ : MeasurableSet E₀ := hE.union measurableSet_shortHistory.compl
  have hm : m ≤ 9 := by rcases H.admissible.2 with h | h <;> omega
  have hint := Setup_integrable_integrand S hE₀ ha₀ I v H.norm hm A Q
  have hint' := Setup_integrable_integrand S' hE₀ ha₀' I v H.norm hm A Q
  have hS : ∀ K ∈ Q.parts, K.Nonempty := fun _ => Q.nonempty_of_mem_parts
  let x : Q.parts → Site R R := fun j => d.blockOf (I (hS j.val j.property).choose)
  have hx (j : Q.parts) : x j ∈ jetSites d I j.val :=
    Finset.mem_image_of_mem _ (hS j.val j.property).choose_spec
  let μ := historyReference (rules := d.rules) (budget := d.budget) d.cap
  have : IsFiniteMeasure μ := hp.finite
  let ν := Measure.pi (fun _ : Q.parts => μ)
  let f := S.integrand I v E₀ Q η
  let f' := S'.integrand I v E₀ Q η
  have heq : ∀ g : Q.parts → d.Word, ∀ r,
      insertionAllowed d g E₀ Set.univ r I η ↔ insertionAllowed d g E L r I η := by
    intro g q
    simp only [insertionAllowed, E₀, Set.mem_union, Set.mem_compl_iff, not_or, not_not,
      Set.mem_univ, true_and, and_assoc]
  have hnorm (g : Q.parts → d.Word) :
      ‖f g - f' g‖ ≤ Λ * ∏ j, siteWeight c₀ (x j) (g j) := by
    have ha' := insertionAllowed_congr hp.rules E H.size I H.spatial η hS g
    have ha := insertionAllowed_congr hp.rules E H.size I (agree_comm' H.spatial) η hS g
    unfold f f' Setup.integrand
    simp only [heq]
    by_cases hg : insertionAllowed d g E L S.r₀ I η
    · rw [ite_eq_left hg, ite_eq_left (ha' hg), Real.norm_eq_abs]
      exact H.tuple_bound hs A Q g hg x hx
    · rw [ite_eq_right hg, ite_eq_right (fun h => hg (ha h)), sub_self, norm_zero]
      exact mul_nonneg hΛ (Finset.prod_nonneg fun _ _ => siteWeight_nonneg _ _ _)
  have hmajor : Integrable (fun g : Q.parts → d.Word => Λ * ∏ j, siteWeight c₀ (x j) (g j)) ν :=
    (Integrable.fintype_prod_dep fun j => integrable_siteWeight hp.rules (x j)).const_mul _
  have hbound := norm_integral_le_of_norm_le hmajor (ae_of_all _ hnorm)
  rw [integral_const_mul, integral_fintype_prod_eq_prod, integral_sub hint hint',
    Real.norm_eq_abs] at hbound
  have hmass : ∏ j : Q.parts, ∫ g, siteWeight c₀ (x j) g ∂μ ≤ 1 := by
    calc
      _ ≤ ∏ _j : Q.parts, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => siteWeight_nonneg _ _ _)
          fun j _ => (hp.sum (x j)).trans hp.small
      _ = _ := Finset.prod_const_one
  change |insertionTerm d E L S.r₀ I v η Q - insertionTerm d E L S'.r₀ I v η Q| ≤ Λ
  rw [insertionTerm_exclusion (L := L) (r := S.r₀) η,
    insertionTerm_exclusion (L := L) (r := S'.r₀) η,
    S.insertionTerm_eq, S'.insertionTerm_eq]
  exact hbound.trans ((mul_le_mul_of_nonneg_left hmass hΛ).trans_eq (mul_one _))

theorem ShortAgreement.test_agreement (S S' : Setup d)
    (H : ShortAgreement d C P c₀ cPath α sStar M M₀ β₀ s S.r₀ S'.r₀ I v γ)
    (hE : MeasurableSet E) (hs : sStar ≤ s) :
    let D := shortJetBound C d.b P M s
    let L := C * d.b ^ (P + 1) * (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
    |shortInsertionTest d E S.r₀ M s I v γ - shortInsertionTest d E S'.r₀ M s I v γ| ≤
      (2 ^ 9 : ℝ) * partitionCount ^ 2 * D ^ 10 * (9 + L) * Real.exp (-α * s) := by
  classical
  dsimp only
  let D := shortJetBound C d.b P M s
  let L := C * d.b ^ (P + 1) * (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
  let U := (partitionCount : ℝ) * D ^ 10 * (9 + L) * Real.exp (-α * s)
  have hD := one_le_shortJetBound (C := C) (P := P) (s := s)
    H.point.rules.positive.1 H.point.rules.positive.2.1 H.hM
  have hC : 0 ≤ C := zero_le_one.trans H.point.rules.positive.1
  have hb : 0 ≤ d.b := zero_le_one.trans H.point.rules.positive.2.1
  have hU : 0 ≤ U := by
    dsimp only [U]
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (zero_le_one.trans hD) _)) (by linarith)) (Real.exp_nonneg _)
  have ha := active_shortCollection E M s I H.point.base H.valid
  have ha' := active_shortCollection E M s I H.hr' H.valid
  have he := shortCollection_congr H.point.rules E H.size I H.spatial H.valid
  have hm : m ≤ 9 := by rcases H.admissible.2 with h | h <;> omega
  unfold shortInsertionTest insertionTest
  rw [ite_eq_left ha, ite_eq_left ha', ← he, ← Finset.sum_sub_distrib]
  let η := shortCollection d E S.r₀ M s I γ
  have hterm (A : Finset (Fin m)) :
      |(∑ Q : Finpartition (Finset.univ \ A), insertionTerm d E (shortHistory d M s)
        S.r₀ I v η Q) - ∑ Q : Finpartition (Finset.univ \ A),
          insertionTerm d E (shortHistory d M s) S'.r₀ I v η Q| ≤ partitionCount * U := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun Q _ =>
      short_term_agreement S S' H hE hs A Q).trans ?_)
    change (∑ _ : Finpartition (Finset.univ \ A), U) ≤ _
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_partition_le hm (Finset.univ \ A)) hU
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun A _ => hterm A).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  have hpow : ((2 ^ m : ℕ) : ℝ) ≤ 2 ^ 9 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ one_le_two hm
  refine (mul_le_mul_of_nonneg_right hpow (mul_nonneg (Nat.cast_nonneg _) hU)).trans_eq ?_
  dsimp [U, L, D]
  ring

end SigmaModel.HistoryJetLocalisation


