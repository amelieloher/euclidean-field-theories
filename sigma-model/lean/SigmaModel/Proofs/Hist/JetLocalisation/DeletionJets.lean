module

public import SigmaModel.Proofs.Hist.JetLocalisation.DeletionDomain
public import SigmaModel.Proofs.Hist.JetLocalisation.AgreementTuple

/-! The matched energy jets after deleting members outside the observed region, P2:L2260–2263. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ} {r : State X Y n}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {E : Set d.Word} {γ : d.Collection}

theorem subset_exponent_jet_delete
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r) (hM : 0 < M)
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hγ : d.active E r γ)
    (hno : ∀ o ∈ Compact.neighbourhood (jetSites d I Finset.univ) s,
      γ ∉ hasLongAt d M s o)
    {S : Finset (Finset (Fin m))} (g : S → d.Word)
    (hg : insertionAllowed d g E (shortHistory d M s) r I
      (shortCollection d E r M s I γ))
    (hu : Inserted d r (insertMany d g γ))
    (hu' : Inserted d r (insertMany d g (shortCollection d E r M s I γ)))
    {K : Finset (Fin m)} (hK : K.Nonempty) :
    let ξ := insertMany d g γ
    let ξ' := insertMany d g (shortCollection d E r M s I γ)
    let D := shortJetBound C d.b P M s
    |subsetJet (fun q => d.exponent q ξ) r I v K| ≤ D ∧
    |subsetJet (fun q => d.exponent q ξ') r I v K| ≤ D ∧
    |subsetJet (fun q => d.exponent q ξ) r I v K -
      subsetJet (fun q => d.exponent q ξ') r I v K| ≤ D * Real.exp (-α * (s / 2 : ℕ)) := by
  let η := shortCollection d E r M s I γ
  let ξ := insertMany d g γ
  let ξ' := insertMany d g η
  let N := jetLoad I ξ'
  let J := I ∘ K.orderEmbOfFin rfl
  let w := v ∘ K.orderEmbOfFin rfl
  let D₀ := 2 * chainConst C * d.b ^ (P + 1) * HistoryInsertionSmallness.growth C ^ (9 * N)
  have hmatch (o : Site R R) (ho : o ∈ Compact.neighbourhood (jetSites d I Finset.univ) s) :
      ∀ j, slotMoves d o (ξ j) = slotMoves d o (ξ' j) :=
    insertMany_slotMoves_congr g o (fun j =>
      (shortCollection_slotMoves hp.rules hγ ho (hno o ho) j).symm)
  have huA := undo_agree_of_slotMoves (r := r) (r' := r) hp.rules (fun _ _ => rfl) hmatch
  have hfilter (i : Fin K.card) :
      (moves d ξ).filter (keep d (d.blockOf (J i))) =
        (moves d ξ').filter (keep d (d.blockOf (J i))) := by
    have hi : d.blockOf (J i) ∈ jetSites d I Finset.univ :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (K.orderEmbOfFin rfl i))
    have h := hmatch (d.blockOf (J i))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hi, by simp [siteDist]⟩)
    rw [filter_moves_eq_slots, filter_moves_eq_slots, funext h]
  have hN' (i : Fin K.card) : ((moves d ξ').filter (keep d (d.blockOf (J i)))).length ≤ N := by
    have hvalid : ∀ g ∈ memberList ξ', g.Valid := by
      intro g hg
      obtain ⟨j, hj⟩ := HistoryInsertionSmallness.mem_memberList.mp hg
      exact (hu'.valid.1 j g hj).1.1
    refine (filter_length_le hvalid _).trans (Finset.single_le_sum
      (f := fun o => HistoryInsertionSmallness.load ξ' o) (fun _ _ => Nat.zero_le _) ?_)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (K.orderEmbOfFin rfl i))
  have hN (i : Fin K.card) : ((moves d ξ).filter (keep d (d.blockOf (J i)))).length ≤ N := by
    rw [hfilter i]
    exact hN' i
  have hm : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have hload := short_inserted_load hp.rules hM hm g hγ.2.1 hg
  have hlog := Real.log_nonneg (one_le_growth hp.rules.positive.1)
  have hpow : HistoryInsertionSmallness.growth C ^ (9 * N) ≤
      Real.exp ((81 / 8 * Real.log (HistoryInsertionSmallness.growth C)) * s / M) := by
    conv_lhs =>
      rw [← Real.exp_log (zero_lt_one.trans_le (one_le_growth hp.rules.positive.1)),
        ← Real.exp_nat_mul]
    rw [Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 9 * (9 * ((s : ℝ) / (8 * M))) * Real.log (HistoryInsertionSmallness.growth C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hload (by norm_num)) hlog
      _ = _ := by ring
  have hC := hp.rules.positive.1
  have hb := zero_le_one.trans hp.rules.positive.2.1
  have hK0 := chainConst_nonneg (zero_le_one.trans hC)
  have hD : D₀ ≤ shortJetBound C d.b P M s := by
    unfold D₀ shortJetBound
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb _)) hpow
      (pow_nonneg (zero_le_one.trans (one_le_growth hC)) _) (by positivity)
  have hD₀ : 0 ≤ D₀ := mul_nonneg (by positivity)
    (pow_nonneg (zero_le_one.trans (one_le_growth hC)) _)
  have hε : Real.exp (-α * diameter (d.blockOf ∘ J)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hp.rate (Nat.cast_nonneg _))
  have ha : d.Agree (Compact.neighbourhood (jetSites d J Finset.univ) (2 * (s / 2)))
      (Collection.undo ξ r) (Collection.undo ξ' r) :=
    fun z hz => huA z (neighbourhood_mono_radius (Nat.mul_div_le s 2)
      (label_neighbourhood I K (2 * (s / 2)) hz))
  have hadm := HistLog.admissible_sub hI hK
  have hn : ∀ i, ‖w i‖ ≤ 1 := fun _ => hv _
  refine ⟨(exponent_jet_decay hp.rules hp.smooth hp.incoming ξ hp.base hu.chart J w
      hadm hn hN).trans ((mul_le_of_le_one_right hD₀ hε).trans hD),
    (exponent_jet_decay hp.rules hp.smooth hp.incoming ξ' hp.base hu'.chart J w
      hadm hn hN').trans ((mul_le_of_le_one_right hD₀ hε).trans hD), ?_⟩
  exact (exponent_jet_agreement hp.rules hp.smooth hp.incoming ξ ξ' hp.base hp.base
      hu.chart hu'.chart J w hadm hn hN hfilter (fun _ _ => rfl) ha).trans
    (mul_le_mul_of_nonneg_right hD (Real.exp_nonneg _))

end SigmaModel.HistoryJetLocalisation
