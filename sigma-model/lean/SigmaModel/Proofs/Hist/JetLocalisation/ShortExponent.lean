module

public import SigmaModel.Proofs.Hist.JetLocalisation.DeletionJets

/-! Energy jets on valid collections of short histories, P2:L2278–2280. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s t : ℕ} {r : State X Y n}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {η ξ : d.Collection}

structure ShortInserted (d : StepData X Y (Site R R) J n) (r : State X Y n)
    (M : ℝ) (s : ℕ) (η : d.Collection) : Prop extends Inserted d r η where
  short : ∀ g ∈ memberList η, g ∈ shortHistory d M s

theorem ShortInserted.insertMany (hη : ShortInserted d r M s η)
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r)
    {T : Finset (Finset (Fin m))} (g : T → d.Word) {E : Set d.Word}
    (hg : insertionAllowed d g E (shortHistory d M s) r I η) :
    ShortInserted d r M s (insertMany d g η) := by
  refine ⟨(insertMany_support hp.drop g hη.toInserted hg).1, fun f hf => ?_⟩
  have h := (insertMany_fixed hp.rules g η hη.valid hg Finset.univ
    (fun _ => Finset.subset_univ _)).2.1 f hf
  rcases h with h | ⟨j, rfl⟩
  · exact hη.short f h
  · exact (hg.1 j).2.2.1

omit [DecidableEq X] [DecidableEq Y] in
private theorem short_exponent_load (hp : RuleProperties d C P c₀ cPath)
    (hM : 0 < M) (hm : m ≤ 9) (hη : ShortInserted d r M s η) :
    (jetLoad I η : ℝ) ≤ 9 * ((s : ℝ) / (8 * M)) := by
  rw [jetLoad, Nat.cast_sum]
  calc
    _ ≤ ∑ _o ∈ jetBlocks d I, (s : ℝ) / (8 * M) :=
      Finset.sum_le_sum fun o _ => load_le_of_short hp hM η hη.valid o (fun g hg _ => hη.short g hg)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_jetBlocks_le I).trans hm) (by positivity)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem shortlist_length (hη : Collection.Valid d.cap η) (K : Finset (Fin m))
    (i : Fin K.card) :
    ((moves d η).filter (keep d (d.blockOf (I (K.orderEmbOfFin rfl i))))).length ≤ jetLoad I η := by
  have hvalid : ∀ g ∈ memberList η, g.Valid := by
    intro g hg
    obtain ⟨j, hj⟩ := HistoryInsertionSmallness.mem_memberList.mp hg
    exact (hη.1 j g hj).1.1
  refine (filter_length_le hvalid _).trans (Finset.single_le_sum
    (f := fun o => HistoryInsertionSmallness.load η o) (fun _ _ => Nat.zero_le _) ?_)
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (K.orderEmbOfFin rfl i))

omit [DecidableEq X] [DecidableEq Y] in
private theorem exponent_load_prefactor_le (hp : RuleProperties d C P c₀ cPath)
    (hM : 0 < M) (hm : m ≤ 9) (hη : ShortInserted d r M s η) :
    2 * chainConst C * d.b ^ (P + 1) * HistoryInsertionSmallness.growth C ^ (9 * jetLoad I η) ≤
      shortJetBound C d.b P M s := by
  have hC := hp.positive.1
  have hb := zero_le_one.trans hp.positive.2.1
  have hchain := chainConst_nonneg (zero_le_one.trans hC)
  have hg := one_le_growth hC
  have hlog := Real.log_nonneg hg
  have hl := short_exponent_load (I := I) hp hM hm hη
  have hpow : HistoryInsertionSmallness.growth C ^ (9 * jetLoad I η) ≤
      Real.exp ((81 / 8 * Real.log (HistoryInsertionSmallness.growth C)) * s / M) := by
    conv_lhs => rw [← Real.exp_log (zero_lt_one.trans_le hg), ← Real.exp_nat_mul]
    rw [Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 9 * (9 * ((s : ℝ) / (8 * M))) * Real.log (HistoryInsertionSmallness.growth C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) hlog
      _ = _ := by ring
  unfold shortJetBound
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb _))
    hpow (pow_nonneg (zero_le_one.trans hg) _) (by positivity)

theorem subset_exponent_jet_short_decay
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r) (hM : 0 < M)
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hη : ShortInserted d r M s η) {K : Finset (Fin m)} (hK : K.Nonempty) :
    |subsetJet (fun q => d.exponent q η) r I v K| ≤ shortJetBound C d.b P M s *
      Real.exp (-α * diameter (d.blockOf ∘ I ∘ K.orderEmbOfFin rfl)) := by
  have hm : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have h := exponent_jet_decay hp.rules hp.smooth hp.incoming η hp.base hη.chart
    (I ∘ K.orderEmbOfFin rfl) (v ∘ K.orderEmbOfFin rfl) (HistLog.admissible_sub hI hK)
    (fun i => hv _) (shortlist_length (I := I) hη.valid K)
  exact h.trans (mul_le_mul_of_nonneg_right
    (exponent_load_prefactor_le (I := I) hp.rules hM hm hη) (Real.exp_nonneg _))

theorem subset_exponent_jet_short_agreement
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r) (hM : 0 < M)
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hη : ShortInserted d r M s η) (hξ : Inserted d r ξ) {K : Finset (Fin m)}
    (hK : K.Nonempty)
    (h : ∀ o ∈ Compact.neighbourhood (jetSites d I K) (2 * t),
      ∀ j, slotMoves d o (η j) = slotMoves d o (ξ j)) :
    |subsetJet (fun q => d.exponent q η) r I v K - subsetJet (fun q => d.exponent q ξ) r I v K| ≤
      shortJetBound C d.b P M s * Real.exp (-α * t) := by
  let J := I ∘ K.orderEmbOfFin rfl
  have hj : jetSites d J Finset.univ = jetSites d I K := by
    rw [HistLog.jetSites_sub, HistLog.map_univ_orderEmb]
  have hfilter (i : Fin K.card) :
      (moves d η).filter (keep d (d.blockOf (J i))) =
        (moves d ξ).filter (keep d (d.blockOf (J i))) := by
    have hi := Finset.mem_image_of_mem (d.blockOf ∘ I) (Finset.orderEmbOfFin_mem K rfl i)
    have hi' : d.blockOf (J i) ∈ Compact.neighbourhood (jetSites d I K) (2 * t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hi, by simp [J, siteDist]⟩
    rw [filter_moves_eq_slots, filter_moves_eq_slots, funext (h _ hi')]
  have ha : d.Agree (Compact.neighbourhood (jetSites d J Finset.univ) (2 * t))
      (Collection.undo η r) (Collection.undo ξ r) := by
    rw [hj]
    exact undo_agree_of_slotMoves hp.rules (fun _ _ => rfl) h
  have hm : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have h' := exponent_jet_agreement hp.rules hp.smooth hp.incoming η ξ hp.base hp.base
    hη.chart hξ.chart J (v ∘ K.orderEmbOfFin rfl) (HistLog.admissible_sub hI hK)
    (fun i => hv _) (shortlist_length (I := I) hη.valid K) hfilter (fun _ _ => rfl) ha
  exact h'.trans (mul_le_mul_of_nonneg_right
    (exponent_load_prefactor_le (I := I) hp.rules hM hm hη) (Real.exp_nonneg _))

end SigmaModel.HistoryJetLocalisation





