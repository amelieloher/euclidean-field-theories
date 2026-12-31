module

public import SigmaModel.Proofs.Hist.JetLocalisation.DeletionJets

/-! Deleting outside histories in one short insertion tuple, P2:L2258–2268. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ} {r : State X Y n}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {E : Set d.Word} {γ : d.Collection}

theorem deletion_tuple_bound (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r)
    (hsize : SizeBound d M) (hM : 0 < M) (hs : sStar ≤ s / 2)
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hγ : d.active E r γ)
    (hno : ∀ o ∈ Compact.neighbourhood (jetSites d I Finset.univ) s,
      γ ∉ hasLongAt d M s o)
    (A : Finset (Fin m)) (Q : Finpartition (Finset.univ \ A))
    (g : Q.parts → d.Word) (hg : insertionAllowed d g E (shortHistory d M s) r I γ)
    (x : Q.parts → Site R R) (hx : ∀ j, x j ∈ jetSites d I j.val) :
    let η := shortCollection d E r M s I γ
    let ξ := insertMany d g γ
    let ξ' := insertMany d g η
    let D := shortJetBound C d.b P M s
    let L := C * d.b ^ (P + 1) * (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
    |Real.exp (d.exponent r ξ - d.exponent r γ) *
        (∑ Q : Finpartition A, ∏ K ∈ Q.parts, subsetJet (fun q => d.exponent q ξ) r I v K) *
        (∏ j : Q.parts, subsetJet (d.localWeight (g j)) r I v j.val) -
      Real.exp (d.exponent r ξ' - d.exponent r η) *
        (∑ Q : Finpartition A, ∏ K ∈ Q.parts, subsetJet (fun q => d.exponent q ξ') r I v K) *
        (∏ j : Q.parts, subsetJet (d.localWeight (g j)) r I v j.val)| ≤
      partitionCount * D ^ 10 * (9 + L) * Real.exp (-α * (s / 2 : ℕ)) *
        ∏ j, siteWeight c₀ (x j) (g j) := by
  classical
  dsimp only
  let η := shortCollection d E r M s I γ
  let ξ := insertMany d g γ
  let ξ' := insertMany d g η
  let D := shortJetBound C d.b P M s
  let B := Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)
  let L := C * d.b ^ (P + 1) * B.card
  have hS : ∀ K ∈ Q.parts, K.Nonempty := fun _ => Q.nonempty_of_mem_parts
  have hsupp : ∀ g ∈ memberList γ, r ∈ d.closedSupport g :=
    fun g hg => subset_closure (hγ.2.2 g hg).2
  have hγ' : Inserted d r γ := ⟨hγ.2.1, hsupp, (hp.drop _ hγ.2.1 hsupp).1⟩
  have hη := short_support hp.drop hp.base hγ.2.1 (E := E) (s := s) (M := M) (I := I)
  have hg' := (insertionAllowed_short_deletion hp.rules hsize hγ hno hS g).mp hg
  obtain ⟨hξ, hdrop⟩ := insertMany_support hp.drop g hγ' hg
  obtain ⟨hξ', hdrop'⟩ := insertMany_support hp.drop g hη hg'
  have hm : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have hC := hp.rules.positive.1
  have hb1 := hp.rules.positive.2.1
  have hb := zero_le_one.trans hb1
  have hD := one_le_shortJetBound (P := P) (s := s) hC hb1 hM
  have hjet K hK := subset_exponent_jet_delete hp hM hI hv hγ hno g hg' hξ hξ' (K := K) hK
  have hUY := partition_sum_sub_le hm A _ _ hD (by positivity)
      (fun K hK => (hjet K hK).1) (fun K hK => (hjet K hK).2.1)
      (fun K hK => (hjet K hK).2.2)
  have hV := partition_sum_le hm A _ hD (fun K hK => (hjet K hK).2.1)
  set k : ℝ := ∑ j : Q.parts, ((g j).1.count : ℝ) with hkdef
  let W := ∏ j : Q.parts, subsetJet (d.localWeight (g j)) r I v j.val
  have hW : |W| ≤ Real.exp (M₀ * k) := by
    rw [Finset.abs_prod, hkdef, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
    exact hp.weight (g j) (hg.1 j).1 _ _ _
      ((Finset.card_le_univ j.val).trans (by simpa using hm)) (fun _ => hv _)
  have ha : d.exponent r ξ - d.exponent r γ ≤ -(c₀ * d.b) * k := by
    unfold StepData.exponent
    linarith [mul_le_mul_of_nonneg_left hdrop hb]
  have ha' : d.exponent r ξ' - d.exponent r η ≤ -(c₀ * d.b) * k := by
    unfold StepData.exponent
    linarith [mul_le_mul_of_nonneg_left hdrop' hb]
  have hk : 0 ≤ k := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hprod : Real.exp (-(c₀ * d.b) * k) * |W| ≤ ∏ j, siteWeight c₀ (x j) (g j) := by
    refine (mul_le_mul_of_nonneg_left hW (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, show (∏ j, siteWeight c₀ (x j) (g j)) =
      Real.exp (-(c₀ / 2) * d.b * k) from ?_, Real.exp_le_exp]
    · have habsorb := mul_le_mul_of_nonneg_right hp.absorb hk
      have hlog := Real.log_nonneg (one_le_growth hC)
      nlinarith [mul_nonneg hk hlog]
    · rw [hkdef, Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ => ite_eq_left ((hg.1 j).2.2.2.2.1 (hx j))
  have hmov := insertedMoving hp.rules hsize hS g hg
  have hf := (insertMany_fixed hp.rules g γ hγ.2.1 hg B hmov).2.2
  have hf' := (insertMany_fixed hp.rules g η hη.valid hg' B hmov).2.2
  have hmatch (o : Site R R) (ho : o ∈ Compact.neighbourhood B (s / 2)) :
      ∀ j, slotMoves d o (γ j) = slotMoves d o (η j) := by
    have hor := neighbourhood_mono_radius (show s / 8 + s / 2 ≤ s by omega)
      (HistLog.neighbourhood_neighbourhood _ (s / 8) (s / 2) ho)
    exact fun j => (shortCollection_slotMoves hp.rules hγ hor (hno o hor) j).symm
  have hag := undo_agree_of_slotMoves (r := r) (r' := r) hp.rules (fun _ _ => rfl) hmatch
  have hag' := undo_agree_of_slotMoves (r := r) (r' := r) hp.rules (fun _ _ => rfl)
    (fun o ho => insertMany_slotMoves_congr g o (hmatch o ho))
  have hinc := exponent_increment_sub_le hb hp.incoming B (s / 2) hs γ ξ η ξ'
    hγ'.chart hξ.chart hη.chart hξ'.chart hf hf' hag hag'
  have hV' := hV.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hD (show 9 ≤ 10 by decide)) (Nat.cast_nonneg _))
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (zero_le_one.trans hC) (pow_nonneg hb _))
    (Nat.cast_nonneg _)
  exact insertion_factor_sub_le ha ha' (Real.exp_nonneg _) hL0
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hD) _))
    (hUY.trans_eq (by
      change (partitionCount : ℝ) * (9 * D ^ 9 * (D * Real.exp (-α * (s / 2 : ℕ)))) =
        partitionCount * D ^ 10 * (9 * Real.exp (-α * (s / 2 : ℕ)))
      ring)) hV' hinc hprod

end SigmaModel.HistoryJetLocalisation
