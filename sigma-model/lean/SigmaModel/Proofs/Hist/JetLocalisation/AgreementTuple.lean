module

public import SigmaModel.Proofs.Hist.JetLocalisation.AgreementData
public import SigmaModel.Proofs.Hist.JetLocalisation.TupleBound

/-! One tuple in the short test agreement estimate of P2:L2260–2275. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ}
  {r r' : State X Y n} {I : Fin m → X ⊕ Y} {v : Fin m → Amb n}
  {E : Set d.Word} {γ : d.Collection}

/-- A common bound for the short energy jets at either endpoint. -/
@[expose] noncomputable def shortJetBound (C b : ℝ) (P : ℕ) (M : ℝ) (s : ℕ) : ℝ :=
  (2 * chainConst C + C + 1) * b ^ (P + 1) *
    Real.exp ((81 / 8 * Real.log (HistoryInsertionSmallness.growth C)) * s / M)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem one_le_shortJetBound (hC : 1 ≤ C) (hb : 1 ≤ d.b) (hM : 0 < M) :
    1 ≤ shortJetBound C d.b P M s := by
  have hK := chainConst_nonneg (zero_le_one.trans hC)
  have hlog := Real.log_nonneg (one_le_growth hC)
  unfold shortJetBound
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hb))
    (Real.one_le_exp (by positivity))

theorem ShortAgreement.tuple_jets
    (H : ShortAgreement d C P c₀ cPath α sStar M M₀ β₀ s r r' I v γ)
    {S : Finset (Finset (Fin m))} (g : S → d.Word)
    (hg : insertionAllowed d g E (shortHistory d M s) r I (shortCollection d E r M s I γ))
    (hu : Inserted d r (insertMany d g (shortCollection d E r M s I γ)))
    (hu' : Inserted d r' (insertMany d g (shortCollection d E r M s I γ)))
    {K : Finset (Fin m)} (hK : K.Nonempty) :
    let D := shortJetBound C d.b P M s
    let ξ := insertMany d g (shortCollection d E r M s I γ)
    |subsetJet (fun q => d.exponent q ξ) r I v K| ≤ D ∧
    |subsetJet (fun q => d.exponent q ξ) r' I v K| ≤ D ∧
    |subsetJet (fun q => d.exponent q ξ) r I v K -
      subsetJet (fun q => d.exponent q ξ) r' I v K| ≤ D * Real.exp (-α * s) := by
  have hm : m ≤ 9 := by rcases H.admissible.2 with h | h <;> omega
  have hload := short_inserted_load H.point.rules H.hM hm g H.valid hg
  have hlog := Real.log_nonneg (one_le_growth H.point.rules.positive.1)
  have hgpow : HistoryInsertionSmallness.growth C ^
      (9 * jetLoad I (insertMany d g (shortCollection d E r M s I γ))) ≤
      Real.exp ((81 / 8 * Real.log (HistoryInsertionSmallness.growth C)) * s / M) := by
    conv_lhs =>
      rw [← Real.exp_log (zero_lt_one.trans_le (one_le_growth H.point.rules.positive.1)),
        ← Real.exp_nat_mul]
    rw [Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 9 * (9 * ((s : ℝ) / (8 * M))) * Real.log (HistoryInsertionSmallness.growth C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hload (by norm_num)) hlog
      _ = _ := by ring
  have hC := H.point.rules.positive.1
  have hb := zero_le_one.trans H.point.rules.positive.2.1
  have hK0 := chainConst_nonneg (zero_le_one.trans hC)
  have hD : _ ≤ shortJetBound C d.b P M s :=
    mul_le_mul_of_nonneg_left hgpow (by positivity)
  obtain ⟨h1, h2, h3⟩ := H.jet_estimates _ hu hu' hK
  exact ⟨h1.trans hD, h2.trans hD, h3.trans
    (mul_le_mul_of_nonneg_right hD (Real.exp_nonneg _))⟩

theorem ShortAgreement.tuple_bound
    (H : ShortAgreement d C P c₀ cPath α sStar M M₀ β₀ s r r' I v γ)
    (hs : sStar ≤ s) (A : Finset (Fin m)) (Q : Finpartition (Finset.univ \ A))
    (g : Q.parts → d.Word)
    (hg : insertionAllowed d g E (shortHistory d M s) r I (shortCollection d E r M s I γ))
    (x : Q.parts → Site R R) (hx : ∀ j, x j ∈ jetSites d I j.val) :
    let η := shortCollection d E r M s I γ
    let ξ := insertMany d g η
    let D := shortJetBound C d.b P M s
    let L := C * d.b ^ (P + 1) * (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
    |Real.exp (d.exponent r ξ - d.exponent r η) *
        (∑ Q : Finpartition A, ∏ K ∈ Q.parts, subsetJet (fun q => d.exponent q ξ) r I v K) *
        (∏ j : Q.parts, subsetJet (d.localWeight (g j)) r I v j.val) -
      Real.exp (d.exponent r' ξ - d.exponent r' η) *
        (∑ Q : Finpartition A, ∏ K ∈ Q.parts, subsetJet (fun q => d.exponent q ξ) r' I v K) *
        (∏ j : Q.parts, subsetJet (d.localWeight (g j)) r' I v j.val)| ≤
      (partitionCount * D ^ 10) * (9 + L) * Real.exp (-α * s) *
        ∏ j, siteWeight c₀ (x j) (g j) := by
  classical
  dsimp only
  let hp := H.point
  let η := shortCollection d E r M s I γ
  let ξ := insertMany d g η
  let D := shortJetBound C d.b P M s
  let L := C * d.b ^ (P + 1) * (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
  have hS : ∀ K ∈ Q.parts, K.Nonempty := fun _ => Q.nonempty_of_mem_parts
  have hη := short_support hp.drop hp.base H.valid (E := E) (s := s) (M := M) (I := I)
  have hη' : Inserted d r' η := by
    rw [show η = shortCollection d E r' M s I γ from
      shortCollection_congr hp.rules E H.size I H.spatial H.valid]
    exact short_support H.drop' H.hr' H.valid
  have hg' := insertionAllowed_congr hp.rules E H.size I H.spatial η hS g hg
  obtain ⟨hξ, hdrop⟩ := insertMany_support hp.drop g hη hg
  obtain ⟨hξ', hdrop'⟩ := insertMany_support H.drop' g hη' hg'
  have hfactor (j : Q.parts) :
      subsetJet (d.localWeight (g j)) r I v j.val =
      subsetJet (d.localWeight (g j)) r' I v j.val := by
    have hj := (hg.1 j).1
    refine subsetJet_localWeight_congr hp.rules _ hj (H.smooth _ hj) (fun z hz => ?_) I v _
    exact H.spatial z (neighbourhood_mono_radius (by omega) (insertedSites H.size hS g hg j hz))
  rw [← Finset.prod_congr rfl (fun j _ => hfactor j)]
  have hm : m ≤ 9 := by rcases H.admissible.2 with h | h <;> omega
  have hC := hp.rules.positive.1
  have hb1 := hp.rules.positive.2.1
  have hb := zero_le_one.trans hb1
  have hD := one_le_shortJetBound (P := P) (s := s) hC hb1 H.hM
  have hjet K hK := H.tuple_jets g hg hξ hξ' (K := K) hK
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
      ((Finset.card_le_univ j.val).trans (by simpa using hm)) (fun _ => H.norm _)
  have ha : d.exponent r ξ - d.exponent r η ≤ -(c₀ * d.b) * k := by
    unfold StepData.exponent
    linarith [mul_le_mul_of_nonneg_left hdrop hb]
  have ha' : d.exponent r' ξ - d.exponent r' η ≤ -(c₀ * d.b) * k := by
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
  have hinc := H.increment_estimate hs hS g η hη hη' hg
  have hV' := hV.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hD (show 9 ≤ 10 by decide)) (Nat.cast_nonneg _))
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (zero_le_one.trans hC) (pow_nonneg hb _))
    (Nat.cast_nonneg _)
  exact insertion_factor_sub_le ha ha' (Real.exp_nonneg _) hL0
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hD) _))
    (hUY.trans_eq (by change (partitionCount : ℝ) * (9 * D ^ 9 * (D * Real.exp (-α * s))) =
      partitionCount * D ^ 10 * (9 * Real.exp (-α * s)); ring)) hV' hinc hprod

end SigmaModel.HistoryJetLocalisation

