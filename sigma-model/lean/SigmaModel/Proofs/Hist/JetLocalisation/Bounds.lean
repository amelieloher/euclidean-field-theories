module

public import SigmaModel.Proofs.Hist.JetLocalisation.Guard
public import SigmaModel.Proofs.Hist.Insertion.TestBound

/-! The supremum bound for `HistoryJetLocalisation`, P2:L2243–2249. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath α M β₀ : ℝ} {P sStar s : ℕ}
  {E : Set d.Word} {r : State X Y n} {I : Fin m → X ⊕ Y} {w : Fin m → Amb n}

omit [DecidableEq X] [DecidableEq Y] in
theorem load_le_of_short (hp : RuleProperties d C P c₀ cPath)
    (hM : 0 < M) (η : d.Collection) (hη : Collection.Valid d.cap η) (o : Site R R)
    (hshort : ∀ g ∈ memberList η, o ∈ g.moving → g ∈ shortHistory d M s) :
    (HistoryInsertionSmallness.load η o : ℝ) ≤ (s : ℝ) / (8 * M) := by
  by_cases h₀ : HistoryInsertionSmallness.load η o = 0
  · rw [h₀, Nat.cast_zero]
    positivity
  · obtain ⟨j, g, hj, hm, hload⟩ := load_slot hp.locality hη o h₀
    have hs : 8 * M * (g.1.count : ℝ) ≤ s :=
      hshort g (HistoryInsertionSmallness.mem_memberList.mpr ⟨j, hj⟩) hm
    rw [hload]
    exact (le_div_iff₀ (show 0 < 8 * M by positivity)).mpr (by simpa [mul_comm] using hs)

omit [DecidableEq X] [DecidableEq Y] in
private theorem short_load (hp : RuleProperties d C P c₀ cPath)
    (hM : 0 < M) (γ : d.Collection) (hvalid : Collection.Valid d.cap γ) (o : Site R R) :
    (HistoryInsertionSmallness.load (shortCollection d E r M s I γ) o : ℝ) ≤
      (s : ℝ) / (8 * M) := by
  let η := shortCollection d E r M s I γ
  have hη : Collection.Valid d.cap η :=
    ⟨fun j g h => hvalid.1 j g (shortCollection_eq_inr h).1,
      fun j k g h hjk hg hh => hvalid.2 j k g h hjk (shortCollection_eq_inr hg).1
        (shortCollection_eq_inr hh).1⟩
  refine load_le_of_short hp hM η hη o fun g hg _ => ?_
  obtain ⟨j, hj⟩ := HistoryInsertionSmallness.mem_memberList.mp hg
  exact (shortCollection_eq_inr hj).2.2.1

omit [DecidableEq X] [DecidableEq Y] in
theorem short_jetLoad (hp : RuleProperties d C P c₀ cPath)
    (hM : 0 < M) (hm : m ≤ 9) (γ : d.Collection) (hvalid : Collection.Valid d.cap γ) :
    (jetLoad I (shortCollection d E r M s I γ) : ℝ) ≤ 9 * ((s : ℝ) / (8 * M)) := by
  have hpos : 0 ≤ (s : ℝ) / (8 * M) := by positivity
  have hcard : ((jetBlocks d I).card : ℝ) ≤ 9 := by
    exact_mod_cast (card_jetBlocks_le I).trans hm
  rw [jetLoad, Nat.cast_sum]
  calc
    _ ≤ ∑ _o ∈ jetBlocks d I, (s : ℝ) / (8 * M) :=
      Finset.sum_le_sum fun o _ => short_load hp hM γ hvalid o
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hpos

/-- The short restriction replaces the random load by a deterministic size bound. -/
theorem shortInsertionTest_le {M₀ : ℝ} (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r)
    (hM : 0 < M) (hI : admissibleJet I) (hw : ∀ i, ‖w i‖ ≤ 1) (γ : d.Collection) :
    |shortInsertionTest d E r M s I w γ| ≤
      3 * testConst C * d.b ^ (9 * (P + 1)) *
        Real.exp ((729 / 8 * Real.log (growth C)) * s / M) := by
  classical
  have hb : 0 ≤ d.b := le_trans zero_le_one hp.rules.positive.2.1
  have hC := hp.rules.positive.1
  have hl := one_le_growth hC
  have hlog := Real.log_nonneg hl
  have htest := testConst_nonneg (zero_le_one.trans hC)
  apply sup_of_valid E M s I w r (by positivity) _ γ
  intro η hη
  have hm : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have hload := short_jetLoad (E := E) (r := r) (I := I) (s := s) hp.rules hM hm η hη
  have h := test_le (permitted := shortHistory d M s) hp hI hw
    (active_shortCollection E M s I hp.base hη)
  have hε : Real.exp (-α * d.b) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hp.rate hb)
  have h3 : β₀ + Real.exp (-α * d.b) +
      (if Meets I (shortCollection d E r M s I η) then 1 else 0) ≤ 3 := by
    split_ifs <;> linarith [hp.small]
  have hg0 : 0 ≤ growth C ^ (81 * jetLoad I (shortCollection d E r M s I η)) :=
    pow_nonneg (zero_le_one.trans hl) _
  have hg : growth C ^ (81 * jetLoad I (shortCollection d E r M s I η)) ≤
      Real.exp ((729 / 8 * Real.log (growth C)) * s / M) := by
    conv_lhs => rw [← Real.exp_log (zero_lt_one.trans_le hl), ← Real.exp_nat_mul]
    rw [Real.exp_le_exp,
      Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 81 * (9 * ((s : ℝ) / (8 * M))) * Real.log (growth C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hload (by norm_num)) hlog
      _ = _ := by ring
  refine h.trans ?_
  calc
    _ ≤ testConst C * d.b ^ (9 * (P + 1)) * (growth C ^
        (81 * jetLoad I (shortCollection d E r M s I η)) * 3) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hg0) (by positivity)
    _ ≤ _ := by
      rw [show 3 * testConst C * d.b ^ (9 * (P + 1)) *
          Real.exp ((729 / 8 * Real.log (growth C)) * s / M) =
          testConst C * d.b ^ (9 * (P + 1)) *
            (Real.exp ((729 / 8 * Real.log (growth C)) * s / M) * 3) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (by norm_num))
        (by positivity)

end SigmaModel.HistoryJetLocalisation



