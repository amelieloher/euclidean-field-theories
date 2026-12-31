module

public import SigmaModel.Proofs.Hist.JetLocalisation.CompareTests
public import SigmaModel.Proofs.Hist.JetLocalisation.DeletionTuple
import all SigmaModel.Proofs.Hist.Insertion.TestBound

/-! Truncating long insertions and deleting histories which miss the read neighbourhood,
P2:L2258–2271. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryInsertionSmallness HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {E : Set d.Word} {γ : d.Collection}

theorem insertionTest_remove_long (S : Setup d)
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ S.r₀) (hM : 0 < M)
    (hE : MeasurableSet E) (hγ : d.active E S.r₀ γ) (hI : admissibleJet I)
    (hv : ∀ i, ‖v i‖ ≤ 1)
    (hsite : ∀ x : Site R R, ∫ g, siteWeight (d := d) (c₀ / 2) x g
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ 1) :
    |insertionTest d E Set.univ S.r₀ I v γ -
      insertionTest d E (shortHistory d M s) S.r₀ I v γ| ≤
      (2 ^ 9 : ℝ) * partitionCount *
        (termConst d C P I γ * Real.exp (-(c₀ / 4) * d.b * (s / (8 * M)))) := by
  classical
  have hm : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have hb := zero_le_one.trans hp.rules.positive.2.1
  have hc := hp.rules.positive.2.2.1
  have ht := termConst_nonneg (I := I) (γ := γ) hp
  have hsupp : ∀ g ∈ memberList γ, S.r₀ ∈ d.closedSupport g :=
    fun g hg => subset_closure (hγ.2.2 g hg).2
  have hΛ := mul_nonneg ht (Real.exp_nonneg (-(c₀ / 4) * d.b * (s / (8 * M))))
  refine compare_insertionTests S S hE hE MeasurableSet.univ measurableSet_shortHistory
    hγ hγ I v hv hm hΛ hsite ?_
  intro A Q g x hx
  rw [permittedIntegrand_eq, permittedIntegrand_eq]
  dsimp only
  have hmono : insertionAllowed d g E (shortHistory d M s) S.r₀ I γ →
      insertionAllowed d g E Set.univ S.r₀ I γ := fun h =>
    ⟨fun j => ⟨(h.1 j).1, (h.1 j).2.1, Set.mem_univ _, (h.1 j).2.2.2⟩, h.2⟩
  by_cases hg : insertionAllowed d g E Set.univ S.r₀ I γ
  · by_cases hgs : insertionAllowed d g E (shortHistory d M s) S.r₀ I γ
    · rw [ite_eq_left hg, ite_eq_left hgs, sub_self, norm_zero]
      exact mul_nonneg hΛ (Finset.prod_nonneg fun _ _ => siteWeight_nonneg _ _ _)
    · rw [ite_eq_left hg, ite_eq_right hgs, sub_zero, Real.norm_eq_abs]
      refine (integrand_le hp hγ.2.1 hsupp hI hv Q g hg x hx).trans ?_
      have hn : ¬ ∀ j, g j ∈ shortHistory d M s :=
        fun h => hgs ⟨fun j => ⟨(hg.1 j).1, (hg.1 j).2.1, h j, (hg.1 j).2.2.2⟩, hg.2⟩
      obtain ⟨j, hj⟩ := not_forall.mp hn
      have hj' : (s : ℝ) / (8 * M) ≤ (g j).1.count := by
        apply (div_le_iff₀ (show 0 < 8 * M by positivity)).mpr
        have hj : ¬ 8 * M * ((g j).1.count : ℝ) ≤ s := hj
        simpa [mul_comm] using (lt_of_not_ge hj).le
      let w (j : Q.parts) := siteWeight (c₀ / 2) (x j) (g j)
      have hexp (j : Q.parts) : w j = Real.exp (-(c₀ / 4) * d.b * (g j).1.count) := by
        unfold w siteWeight
        rw [ite_eq_left ((hg.1 j).2.2.2.2.1 (hx j))]
        congr 1
        ring
      have hsplit : (∏ j, siteWeight c₀ (x j) (g j)) = (∏ j, w j) * ∏ j, w j := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hexp, ← Real.exp_add]
        unfold siteWeight
        rw [ite_eq_left ((hg.1 j).2.2.2.2.1 (hx j))]
        congr 1
        ring
      have hw1 (i : Q.parts) : w i ≤ 1 := by
        rw [hexp, Real.exp_le_one_iff, neg_mul, neg_mul]
        exact neg_nonpos.mpr (by positivity)
      have hw0 : 0 ≤ w j := siteWeight_nonneg _ _ _
      have hw : (∏ i, w i) ≤ Real.exp (-(c₀ / 4) * d.b * (s / (8 * M))) := by
        rw [← Finset.mul_prod_erase (s := Finset.univ) w (Finset.mem_univ j)]
        refine (mul_le_of_le_one_right hw0
          (Finset.prod_le_one₀ (fun _ _ => siteWeight_nonneg _ _ _) fun i _ => hw1 i)).trans ?_
        change w j ≤ _
        rw [hexp, Real.exp_le_exp]
        exact mul_le_mul_of_nonpos_left hj' (by
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hb)
      rw [hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw
        (Finset.prod_nonneg fun _ _ => siteWeight_nonneg _ _ _)) ht |>.trans_eq (by ring)
  · rw [ite_eq_right hg, ite_eq_right (fun h => hg (hmono h)), sub_self, norm_zero]
    exact mul_nonneg hΛ (Finset.prod_nonneg fun _ _ => siteWeight_nonneg _ _ _)

theorem insertionTest_delete_outside (S : Setup d)
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ S.r₀)
    (hsize : SizeBound d M) (hM : 0 < M) (hs : sStar ≤ s / 2)
    (hE : MeasurableSet E) (hγ : d.active E S.r₀ γ)
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hno : ∀ o ∈ Compact.neighbourhood (jetSites d I Finset.univ) s,
      γ ∉ hasLongAt d M s o) :
    let D := shortJetBound C d.b P M s
    let L := C * d.b ^ (P + 1) * (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
    |insertionTest d E (shortHistory d M s) S.r₀ I v γ -
      shortInsertionTest d E S.r₀ M s I v γ| ≤
      (2 ^ 9 : ℝ) * partitionCount * (partitionCount * D ^ 10 * (9 + L) *
        Real.exp (-α * (s / 2 : ℕ))) := by
  classical
  dsimp only [shortInsertionTest]
  have hm : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have hh := active_shortCollection E M s I hp.base hγ.2.1
  have hC := zero_le_one.trans hp.rules.positive.1
  have hb := zero_le_one.trans hp.rules.positive.2.1
  have hD := zero_le_one.trans (one_le_shortJetBound (P := P) (s := s) hp.rules.positive.1
    hp.rules.positive.2.1 hM)
  have hΛ : 0 ≤ (partitionCount : ℝ) * shortJetBound C d.b P M s ^ 10 *
      (9 + C * d.b ^ (P + 1) *
        (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card) *
      Real.exp (-α * (s / 2 : ℕ)) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hD _))
      (by positivity)) (Real.exp_nonneg _)
  refine compare_insertionTests S S hE hE measurableSet_shortHistory measurableSet_shortHistory
    hγ hh I v hv hm hΛ (fun x => (hp.sum x).trans hp.small) ?_
  intro A Q g x hx
  have hS : ∀ K ∈ Q.parts, K.Nonempty := fun _ => Q.nonempty_of_mem_parts
  have heq := insertionAllowed_short_deletion hp.rules hsize hγ hno hS g
  rw [permittedIntegrand_eq, permittedIntegrand_eq]
  dsimp only
  by_cases hg : insertionAllowed d g E (shortHistory d M s) S.r₀ I γ
  · rw [ite_eq_left hg, ite_eq_left (heq.mp hg), Real.norm_eq_abs]
    exact deletion_tuple_bound hp hsize hM hs hI hv hγ hno A Q g hg x hx
  · rw [ite_eq_right hg, ite_eq_right (fun h => hg (heq.mpr h)), sub_self, norm_zero]
    exact mul_nonneg hΛ (Finset.prod_nonneg fun _ _ => siteWeight_nonneg _ _ _)

end SigmaModel.HistoryJetLocalisation


