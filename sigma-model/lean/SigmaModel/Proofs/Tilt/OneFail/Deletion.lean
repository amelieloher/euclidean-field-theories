module

public import SigmaModel.Statements.Tilt.Failures
public import SigmaModel.Proofs.Hist.InverseEnergy.Measure

/-!
# `TiltOneFail`: the deletion induction at a fixed endpoint (P2:L5554–5559)

A collection with all labels of `T` failed has a member whose word fails at a chosen
`t ∈ T`. Removing this member leaves the labels of `T` outside its failures. The
insertion balance, the birth-rate bound and the word sum then give the induction on `T`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

namespace TiltOneFail

open Hist

section general

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq B] [Fintype J] [LinearOrder J]
  {n : ℕ} {d : Hist.StepData X Y B J n}

/-- A label has failed in a collection iff some member word fails at it. -/
theorem mem_failedLabels {γ : d.Collection} {t : J} :
    t ∈ failedLabels d γ ↔ ∃ j g, γ j = Sum.inr g ∧ t ∈ g.1.failures := by
  unfold failedLabels Hist.members
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, _, h⟩
    split at h
    · simp at h
    · exact ⟨j, _, by assumption, h⟩
  · rintro ⟨j, g, hj, h⟩
    exact ⟨j, by simp [hj], by simp [hj, h]⟩

/-- Deleting a member loses at most the failures of its word. -/
theorem sdiff_subset_failedLabels_erase {γ : d.Collection} {j : J} {g : d.Word}
    (hj : γ j = Sum.inr g) {T : Finset J} (hT : T ⊆ failedLabels d γ) :
    T \ g.1.failures ⊆ failedLabels d (Collection.erase γ j) := by
  intro u hu
  obtain ⟨hu, hug⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨k, h, hk, huh⟩ := mem_failedLabels.mp (hT hu)
  refine mem_failedLabels.mpr ⟨k, h, ?_, huh⟩
  have hkj : k ≠ j := by
    rintro rfl
    rw [hj] at hk
    cases hk
    exact hug huh
  unfold Collection.erase
  rw [Function.update_of_ne hkj]
  exact hk

end general

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : Hist.StepData X Y (Site R R) J n}

/-- The event that the labels of `T` have failed is measurable. -/
theorem measurableSet_subset_failedLabels (T : Finset J) :
    MeasurableSet {γ : d.Collection | T ⊆ failedLabels d γ} := by
  have h : {γ : d.Collection | T ⊆ failedLabels d γ} =
      ⋂ t ∈ T, ⋃ j : J, (fun γ : d.Collection => γ j) ⁻¹'
        (Sum.inr '' {g : d.Word | t ∈ g.1.failures}) := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_image]
    refine forall₂_congr fun t _ => mem_failedLabels.trans ?_
    exact exists_congr fun j => exists_congr fun g => by rw [and_comm, eq_comm]
  rw [h]
  refine Finset.measurableSet_biInter T fun t _ => MeasurableSet.iUnion fun j => ?_
  refine (measurableSet_inr_image.mpr ?_).preimage (measurable_pi_apply j)
  exact measurableSet_setOfPred.mpr
    (HistoryInverseEnergy.measurable_shape_fun (d := d) fun s => t ∈ s.failures)

end TiltOneFail

open Hist TiltOneFail in
/-- The deletion induction of P2:L5554–5559. -/
theorem TiltOneFail.proof : TiltOneFail.Stmt := by
  intro X Y J _ _ _ _ _ _ n R _ _ d r _ c hc hb hprob hrate hsum hbal T
  classical
  refine ⟨measurableSet_subset_failedLabels T, ?_⟩
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · simp
    set ref := Hist.historyReference (rules := d.rules) (budget := d.budget) d.cap with href
    set E : Finset J → Set d.Collection := fun A => {γ | A ⊆ failedLabels d γ} with hE
    set G : Finset J → Set d.Word := fun S => {g | g.1.failures = S} with hG
    set St : Finset (Finset J) := Finset.univ.filter fun S => t ∈ S with hSt
    set w : d.Word → ℝ≥0∞ := fun g => ENNReal.ofReal (Real.exp (-c*d.b*g.1.count)) with hw
    set w₂ : d.Word → ℝ≥0∞ :=
      fun g => ENNReal.ofReal (Real.exp (-2*c*d.b*g.1.count)) with hw₂
    have hEm : ∀ A, MeasurableSet (E A) := fun A => measurableSet_subset_failedLabels A
    have hGm : ∀ S, MeasurableSet (G S) := fun S => measurableSet_setOfPred.mpr
      (HistoryInverseEnergy.measurable_shape_fun (d := d) fun s => s.failures = S)
    have hw₂m : Measurable w₂ := HistoryInverseEnergy.measurable_shape_fun (d := d)
      fun s => ENNReal.ofReal (Real.exp (-2*c*d.b*s.count))
    have hwm : Measurable w := HistoryInverseEnergy.measurable_shape_fun (d := d)
      fun s => ENNReal.ofReal (Real.exp (-c*d.b*s.count))
    have hone : ∀ A, Measurable ((E A).indicator (1 : d.Collection → ℝ≥0∞)) :=
      fun A => measurable_one.indicator (hEm A)
    set F : d.Collection × d.Word → ℝ≥0∞ := fun p =>
      ∑ S ∈ St, (G S).indicator 1 p.2 * (E (T \ S)).indicator 1 p.1 with hF
    have hFm : Measurable F := Finset.measurable_sum _ fun S _ =>
      ((measurable_one.indicator (hGm S)).comp measurable_snd).mul
        ((hone _).comp measurable_fst)
    -- Delete a member which fails at `t`.
    have h1 : (d.π ∅ r) (E T) ≤ ∫⁻ γ : d.Collection, ∑ j : J, (match γ j with
        | Sum.inl _ => 0
        | Sum.inr g => F (Hist.Collection.erase γ j, g)) ∂d.π ∅ r := by
      rw [← lintegral_indicator_one (hEm T)]
      refine lintegral_mono fun γ => ?_
      refine Set.indicator_apply_le' (fun hγ => ?_) (fun _ => by positivity)
      obtain ⟨j, g, hj, htg⟩ := mem_failedLabels.mp (hγ ht)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
      simp only [hj, hF, Pi.one_apply]
      have hgS : g.1.failures ∈ St := by simpa [hSt] using htg
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hgS)
      rw [Set.indicator_of_mem (show g ∈ G g.1.failures from rfl),
        Set.indicator_of_mem (show Collection.erase γ j ∈ E (T \ g.1.failures) from
          sdiff_subset_failedLabels_erase hj hγ)]
      simp
    -- Insert the member again, at the birth rate.
    have h2 : ∀ γ : d.Collection,
        ∫⁻ g : d.Word, ENNReal.ofReal (d.rate ∅ r γ g) * F (γ, g) ∂ref ≤
          ∑ S ∈ St, (∫⁻ g in G S, w₂ g ∂ref) * (E (T \ S)).indicator 1 γ := by
      intro γ
      have hterm : ∀ S, Measurable fun g : d.Word =>
          (G S).indicator w₂ g * (E (T \ S)).indicator 1 γ :=
        fun S => (hw₂m.indicator (hGm S)).mul_const _
      calc ∫⁻ g : d.Word, ENNReal.ofReal (d.rate ∅ r γ g) * F (γ, g) ∂ref
          ≤ ∫⁻ g : d.Word, ∑ S ∈ St,
              (G S).indicator w₂ g * (E (T \ S)).indicator 1 γ ∂ref := by
            refine lintegral_mono fun g => ?_
            simp only [hF, Finset.mul_sum]
            refine Finset.sum_le_sum fun S _ => ?_
            rw [← mul_assoc]
            refine mul_le_mul_left ?_ _
            by_cases hg : g ∈ G S
            · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, Pi.one_apply, mul_one]
              exact ENNReal.ofReal_le_ofReal (hrate γ g).2
            · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, mul_zero]
        _ = _ := by
            rw [lintegral_finsetSum _ fun S _ => hterm S]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [lintegral_mul_const _ (hw₂m.indicator (hGm S)), lintegral_indicator (hGm S)]
    -- The induction for the remaining labels.
    have h3 : ∀ S ∈ St, (∫⁻ g in G S, w₂ g ∂ref) * (d.π ∅ r) (E (T \ S)) ≤
        ENNReal.ofReal (Real.exp (-c*d.b*T.card)) * ∫⁻ g in G S, w g ∂ref := by
      intro S hS
      have htS : t ∈ S := by simpa [hSt] using hS
      have hlt : T \ S ⊂ T := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun h => by
          rw [← h] at ht
          exact (Finset.mem_sdiff.mp ht).2 htS⟩
      have hA : ∫⁻ g in G S, w₂ g ∂ref ≤
          ENNReal.ofReal (Real.exp (-c*d.b*S.card)) * ∫⁻ g in G S, w g ∂ref := by
        rw [← lintegral_const_mul _ hwm]
        refine setLIntegral_mono (hwm.const_mul _) fun g (hg : g.1.failures = S) => ?_
        have hcount : S.card ≤ g.1.count := hg ▸ Finset.card_image_le
        simp only [hw, hw₂]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have : c*d.b*S.card ≤ c*d.b*g.1.count :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (mul_pos hc hb).le
        linarith
      have hexp : ENNReal.ofReal (Real.exp (-c*d.b*S.card)) *
          ENNReal.ofReal (Real.exp (-c*d.b*(T \ S).card)) ≤
            ENNReal.ofReal (Real.exp (-c*d.b*T.card)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have : c*d.b*T.card ≤ c*d.b*((T \ S).card + S.card) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card_sdiff_add_card)
            (mul_pos hc hb).le
        linarith
      calc (∫⁻ g in G S, w₂ g ∂ref) * (d.π ∅ r) (E (T \ S))
          ≤ (ENNReal.ofReal (Real.exp (-c*d.b*S.card)) * ∫⁻ g in G S, w g ∂ref) *
              ENNReal.ofReal (Real.exp (-c*d.b*(T \ S).card)) := mul_le_mul' hA (ih _ hlt)
        _ = (ENNReal.ofReal (Real.exp (-c*d.b*S.card)) *
              ENNReal.ofReal (Real.exp (-c*d.b*(T \ S).card))) * ∫⁻ g in G S, w g ∂ref := by
            ring
        _ ≤ _ := mul_le_mul_left hexp _
    -- The word sum at `t`.
    have h4 : ∑ S ∈ St, ∫⁻ g in G S, w g ∂ref ≤ 1 := by
      have hd : Set.PairwiseDisjoint (↑St) G := fun S _ S' _ h =>
        Set.disjoint_left.mpr fun g hg hg' => h (hg.symm.trans hg')
      rw [← lintegral_biUnion_finset hd fun S _ => hGm S]
      have hU : (⋃ S ∈ St, G S) = {g : d.Word | t ∈ g.1.failures} := by
        ext g
        simp [hSt, hG]
      rw [hU]
      exact hsum t
    calc (d.π ∅ r) (E T)
        ≤ ∫⁻ γ : d.Collection, ∫⁻ g : d.Word,
            ENNReal.ofReal (d.rate ∅ r γ g) * F (γ, g) ∂ref ∂d.π ∅ r :=
          h1.trans (hbal F hFm).le
      _ ≤ ∫⁻ γ : d.Collection, ∑ S ∈ St,
            (∫⁻ g in G S, w₂ g ∂ref) * (E (T \ S)).indicator 1 γ ∂d.π ∅ r := lintegral_mono h2
      _ = ∑ S ∈ St, (∫⁻ g in G S, w₂ g ∂ref) * (d.π ∅ r) (E (T \ S)) := by
          rw [lintegral_finsetSum _ fun S _ => (hone _).const_mul _]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [lintegral_const_mul _ (hone _), lintegral_indicator_one (hEm _)]
      _ ≤ ∑ S ∈ St, ENNReal.ofReal (Real.exp (-c*d.b*T.card)) * ∫⁻ g in G S, w g ∂ref :=
          Finset.sum_le_sum h3
      _ ≤ ENNReal.ofReal (Real.exp (-c*d.b*T.card)) := by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right' h4

end SigmaModel
