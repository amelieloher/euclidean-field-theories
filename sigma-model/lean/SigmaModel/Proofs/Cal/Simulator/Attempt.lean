module

public import SigmaModel.Proofs.Cal.Simulator.FirstMark
public import SigmaModel.Proofs.Hist.Reconstruction.Measurability
public import SigmaModel.Statements.Cal.SimulatorSteps

/-!
# Seeded draws for `CalSimulator`, P2:L4633–4635

An attempt first decides success. On failure it samples the normalized failure
density by rejection from the prescribed mark reference.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.CalSimulator

noncomputable section

abbrev AttemptSeed (X : Type*) := unitInterval × ProposalStream X

def attemptSeedLaw {X : Type*} [MeasurableSpace X] (ν : Measure X) :
    Measure (AttemptSeed X) := volume.prod (probProposalLaw ν)

section Sampling

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]

def seededOutcome (p : A → ℝ) (f : A × X → ℝ) (C : ℝ) (a : A)
    (w : AttemptSeed X) : Unit ⊕ X :=
  if w.1.val ≤ p a then Sum.inl () else firstMark (fun z => f z / C) a w.2

theorem measurable_seededOutcome {p : A → ℝ} {f : A × X → ℝ} {C : ℝ}
    (hp : Measurable p) (hf : Measurable f) :
    Measurable fun z : A × AttemptSeed X => seededOutcome p f C z.1 z.2 :=
  measurable_const.ite
    (measurableSet_le (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
      (hp.comp measurable_fst))
    ((measurable_firstMark (hf.div_const C)).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

def outcomeReference (ν : Measure X) : Measure (Unit ⊕ X) :=
  Measure.dirac (Sum.inl ()) + ν.map Sum.inr

def outcomeDensity (p : A → ℝ) (f : A × X → ℝ) (a : A) : Unit ⊕ X → ℝ≥0∞ :=
  Sum.elim (fun _ => ENNReal.ofReal (p a)) (fun x => ENNReal.ofReal (f (a, x)))

theorem outcome_mass (ν : Measure X) {p : A → ℝ} {f : A × X → ℝ} (a : A)
    (hi : Integrable (fun x => f (a, x)) ν) (hm : Measurable f)
    (hp : 0 ≤ p a) (hf : ∀ x, 0 ≤ f (a, x))
    (hsum : p a + ∫ x, f (a, x) ∂ν = 1) :
    IsProbabilityMeasure ((outcomeReference ν).withDensity (outcomeDensity p f a)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, outcomeReference,
    lintegral_add_measure, lintegral_dirac',
    (show MeasurableEmbedding (Sum.inr : X → Unit ⊕ X) from
      ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩).lintegral_map]
  change ENNReal.ofReal (p a) + (∫⁻ x, ENNReal.ofReal (f (a, x)) ∂ν) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf),
    ← ENNReal.ofReal_add hp (integral_nonneg hf), hsum, ENNReal.ofReal_one]
  all_goals
    exact measurable_fun_sum measurable_const
      ((hm.comp measurable_prodMk_left).ennreal_ofReal)

theorem seededOutcome_inr (ν : Measure X) [IsProbabilityMeasure ν]
    {p : A → ℝ} {f : A × X → ℝ} {C : ℝ} (a : A) (hC : 1 ≤ C) (hf : Measurable f)
    (hp : 0 ≤ p a ∧ p a ≤ 1) (hb : ∀ x, 0 ≤ f (a,x) ∧ f (a,x) ≤ C)
    (hi : Integrable (fun x => f (a,x)) ν) (hsum : p a + ∫ x, f (a,x) ∂ν = 1)
    (B : Set X) (hB : MeasurableSet B) :
    attemptSeedLaw ν {w | seededOutcome p f C a w ∈ Sum.inr '' B} =
      ∫⁻ x in B, ENNReal.ofReal (f (a,x)) ∂ν := by
  have : IsProbabilityMeasure (probProposalLaw ν) := by unfold probProposalLaw; infer_instance
  let t : unitInterval := ⟨p a, hp⟩
  let E : Set (ProposalStream X) := {w | firstMark (fun z => f z / C) a w ∈ Sum.inr '' B}
  have hE : MeasurableSet E :=
    ((measurable_firstMark (hf.div_const C)).comp measurable_prodMk_left) hB.inr_image
  have he : {w | seededOutcome p f C a w ∈ Sum.inr '' B} = (Ioi t) ×ˢ E := by
    ext w
    by_cases hw : w.1.val ≤ p a
    · have hx : w.1 ∉ Ioi t := not_lt_of_ge hw
      simp [seededOutcome, hw, hx]
    · have hx : w.1 ∈ Ioi t := lt_of_not_ge hw
      simp [seededOutcome, hw, hx, E]
  rw [he, attemptSeedLaw, Measure.prod_prod, unitInterval.volume_Ioi]
  change ENNReal.ofReal (1 - p a) * probProposalLaw ν E = _
  by_cases hq : 0 < 1 - p a
  · let q := 1 - p a
    let g : X → ℝ := fun x => f (a,x) / q
    have hCq : 1 ≤ C / q := (le_div_iff₀ hq).mpr (by
      rw [one_mul]
      change 1 - p a ≤ C
      linarith [hp.1])
    have hg : Measurable g := (hf.comp measurable_prodMk_left).div_const q
    have hgb (x : X) : 0 ≤ g x ∧ g x ≤ C / q :=
      ⟨div_nonneg (hb x).1 hq.le, div_le_div_of_nonneg_right (hb x).2 hq.le⟩
    have hgi : (∫ x, g x ∂ν) = 1 := by
      rw [integral_div, div_eq_one_iff_eq (ne_of_gt hq)]
      linarith
    have hthreshold : ∀ x : X, g x / (C / q) = f (a,x) / C := by
      intro x
      dsimp [g]
      rw [div_div_div_cancel_right₀ (ne_of_gt hq)]
    have hset : E =
        {w | firstMark (fun z : Unit × X => g z.2 / (C / q)) () w ∈ Sum.inr '' B} := by
      ext w
      simp only [E, mem_ofPred_eq, mem_image]
      apply exists_congr
      intro x
      rw [and_congr_right_iff]
      intro _
      rw [eq_comm, eq_comm (a := Sum.inr x), firstMark_inr_iff, firstMark_inr_iff]
      simp only [FirstAccept, hthreshold]
    rw [hset, firstMark_inr_law ν g (C / q) hCq hg hgb hgi B hB, withDensity_apply _ hB,
      ← lintegral_const_mul'' _ hg.ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul hq.le, mul_div_cancel₀ _ (ne_of_gt hq)]
  · have hz : 1 - p a = 0 := le_antisymm (le_of_not_gt hq) (sub_nonneg.mpr hp.2)
    have hz' : (∫ x, f (a,x) ∂ν) = 0 := by linarith
    rw [hz, ENNReal.ofReal_zero, zero_mul]
    apply le_antisymm zero_le
    calc
      ∫⁻ x in B, ENNReal.ofReal (f (a,x)) ∂ν ≤ ∫⁻ x, ENNReal.ofReal (f (a,x)) ∂ν :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = 0 := by rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hb x).1),
        hz', ENNReal.ofReal_zero]


theorem seededOutcome_law (ν : Measure X) [IsProbabilityMeasure ν]
    {p : A → ℝ} {f : A × X → ℝ} {C : ℝ} (a : A) (hC : 1 ≤ C)
    (hpm : Measurable p) (hf : Measurable f)
    (hp : 0 ≤ p a ∧ p a ≤ 1) (hb : ∀ x, 0 ≤ f (a,x) ∧ f (a,x) ≤ C)
    (hi : Integrable (fun x => f (a,x)) ν) (hsum : p a + ∫ x, f (a,x) ∂ν = 1) :
    (attemptSeedLaw ν).map (seededOutcome p f C a) =
      (outcomeReference ν).withDensity (outcomeDensity p f a) := by
  classical
  let μ := (attemptSeedLaw ν).map (seededOutcome p f C a)
  let ρ := (outcomeReference ν).withDensity (outcomeDensity p f a)
  have hm : Measurable (seededOutcome p f C a) :=
    (measurable_seededOutcome hpm hf).comp measurable_prodMk_left
  have : IsProbabilityMeasure (probProposalLaw ν) := by unfold probProposalLaw; infer_instance
  have : IsProbabilityMeasure (attemptSeedLaw ν) := by unfold attemptSeedLaw; infer_instance
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ρ := outcome_mass ν a hi hf hp.1 (fun x => (hb x).1) hsum
  have hright (B : Set X) (hB : MeasurableSet B) : μ (Sum.inr '' B) = ρ (Sum.inr '' B) := by
    rw [show μ = (attemptSeedLaw ν).map (seededOutcome p f C a) from rfl,
      Measure.map_apply hm hB.inr_image]
    change attemptSeedLaw ν {w | seededOutcome p f C a w ∈ Sum.inr '' B} = _
    rw [seededOutcome_inr ν a hC hf hp hb hi hsum B hB]
    have hM : MeasurableSet (Sum.inr '' B : Set (Unit ⊕ X)) := hB.inr_image
    have he : MeasurableEmbedding (Sum.inr : X → Unit ⊕ X) :=
      ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩
    have hden : Measurable (outcomeDensity p f a) :=
      measurable_fun_sum measurable_const ((hf.comp measurable_prodMk_left).ennreal_ofReal)
    change _ = (outcomeReference ν).withDensity (outcomeDensity p f a) (Sum.inr '' B)
    rw [withDensity_apply _ hM, ← lintegral_indicator hM, outcomeReference,
      lintegral_add_measure, lintegral_dirac' _ (hden.indicator hM), he.lintegral_map,
      ← lintegral_indicator hB]
    simp only [indicator_of_notMem (show Sum.inl () ∉ Sum.inr '' B by simp), zero_add]
    refine lintegral_congr fun x => ?_
    have hx : (Sum.inr x : Unit ⊕ X) ∈ Sum.inr '' B ↔ x ∈ B := by simp
    rw [indicator_apply, indicator_apply, hx]
    rfl
  let R : Set (Unit ⊕ X) := Sum.inr '' univ
  have hR : MeasurableSet R := MeasurableSet.univ.inr_image
  have hcompl : μ Rᶜ = ρ Rᶜ := by
    rw [measure_compl hR (measure_ne_top _ _), measure_compl hR (measure_ne_top _ _),
      measure_univ, measure_univ, hright univ MeasurableSet.univ]
  change μ = ρ
  refine Measure.ext fun B hB => ?_
  have he : B ∩ R = Sum.inr '' (Sum.inr ⁻¹' B) := by
    ext x
    cases x <;> simp [R]
  have hc : B ∩ Rᶜ = if Sum.inl () ∈ B then Rᶜ else ∅ := by
    ext x
    obtain ⟨⟨⟩⟩ | x := x <;> by_cases h : Sum.inl () ∈ B <;> simp [R, h]
  rw [← measure_inter_add_sdiff B hR, ← measure_inter_add_sdiff B hR, Set.sdiff_eq, he,
    hright _ (measurable_inr hB), hc]
  split_ifs <;> simp [hcompl]

end Sampling

section Rules

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

def outcome (d : StepData X Y (Site R R) J n) (C : ℝ) (j : J) :
    State X Y n → AttemptSeed (d.rules j).Mark → Unit ⊕ (d.rules j).Mark :=
  seededOutcome (d.rules j).pass (d.rules j).fail C

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurable_outcome (hj : ∀ j, (d.rules j).Normalized) (j : J) :
    Measurable fun z : State X Y n × AttemptSeed (d.rules j).Mark => outcome d C j z.1 z.2 :=
  measurable_seededOutcome (hj j).2.2.1 (hj j).2.2.2.1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem outcome_supported (hC : 0 < C) (j : J) (r : State X Y n)
    (w : AttemptSeed (d.rules j).Mark) :
    Supported (rules := d.rules) ⟨j, (outcome d C j r w).getRight?⟩ r := by
  unfold outcome seededOutcome
  split_ifs with h
  · trivial
  · cases he : firstMark (fun z => (d.rules j).fail z / C) r w.2 with
    | inl => trivial
    | inr x =>
      obtain ⟨k, _, hp, rfl⟩ := (firstMark_inr_iff _ _ _ _).mp he
      exact subset_closure ((div_pos_iff_of_pos_right hC).mp hp)

omit [DecidableEq X] [DecidableEq Y] in
theorem outcome_law (hd : RuleProperties d C P c₀ cPath) (j : J) (r : State X Y n) :
    (attemptSeedLaw (d.rules j).reference).map (outcome d C j r) =
      (outcomeReference (d.rules j).reference).withDensity
        (outcomeDensity (d.rules j).pass (d.rules j).fail r) := by
  have hj := hd.normalized j
  have := hj.1
  exact seededOutcome_law _ r hd.positive.1 hj.2.2.1 hj.2.2.2.1 (hj.2.2.2.2.2.2.2.1 r)
    (fun x => ⟨hj.2.2.2.2.2.2.2.2.1 _, hd.failBound j r x⟩)
    (hj.2.2.2.2.2.2.2.2.2 r).1 (hj.2.2.2.2.2.2.2.2.2 r).2

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem outcome_agree (hl : ∀ j, (d.rules j).Local) (j : J) {r r' : State X Y n}
    (h : d.Agree (d.rules j).patch r r') (w : AttemptSeed (d.rules j).Mark) :
    outcome d C j r w = outcome d C j r' w := by
  have he := (hl j).2.2.2 r r' (fun x hx => h (.inl x) hx) (fun y hy => h (.inr y) hy)
  unfold outcome seededOutcome
  rw [he.1]
  split_ifs
  · rfl
  · let t := fun z : State X Y n × (d.rules j).Mark => (d.rules j).fail z / C
    change firstMark t r w.2 = firstMark t r' w.2
    have hsame (x : (d.rules j).Mark) :
        firstMark t r w.2 = Sum.inr x ↔ firstMark t r' w.2 = Sum.inr x := by
      rw [firstMark_inr_iff, firstMark_inr_iff]
      simp only [t, FirstAccept, he.2.1]
    cases hm : firstMark t r w.2 with
    | inr x => exact ((hsame x).mp hm).symm
    | inl u =>
      cases hn : firstMark t r' w.2 with
      | inl v => congr
      | inr x => rw [hm] at hsame; exact False.elim (Sum.inl_ne_inr ((hsame x).mpr hn))

end Rules

end
end SigmaModel.CalSimulator
