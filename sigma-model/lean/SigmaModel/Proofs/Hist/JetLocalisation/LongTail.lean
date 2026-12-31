module

public import SigmaModel.Proofs.Hist.JetInsertion.Measurable
public import SigmaModel.Statements.Hist.Rates
import SigmaModel.Proofs.Hist.Insertion.TestBound

/-! A history covering a site fails the shortness cutoff with exponentially small probability,
as used in `HistoryJetLocalisation`, P2:L2252–2258. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory
open scoped ENNReal

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

@[expose] def longAt (d : StepData X Y (Site R R) J n) (M : ℝ) (s : ℕ) (x : Site R R) :
    Set d.Word := {g | x ∈ g.sites ∧ (s : ℝ) < 8 * M * g.1.count}

@[expose] def hasLongAt (d : StepData X Y (Site R R) J n) (M : ℝ) (s : ℕ) (x : Site R R) :
    Set d.Collection := {γ | ∃ g ∈ memberList γ, g ∈ longAt d M s x}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurableSet_longAt (M : ℝ) (s : ℕ) (x : Site R R) :
    MeasurableSet (longAt d M s x) :=
  HistoryJetInsertion.measurableSet_word_shape fun g =>
    x ∈ (g.1.biUnion fun j => (d.rules j).patch) ∧ (s : ℝ) < 8 * M * g.count

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_hasLongAt (M : ℝ) (s : ℕ) (x : Site R R) :
    MeasurableSet (hasLongAt d M s x) := by
  classical
  have he : hasLongAt d M s x =
      ⋃ j : J, (fun γ : d.Collection => γ j) ⁻¹' (Sum.inr '' longAt d M s x) := by
    ext γ
    simp only [hasLongAt, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨g, hg, h⟩
      obtain ⟨j, hj⟩ := HistoryJetInsertion.mem_memberList.mp hg
      exact ⟨j, g, h, hj.symm⟩
    · rintro ⟨j, g, hg, h⟩
      exact ⟨g, HistoryJetInsertion.mem_memberList.mpr ⟨j, h.symm⟩, hg⟩
  rw [he]
  have hms : MeasurableSet (Sum.inr '' longAt d M s x : Set (Unit ⊕ d.Word)) := by
    refine measurableSet_sum_iff.mpr ⟨?_, ?_⟩
    · have h₀ : Sum.inl ⁻¹' (Sum.inr '' longAt d M s x : Set (Unit ⊕ d.Word)) = ∅ := by
        ext u
        simp
      rw [h₀]
      exact MeasurableSet.empty
    · rw [Set.preimage_image_eq _ Sum.inr_injective]
      exact measurableSet_longAt M s x
  exact MeasurableSet.iUnion fun j => (measurable_pi_apply j) hms

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem hasLongAt_measure_le {E : Set d.Word} {r : State X Y n} {M c B : ℝ}
    (s : ℕ) (x : Site R R) (hM : 0 < M) (hc : 0 ≤ c) (hb : 0 ≤ d.b)
    [IsProbabilityMeasure (d.π E r)]
    (hrate : ∀ γ g, d.rate E r γ g ≤ Real.exp (-(2 * c) * d.b * g.1.count))
    (hbalance : ∀ F : d.Collection × d.Word → ℝ≥0∞, Measurable F →
      (∫⁻ γ, ∑ j : J, match γ j with
        | Sum.inl _ => 0
        | Sum.inr g => F (Collection.erase γ j, g) ∂d.π E r) =
      ∫⁻ γ, ∫⁻ g, ENNReal.ofReal (d.rate E r γ g) * F (γ, g)
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ∂d.π E r)
    (hsum : ∫⁻ g in {g : d.Word | x ∈ g.sites},
        ENNReal.ofReal (Real.exp (-c * d.b * g.1.count))
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤
          ENNReal.ofReal B) :
    d.π E r (hasLongAt d M s x) ≤
      ENNReal.ofReal (Real.exp (-c * d.b * (s / (8 * M)))) * ENNReal.ofReal B := by
  classical
  let μ := d.π E r
  let ν := historyReference (rules := d.rules) (budget := d.budget) d.cap
  set W := (longAt d M s x).indicator (1 : d.Word → ℝ≥0∞) with hWdef
  have hW : Measurable W := measurable_const.indicator (measurableSet_longAt M s x)
  let A := hasLongAt d M s x
  have hA := measurableSet_hasLongAt (d := d) M s x
  have hdom (γ : d.Collection) :
      A.indicator (1 : d.Collection → ℝ≥0∞) γ ≤
        ∑ j : J, Sum.elim (fun _ => 0) W (γ j) := by
    by_cases h : γ ∈ A
    · obtain ⟨g, hg, hl⟩ := h
      obtain ⟨j, hj⟩ := HistoryJetInsertion.mem_memberList.mp hg
      rw [Set.indicator_of_mem (show γ ∈ A from ⟨g, hg, hl⟩)]
      have h1 : Sum.elim (fun _ => 0) W (γ j) = 1 := by
        rw [hj, Sum.elim_inr, hWdef, Set.indicator_of_mem hl]
        rfl
      change 1 ≤ _
      rw [← h1]
      exact Finset.single_le_sum (f := fun j => Sum.elim (fun _ => 0) W (γ j))
        (fun _ _ => by positivity) (Finset.mem_univ j)
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  calc
    μ A = ∫⁻ γ, A.indicator (1 : d.Collection → ℝ≥0∞) γ ∂μ := by
      rw [lintegral_indicator hA]
      change μ A = ∫⁻ _ in A, (1 : ℝ≥0∞) ∂μ
      rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ γ, ∑ j : J, Sum.elim (fun _ => 0) W (γ j) ∂μ := lintegral_mono hdom
    _ = ∫⁻ γ, ∫⁻ g, ENNReal.ofReal (d.rate E r γ g) * W g ∂ν ∂μ := by
      have h := hbalance (fun p => W p.2) (hW.comp measurable_snd)
      refine (lintegral_congr fun γ => Finset.sum_congr rfl fun j _ => ?_).trans h
      cases γ j <;> rfl
    _ ≤ ∫⁻ _ : d.Collection, ENNReal.ofReal (Real.exp (-c * d.b * (s / (8 * M)))) *
        ENNReal.ofReal B ∂μ := by
      refine lintegral_mono fun γ => ?_
      let w := ENNReal.ofReal (Real.exp (-c * d.b * (s / (8 * M))))
      have hsite : MeasurableSet {g : d.Word | x ∈ g.sites} :=
        HistoryJetInsertion.measurableSet_word_shape fun g =>
          x ∈ g.1.biUnion (fun j => (d.rules j).patch)
      have er : Measurable fun g : d.Word => ENNReal.ofReal (Real.exp (-c * d.b * g.1.count)) :=
        (HistoryInsertionSmallness.measurable_of_shape (by intro g h hh; rw [hh])).ennreal_ofReal
      calc
        _ ≤ ∫⁻ g, w * {g : d.Word | x ∈ g.sites}.indicator
            (fun g => ENNReal.ofReal (Real.exp (-c * d.b * g.1.count))) g ∂ν := by
          refine lintegral_mono fun g => ?_
          by_cases h : g ∈ longAt d M s x
          · have hcov : g ∈ {g : d.Word | x ∈ g.sites} := h.1
            rw [hWdef, Set.indicator_of_mem h, Pi.one_apply, mul_one, Set.indicator_of_mem hcov]
            dsimp only [w]
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            apply ENNReal.ofReal_le_ofReal
            refine (hrate _ _).trans (Real.exp_le_exp.mpr ?_)
            have ht : (s : ℝ) / (8 * M) ≤ g.1.count :=
              (div_le_iff₀ (by positivity : 0 < 8 * M)).mpr (by simpa [mul_comm] using h.2.le)
            linarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hc hb)]
          · rw [hWdef, Set.indicator_of_notMem h, mul_zero]
            exact bot_le
        _ ≤ _ := by
          rw [lintegral_const_mul _ (er.indicator hsite), lintegral_indicator hsite]
          gcongr
    _ = _ := by simp [μ]

end SigmaModel.HistoryJetLocalisation

