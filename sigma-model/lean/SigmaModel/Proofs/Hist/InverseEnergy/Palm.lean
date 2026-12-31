module

public import SigmaModel.Proofs.Hist.InverseEnergy.Measure
public import SigmaModel.Proofs.Hist.InverseEnergy.BoundedTests
public import SigmaModel.Proofs.Hist.Oscillation.Integration

/-! # Palm balance for bounded tests in HistoryInverseEnergy (P2:L2054–2058) -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.HistoryInverseEnergy

open Hist Compact
open HistoryInverseOscillation (insertionAllowed)

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}

@[expose] def deletionSum {V : Type*} [AddCommMonoid V] (f : d.Collection × d.Word → V)
    (γ : d.Collection) : V :=
  ∑ j : J, match γ j with
    | Sum.inl _ => 0
    | Sum.inr g => f (Collection.erase γ j, g)

/-- Fixed-endpoint data for the balanced insertion and deletion process. -/
structure Context (d : StepData X Y (Site R R) J n) (E : Set d.Word)
    (r : State X Y n) : Prop where
  finite : IsFiniteMeasure (wordMeasure d)
  probability : IsProbabilityMeasure (d.π E r)
  active : ∀ᵐ γ ∂d.π E r, d.active E r γ
  rate : BoundedMeasurable (fun z : d.Collection × d.Word => d.rate E r z.1 z.2)
  commute : ∀ γ g h, d.active E r γ →
    d.rate E r γ g * d.rate E r (Collection.insert γ g) h =
      d.rate E r γ h * d.rate E r (Collection.insert γ h) g
  palm : ∀ f : d.Collection × d.Word → ℝ≥0∞, Measurable f →
    (∫⁻ γ, deletionSum f γ ∂d.π E r) =
      ∫⁻ γ, ∫⁻ g, ENNReal.ofReal (d.rate E r γ g) * f (γ, g) ∂wordMeasure d ∂d.π E r

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem rate_pos_iff (γ : d.Collection) (g : d.Word) :
    0 < d.rate E r γ g ↔ insertionAllowed d E r γ g :=
  HistoryInverseOscillation.rate_pos_iff

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem rate_zero (γ : d.Collection) (g : d.Word) (h : ¬insertionAllowed d E r γ g) :
    d.rate E r γ g = 0 :=
  HistoryInverseOscillation.rate_eq_zero_of_forbidden h

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem rate_nonneg (γ : d.Collection) (g : d.Word) : 0 ≤ d.rate E r γ g := by
  by_cases h : insertionAllowed d E r γ g
  · exact ((rate_pos_iff γ g).2 h).le
  · simp [rate_zero γ g h]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem deletionSum_congr {V : Type*} [AddCommMonoid V] {f g : d.Collection × d.Word → V}
    {γ : d.Collection}
    (h : ∀ j w, γ j = Sum.inr w → f (Collection.erase γ j, w) = g (Collection.erase γ j, w)) :
    deletionSum f γ = deletionSum g γ := by
  apply Finset.sum_congr rfl
  intro j _
  cases hj : γ j with
  | inl a => rfl
  | inr w => exact h j w hj

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem deletionSum_eq_members {V : Type*} [AddCommMonoid V] (f : d.Collection × d.Word → V)
    (γ : d.Collection) :
    deletionSum f γ = ∑ j ∈ members γ, match γ j with
      | Sum.inl _ => 0
      | Sum.inr g => f (Collection.erase γ j, g) := by
  classical
  unfold deletionSum members
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases γ j <;> simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem bounded_deletionSum {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [MeasurableAdd₂ V] {f : d.Collection × d.Word → V} (hf : BoundedMeasurable f) :
    BoundedMeasurable (deletionSum f) := by
  classical
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨measurable_member_sum hf.measurable, Fintype.card J * max C 0, fun γ => ?_⟩
  unfold deletionSum
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ (α := J), ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => by
    cases hj : γ j with
    | inl a => simp
    | inr g => exact le_max_of_le_left (hC _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem deletionSum_sub {V : Type*} [AddCommGroup V] (f g : d.Collection × d.Word → V)
    (γ : d.Collection) :
    deletionSum (fun z => f z - g z) γ = deletionSum f γ - deletionSum g γ := by
  classical
  unfold deletionSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases γ j <;> simp

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem palm_nonneg (H : Context d E r) {f : d.Collection × d.Word → ℝ}
    (hf : BoundedMeasurable f) (hf₀ : ∀ z, 0 ≤ f z) :
    (∫ γ, deletionSum f γ ∂d.π E r) =
      ∫ γ, ∫ g, d.rate E r γ g * f (γ, g) ∂wordMeasure d ∂d.π E r := by
  classical
  have := H.finite
  have := H.probability
  have hb := H.rate.mul hf
  have hf' : Measurable (fun z => ENNReal.ofReal (f z)) := hf.measurable.ennreal_ofReal
  have hL γ : 0 ≤ deletionSum f γ := by
    apply Finset.sum_nonneg
    intro j _
    cases γ j
    · exact le_rfl
    · exact hf₀ _
  have hR γ g : 0 ≤ d.rate E r γ g * f (γ, g) :=
    mul_nonneg (rate_nonneg γ g) (hf₀ _)
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hL)
    (integral_nonneg fun γ => integral_nonneg (hR γ))).1
  rw [ofReal_integral_eq_lintegral_ofReal ((bounded_deletionSum hf).integrable _) (.of_forall hL),
    ofReal_integral_eq_lintegral_ofReal ((hb.integral_right _).integrable _)
      (.of_forall fun γ => integral_nonneg (hR γ))]
  have hr' (γ : d.Collection) : ENNReal.ofReal
      (∫ g, d.rate E r γ g * f (γ, g) ∂wordMeasure d) =
      ∫⁻ g, ENNReal.ofReal (d.rate E r γ g * f (γ, g)) ∂wordMeasure d :=
    ofReal_integral_eq_lintegral_ofReal
      ((hb.comp (measurable_const.prodMk measurable_id)).integrable _) (.of_forall (hR γ))
  simp_rw [hr']
  have hL' γ : ENNReal.ofReal (deletionSum f γ) =
      deletionSum (fun z => ENNReal.ofReal (f z)) γ := by
    unfold deletionSum
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro j _
      cases γ j <;> simp
    · intro j _
      cases γ j
      · exact le_rfl
      · exact hf₀ _
  simp_rw [hL', ENNReal.ofReal_mul (rate_nonneg _ _)]
  exact H.palm _ hf'

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem palm_integral (H : Context d E r) {f : d.Collection × d.Word → ℝ}
    (hf : BoundedMeasurable f) :
    (∫ γ, deletionSum f γ ∂d.π E r) =
      ∫ γ, ∫ g, d.rate E r γ g * f (γ, g) ∂wordMeasure d ∂d.π E r := by
  have := H.finite
  have := H.probability
  have hpos : BoundedMeasurable (fun z => max (f z) 0) := by
    obtain ⟨C, hC⟩ := hf.bound
    refine ⟨hf.measurable.max measurable_const, max C 0, fun z => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max ((le_abs_self _).trans (hC z)) le_rfl
  have hneg : BoundedMeasurable (fun z => max (-f z) 0) := by
    obtain ⟨C, hC⟩ := hf.bound
    refine ⟨hf.measurable.neg.max measurable_const, max C 0, fun z => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max ((neg_le_abs _).trans (hC z)) le_rfl
  have hsplit (z : d.Collection × d.Word) : f z = max (f z) 0 - max (-f z) 0 := by
    by_cases h : 0 ≤ f z
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith), zero_sub, neg_neg]
  conv_lhs => rw [show f = _ from funext hsplit]
  simp_rw [deletionSum_sub]
  rw [integral_sub ((bounded_deletionSum hpos).integrable _)
    ((bounded_deletionSum hneg).integrable _),
    palm_nonneg H hpos (fun _ => le_max_right _ _), palm_nonneg H hneg (fun _ => le_max_right _ _)]
  conv_rhs => enter [2, γ, 2, g]; rw [hsplit (γ, g), mul_sub]
  exact (integral_integral_sub ((H.rate.mul hpos).integrable _)
    ((H.rate.mul hneg).integrable _)).symm

end

end SigmaModel.HistoryInverseEnergy
