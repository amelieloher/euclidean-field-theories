module

public import SigmaModel.Proofs.Hist.InverseEnergy.Retained

/-! # Energy and edge integrals for HistoryInverseEnergy (P2:L2104–2107) -/

public section

open MeasureTheory

namespace SigmaModel.HistoryInverseEnergy

open Hist Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem bounded_death {A : Type*} [MeasurableSpace A] {Z : d.Collection × A → ℂ}
    (hZ : BoundedMeasurable Z) :
    BoundedMeasurable (fun z : d.Collection × A => death (fun η => Z (η, z.2)) z.1) := by
  classical
  obtain ⟨C, hC⟩ := hZ.bound
  refine ⟨?_, Fintype.card J * (2 * max C 0), fun z => ?_⟩
  · simp only [death, members, Finset.sum_filter]
    apply Finset.measurable_sum
    intro j _
    have he : Measurable (fun z : d.Collection × A => (Collection.erase z.1 j, z.2)) :=
      ((measurable_erase j).comp measurable_fst).prodMk measurable_snd
    have hm : MeasurableSet {z : d.Collection × A | (z.1 j).isRight} := by
      have hs : MeasurableSet (Set.range (Sum.inr : d.Word → Unit ⊕ d.Word)) :=
        measurableSet_range_inr
      convert hs.preimage ((measurable_pi_apply j).comp
        (measurable_fst : Measurable (Prod.fst : d.Collection × A → d.Collection))) using 1
      ext z
      cases heq : z.1 j <;> simp [heq]
    exact Measurable.ite hm (hZ.measurable.sub (hZ.measurable.comp he)) measurable_const
  · unfold death
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ members z.1, 2 * max C 0 := Finset.sum_le_sum fun j _ =>
        (norm_sub_le _ _).trans (by
          have h1 : ‖Z z‖ ≤ max C 0 := le_max_of_le_left (hC z)
          have h2 : ‖Z (Collection.erase z.1 j, z.2)‖ ≤ max C 0 := le_max_of_le_left (hC _)
          change ‖Z z‖ + ‖Z (Collection.erase z.1 j, z.2)‖ ≤ _
          linarith only [h1, h2])
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : ((members z.1).card : ℝ) ≤ Fintype.card J :=
          Nat.cast_le.mpr (Finset.card_le_univ _)
        exact mul_le_mul_of_nonneg_right hc (by positivity)

@[expose] def edgeIntegral (d : StepData X Y (Site R R) J n) (E : Set d.Word)
    (r : State X Y n) (f : d.Collection × d.Word → ℝ) : ℝ :=
  ∫ γ, ∫ g, f (γ, g) ∂wordMeasure d ∂d.π E r

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem edgeIntegral_mono (H : Context d E r) {f g : d.Collection × d.Word → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) (h : ∀ z, f z ≤ g z) :
    edgeIntegral d E r f ≤ edgeIntegral d E r g := by
  have := H.finite
  have := H.probability
  apply integral_mono ((hf.integral_right _).integrable _) ((hg.integral_right _).integrable _)
  intro γ
  have hi : Measurable (fun w : d.Word => (γ, w)) := measurable_const.prodMk measurable_id
  exact integral_mono ((hf.comp hi).integrable _) ((hg.comp hi).integrable _) (fun w => h (γ, w))

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem edgeIntegral_sub (H : Context d E r) {f g : d.Collection × d.Word → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    edgeIntegral d E r (fun z => f z - g z) = edgeIntegral d E r f - edgeIntegral d E r g := by
  have := H.finite
  have := H.probability
  exact integral_integral_sub (hf.integrable _) (hg.integrable _)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem edgeIntegral_div (f : d.Collection × d.Word → ℝ) (c : ℝ) :
    edgeIntegral d E r (fun z => f z / c) = edgeIntegral d E r f / c := by
  simp only [edgeIntegral, integral_div]

@[expose] def edgeDensity (d : StepData X Y (Site R R) J n) (E : Set d.Word)
    (r : State X Y n) (t : d.Word → ℝ) (z : d.Collection × d.Word) : ℝ :=
  t z.2 * d.rate E r z.1 z.2

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem bounded_edgeDensity (H : Context d E r) {t : d.Word → ℝ} (ht : BoundedMeasurable t) :
    BoundedMeasurable (edgeDensity d E r t) :=
  (ht.comp measurable_snd).mul H.rate

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem form_eq (H : Context d E r) {t : d.Word → ℝ} (ht : BoundedMeasurable t)
    {F : d.Collection → ℂ} (hf : BoundedMeasurable F) :
    d.form E r t F = edgeIntegral d E r (fun z => edgeDensity d E r t z *
      ‖edgeDiff F z.1 z.2‖ ^ 2) := by
  classical
  let f (z : d.Collection × d.Word) := t z.2 * ‖edgeDiff F z.1 z.2‖ ^ 2
  have hfb : BoundedMeasurable f :=
    (ht.comp measurable_snd).mul (bounded_edgeDiff hf).norm.sq
  have he : d.form E r t F = ∫ γ, deletionSum f γ ∂d.π E r := by
    apply integral_congr_ae
    filter_upwards [H.active] with γ ha
    rw [deletionSum_eq_members]
    apply Finset.sum_congr rfl
    intro j _
    cases hj : γ j with
    | inl a => rfl
    | inr g => simp only [f, edgeDiff, (erase_admits ha hj).2]
  rw [he, palm_integral H hfb]
  simp only [edgeIntegral, edgeDensity, f, mul_left_comm, mul_assoc]

end

end SigmaModel.HistoryInverseEnergy


