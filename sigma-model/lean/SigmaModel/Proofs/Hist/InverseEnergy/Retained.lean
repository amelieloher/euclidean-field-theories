module

public import SigmaModel.Proofs.Hist.InverseEnergy.Difference

/-! # Retained generator reversibility for HistoryInverseEnergy (P2:L2089–2104) -/

public section

open MeasureTheory

namespace SigmaModel.HistoryInverseEnergy

open Hist Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}

theorem pairing_sum {I : Type*} (a : ℂ) (s : Finset I) (f : I → ℂ) :
    pairing a (∑ i ∈ s, f i) = ∑ i ∈ s, pairing a (f i) := by
  simp only [pairing, Finset.mul_sum, Complex.re_sum]

theorem pairing_real_mul (a b : ℂ) (c : ℝ) :
    pairing a ((c : ℂ) * b) = c * pairing a b := by
  rw [pairing, mul_left_comm, Complex.re_ofReal_mul]
  rfl

theorem pairing_integral {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℂ}
    (a : ℂ) (hf : Integrable f μ) :
    pairing a (∫ x, f x ∂μ) = ∫ x, pairing a (f x) ∂μ := by
  simp only [pairing]
  rw [← integral_const_mul]
  exact (integral_re (hf.const_mul ((starRingEnd ℂ) a))).symm

@[expose] def retainedBirth (d : StepData X Y (Site R R) J n) (E : Set d.Word) (r : State X Y n)
    (Z : d.Collection → ℂ) (γ : d.Collection) (g : d.Word) : ℂ :=
  ∫ h, (d.rate E r (Collection.insert γ g) h : ℂ) * edgeDiff Z γ h ∂wordMeasure d

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem rate_commute (H : Context d E r) (γ : d.Collection) (g h : d.Word) :
    d.rate E r γ g * d.rate E r (Collection.insert γ g) h =
      d.rate E r γ h * d.rate E r (Collection.insert γ h) g := by
  by_cases ha : d.active E r γ
  · exact H.commute γ g h ha
  · rw [rate_zero γ g (fun hh => ha hh.1), rate_zero γ h (fun hh => ha hh.1), zero_mul, zero_mul]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem bounded_retained_birth_integrand {A : Type*} [MeasurableSpace A]
    (H : Context d E r) {η : A → d.Collection} {g h : A → d.Word}
    (hη : Measurable η) (hg : Measurable g) (hh : Measurable h)
    {Z : d.Collection → ℂ} (hZ : BoundedMeasurable Z) :
    BoundedMeasurable (fun a =>
      (d.rate E r (Collection.insert (η a) (g a)) (h a) : ℂ) * edgeDiff Z (η a) (h a)) := by
  have hi := measurable_insert (d := d) |>.comp (hη.prodMk hg)
  exact (H.rate.ofReal.comp (g := fun a => (Collection.insert (η a) (g a), h a))
      (hi.prodMk hh)).mul
    ((bounded_edgeDiff hZ).comp (g := fun a => (η a, h a)) (hη.prodMk hh))

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem retained_nonneg (H : Context d E r) {Z : d.Collection → ℂ}
    (hZ : BoundedMeasurable Z) (g : d.Word) :
    (∫ γ, d.rate E r γ g * pairing (Z γ) (retainedBirth d E r Z γ g) ∂d.π E r) ≤
      ∫ γ, d.rate E r γ g * pairing (Z γ) (death Z γ) ∂d.π E r := by
  classical
  have := H.finite
  have := H.probability
  let f (z : d.Collection × d.Word) :=
    d.rate E r (Collection.insert z.1 z.2) g *
      pairing (Z (Collection.insert z.1 z.2)) (edgeDiff Z z.1 z.2)
  let k (z : d.Collection × d.Word) :=
    d.rate E r (Collection.insert z.1 z.2) g * pairing (Z z.1) (edgeDiff Z z.1 z.2)
  have hb := H.rate.comp (g := fun z : d.Collection × d.Word =>
    (Collection.insert z.1 z.2, g)) (measurable_insert.prodMk measurable_const)
  have hf : BoundedMeasurable f :=
    hb.mul ((hZ.comp measurable_insert).pairing (bounded_edgeDiff hZ))
  have hk : BoundedMeasurable k :=
    hb.mul ((hZ.comp measurable_fst).pairing (bounded_edgeDiff hZ))
  have hdeath :
      (∫ γ, d.rate E r γ g * pairing (Z γ) (death Z γ) ∂d.π E r) =
        ∫ γ, deletionSum f γ ∂d.π E r := by
    apply integral_congr_ae
    filter_upwards [H.active] with γ ha
    rw [death, pairing_sum, Finset.mul_sum, deletionSum_eq_members]
    apply Finset.sum_congr rfl
    intro j hj
    cases he : γ j with
    | inl a => simp [members, he] at hj
    | inr h =>
      simp only [f, edgeDiff, (erase_admits ha he).2]
  have hbirth :
      (∫ γ, d.rate E r γ g * pairing (Z γ) (retainedBirth d E r Z γ g) ∂d.π E r) =
        ∫ γ, ∫ h, d.rate E r γ h * k (γ, h) ∂wordMeasure d ∂d.π E r := by
    apply integral_congr_ae
    filter_upwards with γ
    have hret := bounded_retained_birth_integrand H
      (η := fun _ : d.Word => γ) (g := fun _ => g) (h := fun h => h)
      measurable_const measurable_const measurable_id hZ
    rw [retainedBirth, pairing_integral _ (hret.integrable _), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with h
    rw [pairing_real_mul, ← mul_assoc, rate_commute H]
    simp only [k, mul_assoc]
  rw [hdeath, hbirth, palm_integral H hf]
  apply integral_mono (((H.rate.mul hk).integral_right _).integrable _)
    (((H.rate.mul hf).integral_right _).integrable _)
  intro γ
  have hkγ := (H.rate.mul hk).comp (g := fun h : d.Word => (γ, h))
    (measurable_const.prodMk measurable_id)
  have hfγ := (H.rate.mul hf).comp (g := fun h : d.Word => (γ, h))
    (measurable_const.prodMk measurable_id)
  apply integral_mono (hkγ.integrable _) (hfγ.integrable _)
  intro h
  have hp : pairing (Z γ) (edgeDiff Z γ h) ≤
      pairing (Z (Collection.insert γ h)) (edgeDiff Z γ h) := by
    rw [← sub_nonneg, ← pairing_sub_left]
    change 0 ≤ pairing (edgeDiff Z γ h) (edgeDiff Z γ h)
    rw [pairing_self]
    exact sq_nonneg _
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (rate_nonneg _ _)) (rate_nonneg _ _)

end

end SigmaModel.HistoryInverseEnergy



