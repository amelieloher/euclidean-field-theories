module

public import SigmaModel.Proofs.Hist.InverseEnergy.Palm

/-! # Difference of the generators for HistoryInverseEnergy (P2:L2061–2070) -/

public section

open MeasureTheory
open scoped BigOperators

namespace SigmaModel.HistoryInverseEnergy

open Hist Compact
open HistoryInverseOscillation (insertionAllowed)

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}

@[expose] def edgeDiff (F : d.Collection → ℂ) (γ : d.Collection) (g : d.Word) : ℂ :=
  F (Collection.insert γ g) - F γ

omit [Fintype X] [Fintype Y] [Fintype J] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem bounded_edgeDiff {F : d.Collection → ℂ} (hf : BoundedMeasurable F) :
    BoundedMeasurable (fun z : d.Collection × d.Word => edgeDiff F z.1 z.2) :=
  (hf.comp measurable_insert).sub (hf.comp measurable_fst)

@[expose] def death (F : d.Collection → ℂ) (γ : d.Collection) : ℂ :=
  ∑ j ∈ members γ, (F γ - F (Collection.erase γ j))

@[expose] def birth (d : StepData X Y (Site R R) J n) (E : Set d.Word) (r : State X Y n)
    (F : d.Collection → ℂ) (γ : d.Collection) : ℂ :=
  ∫ h, (d.rate E r γ h : ℂ) * edgeDiff F γ h ∂wordMeasure d

@[expose] def rateDiff (d : StepData X Y (Site R R) J n) (E : Set d.Word) (r : State X Y n)
    (γ : d.Collection) (g h : d.Word) : ℝ :=
  d.rate E r (Collection.insert γ g) h - d.rate E r γ h

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem neg_generator_eq (F : d.Collection → ℂ) {γ : d.Collection} (ha : d.active E r γ) :
    -d.generator E r F γ = death F γ - birth d E r F γ := by
  classical
  rw [StepData.generator, ite_eq_left ha, neg_add, death, birth, ← Finset.sum_neg_distrib]
  simp only [neg_sub]
  rw [sub_eq_add_neg]
  congr 2
  apply integral_congr_ae
  filter_upwards with g
  by_cases h : insertionAllowed d E r γ g
  · rw [HistoryInverseOscillation.delta_of_allowed F h, edgeDiff]
  · simp [rate_zero _ _ h]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem death_increment (F : d.Collection → ℂ) {γ : d.Collection} {g : d.Word}
    (hg : insertionAllowed d E r γ g) :
    edgeDiff (death F) γ g =
      edgeDiff F γ g + death (fun η => edgeDiff F η g) γ := by
  classical
  obtain ⟨k, hk0, hk, hgu, _⟩ := insert_active hg
  have hkm : k ∉ members γ := by simp [members, hk0]
  have hm : members (Collection.insert γ g) = insert k (members γ) := by
    ext j
    by_cases hj : j = k
    · subst j
      simp [members, hgu]
    · simp [members, hgu, hj]
  have herr : Collection.erase (Collection.insert γ g) k = γ := by
    rw [hgu, Collection.erase, Function.update_idem, ← hk0, Function.update_eq_self]
  rw [edgeDiff, death, hm, Finset.sum_insert hkm, herr, add_sub_assoc,
    death, death, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨h, hh⟩ : ∃ h, γ j = Sum.inr h := by
    cases he : γ j with
    | inl a => simp [members, he] at hj
    | inr h => exact ⟨h, rfl⟩
  rw [(erase_insert_comm hg hh).2.2]
  unfold edgeDiff
  abel

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem birth_integrand_increment {F : d.Collection → ℂ}
    {γ : d.Collection} {g : d.Word} (hg : insertionAllowed d E r γ g) (h : d.Word) :
    (d.rate E r (Collection.insert γ g) h : ℂ) * edgeDiff F (Collection.insert γ g) h -
        (d.rate E r γ h : ℂ) * edgeDiff F γ h =
      (d.rate E r (Collection.insert γ g) h : ℂ) *
        edgeDiff (fun η => edgeDiff F η g) γ h +
      (rateDiff d E r γ g h : ℂ) * edgeDiff F γ h := by
  by_cases hh : insertionAllowed d E r (Collection.insert γ g) h
  · rw [rateDiff, Complex.ofReal_sub]
    simp only [edgeDiff, (insert_after_insert hg hh).2.2]
    ring
  · simp [rateDiff, rate_zero _ _ hh]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem birth_increment (H : Context d E r) {F : d.Collection → ℂ}
    (hf : BoundedMeasurable F) {γ : d.Collection} {g : d.Word}
    (hg : insertionAllowed d E r γ g) :
    edgeDiff (birth d E r F) γ g =
      (∫ h, (d.rate E r (Collection.insert γ g) h : ℂ) *
        edgeDiff (fun η => edgeDiff F η g) γ h ∂wordMeasure d) +
      ∫ h, (rateDiff d E r γ g h : ℂ) * edgeDiff F γ h ∂wordMeasure d := by
  have := H.finite
  let ν := wordMeasure d
  let γg := Collection.insert γ g
  let A (h : d.Word) := (d.rate E r γg h : ℂ) * edgeDiff F γg h
  let B (h : d.Word) := (d.rate E r γ h : ℂ) * edgeDiff F γ h
  let C (h : d.Word) := (d.rate E r γg h : ℂ) * edgeDiff (fun η => edgeDiff F η g) γ h
  let D (h : d.Word) := (rateDiff d E r γ g h : ℂ) * edgeDiff F γ h
  have hr (η : d.Collection) : BoundedMeasurable (fun h => d.rate E r η h) := by
    exact H.rate.comp (g := fun h : d.Word => (η, h))
      (measurable_const.prodMk measurable_id)
  have he (η : d.Collection) {U : d.Collection → ℂ} (hu : BoundedMeasurable U) :
      BoundedMeasurable (fun h => edgeDiff U η h) := by
    exact (bounded_edgeDiff hu).comp (g := fun h : d.Word => (η, h))
      (measurable_const.prodMk measurable_id)
  have hDiff : BoundedMeasurable (fun ξ => edgeDiff F ξ g) := by
    exact (bounded_edgeDiff hf).comp (g := fun ξ : d.Collection => (ξ, g))
      (measurable_id.prodMk measurable_const)
  have hA : Integrable A ν := ((hr γg).ofReal.mul (he γg hf)).integrable _
  have hB : Integrable B ν := ((hr γ).ofReal.mul (he γ hf)).integrable _
  have hC : Integrable C ν := ((hr γg).ofReal.mul (he γ hDiff)).integrable _
  have hv : BoundedMeasurable (fun h => rateDiff d E r γ g h) := (hr γg).sub (hr γ)
  have hD : Integrable D ν := (hv.ofReal.mul (he γ hf)).integrable _
  change (∫ h, A h ∂ν) - (∫ h, B h ∂ν) = (∫ h, C h ∂ν) + ∫ h, D h ∂ν
  rw [← integral_sub hA hB, ← integral_add hC hD]
  exact integral_congr_ae (.of_forall (birth_integrand_increment (F := F) hg))

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem inverse_increment (H : Context d E r) {F G : d.Collection → ℂ}
    (h : d.inverseEquation E r F G) {γ : d.Collection} {g : d.Word}
    (hg : insertionAllowed d E r γ g) :
    edgeDiff F γ g = edgeDiff G γ g + death (fun η => edgeDiff G η g) γ -
      (∫ h, (d.rate E r (Collection.insert γ g) h : ℂ) *
        edgeDiff (fun η => edgeDiff G η g) γ h ∂wordMeasure d) -
      ∫ h, (rateDiff d E r γ g h : ℂ) * edgeDiff G γ h ∂wordMeasure d := by
  have he : edgeDiff F γ g = edgeDiff (fun η => -d.generator E r G η) γ g := by
    simp only [edgeDiff]
    rw [h.2.2.2.1 _ (insert_active hg).choose_spec.2.2.2, h.2.2.2.1 _ hg.1]
    abel
  rw [he, edgeDiff, neg_generator_eq _ (insert_active hg).choose_spec.2.2.2,
    neg_generator_eq _ hg.1]
  have hd := death_increment G hg
  have hb := birth_increment H (F := G) ⟨h.1, by obtain ⟨C, _, hC⟩ := h.2.1; exact ⟨C, hC⟩⟩ hg
  change death G (Collection.insert γ g) - death G γ = _ at hd
  change birth d E r G (Collection.insert γ g) - birth d E r G γ = _ at hb
  rw [sub_sub_sub_comm, hd, hb]
  abel

end

end SigmaModel.HistoryInverseEnergy
