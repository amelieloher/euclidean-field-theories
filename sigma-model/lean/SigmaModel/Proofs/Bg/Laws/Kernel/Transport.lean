module

public import SigmaModel.Proofs.Bg.Laws.Kernel.Locality

/-!
# Transport of the conditional law

`CondLawTransport` identifies the laws for the embedded bond patches at L4778 and L7656.

-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

private theorem map_normalized_density {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} {T : α → γ} (hT : MeasurePreserving T μ ν)
    {ρ : γ → ℝ≥0∞} (hρ : Measurable ρ) :
    (normalize (μ.withDensity (ρ ∘ T))).map T = normalize (ν.withDensity ρ) := by
  have hMap : (μ.withDensity (ρ ∘ T)).map T = ν.withDensity ρ := by
    ext s hs
    rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs),
      withDensity_apply _ hs]
    exact hT.setLIntegral_comp_preimage hs hρ
  unfold normalize
  rw [Measure.map_smul _ hT.measurable.aemeasurable, ← hMap,
    Measure.map_apply hT.measurable MeasurableSet.univ, Set.preimage_univ]

private theorem relabel_preserves_product {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (n : ℕ) (e : ι ≃ ι') :
    MeasurePreserving (fun (q : Config ι n) (y : ι') => q (e.symm y))
      (productUnif ι n) (productUnif ι' n) := by
  have (i : ι') : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have h := measurePreserving_piCongrLeft (fun _ : ι' => sphUnif n) e
  have hRelabel : (fun (q : Config ι n) (y : ι') => q (e.symm y)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι' => Sph n) e) := by
    funext q y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp [MeasurableEquiv.coe_piCongrLeft]
  rw [hRelabel]
  exact h

private theorem mem_relabel_region {t w t' w' : ℕ} {Q : Finset (Site t w)}
    {Q' : Finset (Site t' w')} {f : Site t w → Site t' w'} {e : Q ≃ Q'}
    (he : ∀ x : Q, ((e x : Q') : Site t' w') = f x) (y : Site t' w') :
    y ∈ Q' ↔ ∃ x ∈ Q, f x = y := by
  constructor
  · intro hy
    exact ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).2, by rw [← he]; simp⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← he ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).2

private theorem glue_relabel {n t w t' w' : ℕ} {Q : Finset (Site t w)}
    {Q' : Finset (Site t' w')} {f : Site t w → Site t' w'} {e : Q ≃ Q'}
    (he : ∀ x : Q, ((e x : Q') : Site t' w') = f x)
    (hinj : Set.InjOn f ((Q : Set (Site t w)) ∪ exteriorNeighbours Q))
    {η : Config (Site t w) n} {η' : Config (Site t' w') n}
    (hη : ∀ x ∈ exteriorNeighbours Q, η' (f x) = η x)
    (q : Config Q n) {x : Site t w} (hx : x ∈ Q ∨ x ∈ exteriorNeighbours Q) :
    glue Q' (fun y => q (e.symm y)) η' (f x) = glue Q q η x := by
  by_cases h : x ∈ Q
  · have h' : f x ∈ Q' := (mem_relabel_region he _).mpr ⟨x, h, rfl⟩
    rw [glue_of_mem _ _ h', glue_of_mem _ _ h]
    congr 1
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (he ⟨x, h⟩).symm
  · have hxe := hx.resolve_left h
    have h' : f x ∉ Q' := by
      intro hc
      obtain ⟨z, hz, hzx⟩ := (mem_relabel_region he _).mp hc
      exact h (hinj (Or.inl hz) (Or.inr hxe) hzx ▸ hz)
    rw [glue_of_notMem _ _ h', glue_of_notMem _ _ h, hη x hxe]

private theorem energy_relabel {n t w t' w' : ℕ} (β : ℝ) {Q : Finset (Site t w)}
    {Q' : Finset (Site t' w')} {f : Site t w → Site t' w'} {e : Q ≃ Q'}
    (he : ∀ x : Q, ((e x : Q') : Site t' w') = f x)
    (hinj : Set.InjOn f ((Q : Set (Site t w)) ∪ exteriorNeighbours Q))
    (hstep : ∀ i : Fin 2, ∀ x ∈ bondsMeeting Q i,
      f (x + step t w i) = f x + step t' w' i)
    {η : Config (Site t w) n} {η' : Config (Site t' w') n}
    (hη : ∀ x ∈ exteriorNeighbours Q, η' (f x) = η x) (q : Config Q n) :
    energyOn β Q (glue Q q η) = energyOn β Q' (glue Q' (fun y => q (e.symm y)) η') := by
  unfold energyOn
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ ((mem_relabel_region he _).mpr ⟨x, h, rfl⟩)
    · obtain ⟨y, hy, hh⟩ := Finset.mem_image.mp h
      refine Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨f y, (mem_relabel_region he _).mpr ⟨y, hy, rfl⟩, ?_⟩)
      have hStep := hstep i x hx
      rw [show x + step t w i = y from (sub_eq_iff_eq_add.mp hh).symm] at hStep
      rw [hStep, add_sub_cancel_right]
  · intro x hx y hy hxy
    exact hinj (LawKernel.bond_endpoints hx).1 (LawKernel.bond_endpoints hy).1 hxy
  · intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · obtain ⟨x, hx, hxy⟩ := (mem_relabel_region he _).mp h
      exact ⟨x, Finset.mem_union_left _ hx, hxy⟩
    · obtain ⟨z, hz, hh⟩ := Finset.mem_image.mp h
      obtain ⟨x, hx, hxz⟩ := (mem_relabel_region he _).mp hz
      have hb : x - step t w i ∈ bondsMeeting Q i :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
      refine ⟨x - step t w i, hb, ?_⟩
      have hStep := hstep i _ hb
      rw [sub_add_cancel, hxz] at hStep
      rw [← hh, hStep, add_sub_cancel_right]
  · intro x hx
    obtain ⟨h₁, h₂⟩ := LawKernel.bond_endpoints hx
    unfold bondEnergy
    rw [glue_relabel he hinj hη q h₁, ← hstep i x hx, glue_relabel he hinj hη q h₂]

theorem CondLawTransport.proof : CondLawTransport.Stmt := by
  intro n t w t' w' β Q Q' f e he hinj hstep η η' hη
  have hρ : Measurable fun q : Config Q' n =>
      ENNReal.ofReal (Real.exp (-energyOn β Q' (glue Q' q η'))) := by
    have h := (continuous_energyOn β Q').comp (continuous_glue Q' η')
    exact (Real.continuous_exp.comp h.neg).measurable.ennreal_ofReal
  have hWeight : (fun q : Config Q n =>
      ENNReal.ofReal (Real.exp (-energyOn β Q (glue Q q η)))) =
      (fun q : Config Q' n => ENNReal.ofReal (Real.exp (-energyOn β Q' (glue Q' q η')))) ∘
        (fun q y => q (e.symm y)) := by
    funext q
    simp only [Function.comp_apply, energy_relabel β he hinj hstep hη q]
  unfold condLaw
  rw [hWeight]
  exact map_normalized_density (relabel_preserves_product n e) hρ

end SigmaModel.Bg
