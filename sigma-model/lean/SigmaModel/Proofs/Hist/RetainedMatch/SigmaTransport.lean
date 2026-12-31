module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# HistoryRetainedMatch: transport of subsets of a disjoint union (P2:L2176)

Two subsets of two disjoint unions of measure spaces, covered by a common set of
summands on which measure preserving equivalences are given, are measurably
equivalent with their restricted measures.
-/

public section

open MeasureTheory Function

namespace SigmaModel.HistoryRetainedMatch

variable {S S' T : Type*} {Φ : S → Type*} {Φ' : S' → Type*}
  [∀ s, MeasurableSpace (Φ s)] [∀ s, MeasurableSpace (Φ' s)]

theorem measurable_sigma_inj (s : S) : Measurable (Sigma.mk s : Φ s → Sigma Φ) :=
  fun _ hA => MeasurableSpace.measurableSet_iInf.1 hA s

theorem measurableSet_of_fibres {A : Set (Sigma Φ)} (h : ∀ s, MeasurableSet (Sigma.mk s ⁻¹' A)) :
    MeasurableSet A :=
  MeasurableSpace.measurableSet_iInf.2 h

theorem measurableSet_sigma_image (s : S) {B : Set (Φ s)} (hB : MeasurableSet B) :
    MeasurableSet (Sigma.mk s '' B : Set (Sigma Φ)) := by
  refine measurableSet_of_fibres fun s' => ?_
  by_cases h : s' = s
  · subst h
    rwa [sigma_mk_injective.preimage_image]
  · have h0 : (Sigma.mk s' ⁻¹' (Sigma.mk s '' B) : Set (Φ s')) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, -, hy⟩
      exact h (Sigma.mk.inj_iff.mp hy).1.symm
    rw [h0]
    exact MeasurableSet.empty

omit [∀ s, MeasurableSpace (Φ s)] in
private theorem sigma_cover_unique {σ : T → S} (hσ : Injective σ) {t t₂ : T}
    {y : Φ (σ t)} {y₂ : Φ (σ t₂)} (h : (⟨σ t, y⟩ : Sigma Φ) = ⟨σ t₂, y₂⟩) :
    ∃ h' : t = t₂, h' ▸ y = y₂ := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
  have ht := hσ h1
  subst ht
  exact ⟨rfl, eq_of_heq h2⟩

omit [∀ s, MeasurableSpace (Φ s)] [∀ s, MeasurableSpace (Φ' s)] in
/-- A map given summand by summand on a covered set. -/
private theorem sigma_exists_map {σ : T → S} {σ' : T → S'} (hσ : Injective σ)
    (R : Set (Sigma Φ)) (R' : Set (Sigma Φ')) (e : ∀ t, Φ (σ t) → Φ' (σ' t))
    (cov : ∀ x ∈ R, ∃ t y, x = ⟨σ t, y⟩)
    (hmem : ∀ t y, (⟨σ t, y⟩ : Sigma Φ) ∈ R → (⟨σ' t, e t y⟩ : Sigma Φ') ∈ R') :
    ∃ f : R → R', ∀ t y (h : (⟨σ t, y⟩ : Sigma Φ) ∈ R),
      (f ⟨_, h⟩).val = ⟨σ' t, e t y⟩ := by
  have key : ∀ x : R, ∃ z : R', ∀ t y, x.val = ⟨σ t, y⟩ → z.val = ⟨σ' t, e t y⟩ := by
    rintro ⟨x, hx⟩
    obtain ⟨t, y, rfl⟩ := cov x hx
    refine ⟨⟨_, hmem t y hx⟩, fun t₂ y₂ h => ?_⟩
    obtain ⟨h1, h2⟩ := sigma_cover_unique hσ h
    subst h1
    subst h2
    rfl
  choose f hf using key
  exact ⟨f, fun t y h => hf ⟨_, h⟩ t y rfl⟩

private theorem sigma_measurable_map [Countable T] {σ : T → S} {σ' : T → S'}
    {R : Set (Sigma Φ)} {R' : Set (Sigma Φ')} (hR : MeasurableSet R)
    (e : ∀ t, Φ (σ t) ≃ᵐ Φ' (σ' t)) (cov : ∀ x ∈ R, ∃ t y, x = ⟨σ t, y⟩)
    (f : R → R') (hf : ∀ t y (h : (⟨σ t, y⟩ : Sigma Φ) ∈ R),
      (f ⟨_, h⟩).val = ⟨σ' t, e t y⟩) : Measurable f := by
  refine Measurable.subtype_mk (h := fun x => (f x).2) (f := fun x => (f x).val) ?_
  intro A hA
  have h : (fun x => (f x).val) ⁻¹' A = Subtype.val ⁻¹'
      (⋃ t, Sigma.mk (σ t) '' (Sigma.mk (σ t) ⁻¹' R ∩ e t ⁻¹' (Sigma.mk (σ' t) ⁻¹' A))) := by
    ext ⟨x, hx⟩
    obtain ⟨t, y, rfl⟩ := cov x hx
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff, hf t y hx]
    constructor
    · intro h
      exact ⟨t, y, ⟨hx, h⟩, rfl⟩
    · rintro ⟨t₂, y₂, ⟨-, h₂⟩, h⟩
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
      have h1' : (⟨σ t₂, y₂⟩ : Sigma Φ) = ⟨σ t, y⟩ := Sigma.ext h1 h2
      have ht : σ t₂ = σ t := h1
      have key : ∀ (s : S) (z : Φ s), (⟨s, z⟩ : Sigma Φ) = ⟨σ t₂, y₂⟩ → s = σ t₂ :=
        fun s z hz => (Sigma.mk.inj_iff.mp hz).1
      have hfx := hf t₂ y₂ (h1' ▸ hx)
      have hsub : (⟨⟨σ t₂, y₂⟩, h1' ▸ hx⟩ : R) = ⟨⟨σ t, y⟩, hx⟩ := Subtype.ext h1'
      rw [hsub, hf t y hx] at hfx
      rw [hfx]
      exact h₂
  rw [h]
  refine measurable_subtype_coe (MeasurableSet.iUnion fun t => ?_)
  exact measurableSet_sigma_image _ ((measurable_sigma_inj _ hR).inter
    ((e t).measurable (measurable_sigma_inj _ hA)))

private theorem sigma_sum_apply [Countable T] {σ : T → S} (hσ : Injective σ)
    (μ : ∀ s, Measure (Φ s)) {A : Set (Sigma Φ)} (hA : MeasurableSet A)
    (cov : ∀ x ∈ A, ∃ t y, x = ⟨σ t, y⟩) :
    Measure.sum (fun s => (μ s).map (Sigma.mk s)) A =
      ∑' t, μ (σ t) (Sigma.mk (σ t) ⁻¹' A) := by
  rw [Measure.sum_apply _ hA]
  simp only [Measure.map_apply (measurable_sigma_inj _) hA]
  refine (hσ.tsum_eq (f := fun s => μ s (Sigma.mk s ⁻¹' A)) fun s hs => ?_).symm
  by_contra h
  apply hs
  have h0 : (Sigma.mk s ⁻¹' A : Set (Φ s)) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨t, z, hz⟩ := cov _ hy
    exact h ⟨t, (Sigma.mk.inj_iff.mp hz).1.symm⟩
  simp [h0]

/-- The transport of two covered subsets of disjoint unions. -/
theorem sigma_transport [Countable T] {σ : T → S} {σ' : T → S'}
    (hσ : Injective σ) (hσ' : Injective σ')
    (μ : ∀ s, Measure (Φ s)) (μ' : ∀ s, Measure (Φ' s))
    {R : Set (Sigma Φ)} {R' : Set (Sigma Φ')} (hR : MeasurableSet R) (hR' : MeasurableSet R')
    (e : ∀ t, Φ (σ t) ≃ᵐ Φ' (σ' t))
    (he : ∀ t, MeasurePreserving (e t) (μ (σ t)) (μ' (σ' t)))
    (cov : ∀ x ∈ R, ∃ t y, x = ⟨σ t, y⟩) (cov' : ∀ x ∈ R', ∃ t y, x = ⟨σ' t, y⟩)
    (hmem : ∀ t y, (⟨σ t, y⟩ : Sigma Φ) ∈ R ↔ (⟨σ' t, e t y⟩ : Sigma Φ') ∈ R') :
    ∃ f : R ≃ᵐ R',
      MeasurePreserving f
        (Measure.comap Subtype.val (Measure.sum fun s => (μ s).map (Sigma.mk s)))
        (Measure.comap Subtype.val (Measure.sum fun s => (μ' s).map (Sigma.mk s))) ∧
      ∀ t y (h : (⟨σ t, y⟩ : Sigma Φ) ∈ R), (f ⟨_, h⟩).val = ⟨σ' t, e t y⟩ := by
  have back : ∀ t y, (⟨σ' t, y⟩ : Sigma Φ') ∈ R' → (⟨σ t, (e t).symm y⟩ : Sigma Φ) ∈ R := by
    intro t y h
    rw [hmem, MeasurableEquiv.apply_symm_apply]
    exact h
  obtain ⟨f, hf⟩ := sigma_exists_map hσ R R' (fun t => e t) cov fun t y => (hmem t y).1
  obtain ⟨g, hg⟩ := sigma_exists_map hσ' R' R (fun t => (e t).symm) cov' back
  have gf : ∀ x, g (f x) = x := by
    rintro ⟨x, hx⟩
    obtain ⟨t, y, rfl⟩ := cov x hx
    have h1 : f ⟨_, hx⟩ = ⟨⟨σ' t, e t y⟩, (hmem t y).1 hx⟩ := Subtype.ext (hf t y hx)
    apply Subtype.ext
    rw [h1, hg t (e t y) ((hmem t y).1 hx), MeasurableEquiv.symm_apply_apply]
  have fg : ∀ x, f (g x) = x := by
    rintro ⟨x, hx⟩
    obtain ⟨t, y, rfl⟩ := cov' x hx
    have h1 : g ⟨_, hx⟩ = ⟨⟨σ t, (e t).symm y⟩, back t y hx⟩ := Subtype.ext (hg t y hx)
    apply Subtype.ext
    rw [h1, hf t ((e t).symm y) (back t y hx), MeasurableEquiv.apply_symm_apply]
  have mf : Measurable f := sigma_measurable_map hR e cov f hf
  have mg : Measurable g := sigma_measurable_map hR' (fun t => (e t).symm) cov' g hg
  refine ⟨⟨⟨f, g, gf, fg⟩, mf, mg⟩, ⟨mf, ?_⟩, hf⟩
  refine Measure.ext fun B hB => ?_
  change Measure.map f _ B = _
  rw [Measure.map_apply mf hB, comap_subtype_coe_apply hR,
    comap_subtype_coe_apply hR',
    sigma_sum_apply hσ μ (hR.subtype_image (mf hB)) (by
      rintro x ⟨z, -, rfl⟩
      exact cov _ z.2),
    sigma_sum_apply hσ' μ' (hR'.subtype_image hB) (by
      rintro x ⟨z, -, rfl⟩
      exact cov' _ z.2)]
  refine tsum_congr fun t => ?_
  have h : (Sigma.mk (σ t) ⁻¹' (Subtype.val '' (f ⁻¹' B)) : Set (Φ (σ t))) =
      e t ⁻¹' (Sigma.mk (σ' t) ⁻¹' (Subtype.val '' B)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨⟨z, hz⟩, hb, rfl : z = _⟩
      exact ⟨f ⟨_, hz⟩, hb, hf t y hz⟩
    · rintro ⟨z, hb, hz⟩
      have hy : (⟨σ t, y⟩ : Sigma Φ) ∈ R := (hmem t y).2 (hz ▸ z.2)
      have h1 : f ⟨_, hy⟩ = z := Subtype.ext ((hf t y hy).trans hz.symm)
      exact ⟨⟨_, hy⟩, h1.symm ▸ hb, rfl⟩
  rw [h]
  exact (he t).measure_preimage_equiv _

end SigmaModel.HistoryRetainedMatch
