module

public import SigmaModel.Statements.Bg.Polymer.CoverRegroup

/-!
# Regrouping covers by key

Proves `CoverRegroup.Stmt` for L1082–L1091, L1483–L1499 and L1714–L1719
of the paper.
-/

public section

namespace SigmaModel.Bg

open scoped BigOperators Classical

variable {ι K R : Type*} [Fintype ι] [DecidableEq K] [CommSemiring R]

private theorem sum_injective_selections (key : ι → K) (k : ι → R) (Δ : Finset K) :
    ∏ κ ∈ Δ, ∑ α with key α = κ, k α =
      ∑ Γ ∈ (Finset.univ : Finset (Finset ι)).filter (fun Γ : Finset ι =>
          Set.InjOn key (Γ : Set ι) ∧ Γ.image key = Δ), ∏ α ∈ Γ, k α := by
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun p _ => Δ.attach.image fun x => p x.1 x.2) ?_ ?_ ?_ ?_
  · intro p hp
    have hk (x : Δ) : key (p x.1 x.2) = x.1 :=
      (Finset.mem_filter.mp (Finset.mem_pi.mp hp x.1 x.2)).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro a ha b hb hab
      simp only [Finset.coe_image, Set.mem_image] at ha hb
      obtain ⟨x, -, rfl⟩ := ha
      obtain ⟨y, -, rfl⟩ := hb
      rw [hk, hk] at hab
      rw [Subtype.ext hab]
    · ext κ
      simp only [Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨a, ⟨x, rfl⟩, rfl⟩
        rw [hk]
        exact x.2
      · intro h
        exact ⟨_, ⟨⟨κ, h⟩, rfl⟩, hk ⟨κ, h⟩⟩
  · intro p hp p' hp' h
    have hk (x : Δ) : key (p x.1 x.2) = x.1 :=
      (Finset.mem_filter.mp (Finset.mem_pi.mp hp x.1 x.2)).2
    have hk' (x : Δ) : key (p' x.1 x.2) = x.1 :=
      (Finset.mem_filter.mp (Finset.mem_pi.mp hp' x.1 x.2)).2
    funext κ hκ
    have hm : p κ hκ ∈ Δ.attach.image fun x => p' x.1 x.2 := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨⟨κ, hκ⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hm
    have hyk : y.1 = κ := by rw [← hk' y, hy]; exact hk ⟨κ, hκ⟩
    obtain ⟨y, hy'⟩ := y
    subst hyk
    exact hy.symm
  · intro Γ hΓ
    obtain ⟨hinj, him⟩ := (Finset.mem_filter.mp hΓ).2
    have hex (κ : K) (hκ : κ ∈ Δ) : ∃ α ∈ Γ, key α = κ := Finset.mem_image.mp (him ▸ hκ)
    refine ⟨fun κ hκ => (hex κ hκ).choose, ?_, ?_⟩
    · exact Finset.mem_pi.mpr fun κ hκ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex κ hκ).choose_spec.2⟩
    · ext α
      simp only [Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        exact (hex x.1 x.2).choose_spec.1
      · intro h
        have hκ : key α ∈ Δ := him ▸ Finset.mem_image_of_mem key h
        exact ⟨⟨key α, hκ⟩, hinj (hex _ hκ).choose_spec.1 h (hex _ hκ).choose_spec.2⟩
  · intro p hp
    have hk (x : Δ) : key (p x.1 x.2) = x.1 :=
      (Finset.mem_filter.mp (Finset.mem_pi.mp hp x.1 x.2)).2
    rw [Finset.prod_image]
    intro x _ y _ hxy
    simp only at hxy
    exact Subtype.ext (by rw [← hk x, hxy, hk])

theorem CoverRegroup.proof : CoverRegroup.Stmt := by
  intro ι K R _ _ _ _ key k good
  simp_rw [sum_injective_selections]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun Γ : Finset ι =>
    Set.InjOn key (Γ : Set ι) ∧ good (Γ.image key))
    (t := Finset.univ.filter good) (g := fun Γ => Γ.image key)
    (fun Γ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩)]
  refine Finset.sum_congr rfl fun Δ hΔ => Finset.sum_congr ?_ fun _ _ => rfl
  have hg := (Finset.mem_filter.mp hΔ).2
  ext Γ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hinj, _⟩, himage⟩
    exact ⟨hinj, himage⟩
  · rintro ⟨hinj, himage⟩
    exact ⟨⟨hinj, himage ▸ hg⟩, himage⟩

end SigmaModel.Bg
