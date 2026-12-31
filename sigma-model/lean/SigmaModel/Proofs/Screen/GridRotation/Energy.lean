module

public import SigmaModel.Defs.Screen.Profiles
public import SigmaModel.Proofs.Tools.SphereBasics.PairPotential
import Mathlib.Tactic.Ring

/-!
The energy decomposition for differentiating the grid marginal at L6096.
The private algebraic steps are from this repository's
`Bg/Laws/Tower/ExteriorField.lean` and `Bg/Forms/Laws/LawInstances.lean`.
-/

public section

namespace SigmaModel.ScreenGridRotation

open Bg FormCalc

private theorem spin_square {n : ℕ} (β : ℝ) (a b : Sph n) :
    β / 2 * ‖(a : Amb n) - (b : Amb n)‖ ^ 2 = β - β * inner ℝ (a : Amb n) (b : Amb n) := by
  have ha : ‖(a : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
  have hb : ‖(b : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.mp b.property
  rw [norm_sub_sq_real, ha, hb]
  ring

private theorem sum_bondsMeeting {t w : ℕ} (Q : Finset (Site t w)) (i : Fin 2)
    (f : Site t w → ℝ) :
    ∑ x ∈ bondsMeeting Q i, f x =
      (∑ x : Q, f x) + ∑ x : Q, if (x : Site t w) - step t w i ∈ Q then 0
        else f (x - step t w i) := by
  classical
  let d := step t w i
  let s := Q.filter (fun x => x - d ∉ Q)
  have hs : bondsMeeting Q i = Q ∪ s.image (fun x => x - d) := by
    ext x
    simp only [bondsMeeting, Finset.mem_union, Finset.mem_image, Finset.mem_filter, s, d]
    constructor
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact Or.inl hx
      · by_cases h : y - step t w i ∈ Q
        · exact Or.inl h
        · exact Or.inr ⟨y, ⟨hy, h⟩, rfl⟩
    · rintro (hx | ⟨y, ⟨hy, _⟩, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨y, hy, rfl⟩
  have hd : Disjoint Q (s.image (fun x => x - d)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hy).2 hx
  have hinj : Set.InjOn (fun x : Site t w => x - d) s :=
    fun x _ y _ h => sub_left_injective h
  rw [hs, Finset.sum_union hd, Finset.sum_image hinj]
  rw [Finset.sum_filter, ← Finset.sum_coe_sort Q f,
    ← Finset.sum_coe_sort Q (fun x => if x - d ∉ Q then f (x - d) else 0)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if (x : Site t w) - d ∉ Q then f (x - d) else 0) =
    if (x : Site t w) - d ∈ Q then 0 else f (x - d)
  by_cases hx : (x : Site t w) - d ∈ Q <;> simp [hx]

private noncomputable def crossingConstant {t w : ℕ} (β : ℝ) (Q : Finset (Site t w)) : ℝ :=
  ∑ i : Fin 2, ∑ x : Q,
    ((if (x : Site t w) + step t w i ∈ Q then 0 else β) +
     (if (x : Site t w) - step t w i ∈ Q then 0 else β))

private noncomputable def interiorEnergy {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w))
    (q : Config Q n) : ℝ :=
  ∑ i : Fin 2, ∑ x : Q, if h : (x : Site t w) + step t w i ∈ Q then
    β / 2 * ‖(q x : Amb n) - (q ⟨(x : Site t w) + step t w i, h⟩ : Amb n)‖ ^ 2 else 0

private theorem energy_exterior_field {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w))
    (q : Config Q n) (η : Config (Site t w) n) :
    energyOn β Q (glue Q q η) = interiorEnergy β Q q + crossingConstant β Q -
      β * ∑ x : Q, inner ℝ (q x : Amb n) (exteriorField Q η x) := by
  unfold energyOn interiorEnergy crossingConstant exteriorField
  simp only [sum_bondsMeeting, ← Finset.sum_add_distrib,
    inner_sum, inner_add_right]
  rw [Finset.sum_comm (s := Finset.univ (α := Q))]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  have hx := x.property
  have hm : (x : Site t w) - step t w i + step t w i = x := sub_add_cancel _ _
  by_cases h₁ : (x : Site t w) + step t w i ∈ Q <;>
    by_cases h₂ : (x : Site t w) - step t w i ∈ Q <;>
    simp [bondEnergy, glue, hx, h₁, h₂, hm, spin_square, real_inner_comm] <;> ring

private theorem half_bondCount_sum {κ : Type} [Fintype κ] {t w : ℕ}
    (s : κ → Site t w) (f : κ → κ → ℝ) (hf : ∀ x y, f x y = f y x) :
    (∑ x, ∑ y, bondCount s x y * f x y) / 2 =
      ∑ i : Fin 2, ∑ x, ∑ y, if s y = s x + step t w i then f x y else 0 := by
  classical
  have reverse_sum (i : Fin 2) :
      (∑ x, ∑ y, if s x = s y + step t w i then f x y else 0) =
        ∑ x, ∑ y, if s y = s x + step t w i then f x y else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hf y x]
  simp only [bondCount, Finset.sum_mul, add_mul, ite_mul, one_mul, zero_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := κ)) (t := Finset.univ (α := Fin 2))]
  simp only [Finset.sum_add_distrib]
  have h :
      (∑ i : Fin 2, ∑ x, ∑ y, if s x = s y + step t w i then f x y else 0) =
        ∑ i : Fin 2, ∑ x, ∑ y, if s y = s x + step t w i then f x y else 0 :=
    Finset.sum_congr rfl fun i _ => reverse_sum i
  rw [h]
  ring

private noncomputable def bondConstant {κ : Type} [Fintype κ] {t w : ℕ}
    (β : ℝ) (s : κ → Site t w) : ℝ := by
  classical
  exact ∑ i : Fin 2, ∑ x, ∑ y, if s y = s x + step t w i then β else 0

private theorem bond_square_sum {κ : Type} [Fintype κ] {n t w : ℕ}
    (β : ℝ) (s : κ → Site t w) (g : κ → Amb n) (q : Config κ n) :
    (∑ i : Fin 2, ∑ x, ∑ y, if s y = s x + step t w i then
      β / 2 * ‖(q x : Amb n) - (q y : Amb n)‖ ^ 2 else 0) -
        β * (∑ x, inner ℝ (g x) (q x : Amb n)) =
      pairPotential β (bondCount s) g (ambient q) + bondConstant β s := by
  classical
  have spin_norm (x : κ) : ‖(q x : Amb n)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (q x).property
  have split (i : Fin 2) (x y : κ) :
      (if s y = s x + step t w i then β / 2 * ‖(q x : Amb n) - (q y : Amb n)‖ ^ 2
        else 0) =
      (if s y = s x + step t w i then β else 0) -
        β * (if s y = s x + step t w i then inner ℝ (q x : Amb n) (q y : Amb n) else 0) := by
    by_cases h : s y = s x + step t w i
    · simp only [h, ite_true, norm_sub_sq_real, spin_norm]
      ring
    · simp [h]
  unfold pairPotential bondConstant
  rw [half_bondCount_sum s _ (fun x y => real_inner_comm (ambient q y) (ambient q x))]
  simp_rw [split, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [ambient]
  ring

private theorem conditional_energy {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) (q : Config Q n) :
    (∑ i : Fin 2, ∑ x : Q, if h : (x : Site t w) + step t w i ∈ Q then
      β / 2 * ‖(q x : Amb n) - (q ⟨(x : Site t w) + step t w i, h⟩ : Amb n)‖ ^ 2
      else 0) - β * (∑ x : Q, inner ℝ (q x : Amb n) (exteriorField Q η x)) =
      pairPotential β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η) (ambient q) +
        bondConstant β (Subtype.val : Q → Site t w) := by
  have interior_sum (i : Fin 2) (x : Q) :
      (∑ y : Q, if (y : Site t w) = (x : Site t w) + step t w i then
        β / 2 * ‖(q x : Amb n) - (q y : Amb n)‖ ^ 2 else 0) =
      if h : (x : Site t w) + step t w i ∈ Q then
        β / 2 * ‖(q x : Amb n) - (q ⟨(x : Site t w) + step t w i, h⟩ : Amb n)‖ ^ 2
      else 0 := by
    by_cases h : (x : Site t w) + step t w i ∈ Q
    · rw [dite_eq_left h, Finset.sum_eq_single (⟨_, h⟩ : Q)]
      · simp
      · intro y _ hy
        have hne : (y : Site t w) ≠ (x : Site t w) + step t w i :=
          fun he => hy (Subtype.ext he)
        simp [hne]
      · simp
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : (y : Site t w) ≠ (x : Site t w) + step t w i :=
        fun he => h (he ▸ y.property)
      simp [hne]
  simpa only [interior_sum, real_inner_comm] using
    bond_square_sum β (Subtype.val : Q → Site t w) (exteriorField Q η) q

/-- The energy of any glued configuration differs from its pair potential by a constant. -/
theorem energyOn_pairPotential {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w)) :
    ∃ c : ℝ, ∀ (η : Config (Site t w) n) (q : Config Q n),
      energyOn β Q (glue Q q η) =
        pairPotential β (bondCount (Subtype.val : Q → Site t w))
          (exteriorField Q η) (ambient q) + c := by
  refine ⟨bondConstant β (Subtype.val : Q → Site t w) + crossingConstant β Q, ?_⟩
  intro η q
  rw [energy_exterior_field]
  have h := conditional_energy β Q η q
  change interiorEnergy β Q q - _ = _ at h
  linarith

/-- Bonds outside the resampled set contribute a constant to a larger box energy. -/
theorem energyOn_difference {n t w : ℕ} (β : ℝ) {Y X : Finset (Site t w)}
    (hYX : Y ⊆ X) (η : Config (Site t w) n) :
    ∃ c : ℝ, ∀ q : Config Y n,
      energyOn β X (glue Y q η) = energyOn β Y (glue Y q η) + c := by
  classical
  have hb (i : Fin 2) : bondsMeeting Y i ⊆ bondsMeeting X i := by
    unfold bondsMeeting
    exact Finset.union_subset_union hYX (Finset.image_mono _ hYX)
  refine ⟨∑ i : Fin 2, ∑ x ∈ bondsMeeting X i \ bondsMeeting Y i,
    bondEnergy β η x i, ?_⟩
  intro q
  unfold energyOn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sdiff (hb i) (f := fun x => bondEnergy β (glue Y q η) x i)]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have hn := (Finset.mem_sdiff.mp hx).2
  have h₁ : x ∉ Y := fun h => hn (Finset.mem_union_left _ h)
  have h₂ : x + step t w i ∉ Y := fun h =>
    hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, by simp⟩))
  simp [bondEnergy, glue_of_notMem _ _ h₁, glue_of_notMem _ _ h₂]

end SigmaModel.ScreenGridRotation
