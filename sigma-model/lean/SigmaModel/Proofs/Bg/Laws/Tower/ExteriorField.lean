module

public import SigmaModel.Proofs.Bg.Laws.Tower.Density

/-!
# CondLawExteriorField
Separate interior and crossing bonds and cancel the constant part of
each crossing energy (L203–L209, L5729–L5735).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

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

theorem CondLawExteriorField.proof : CondLawExteriorField.Stmt := by
  intro n t w _ β Q η
  let c := ENNReal.ofReal (Real.exp (-crossingConstant β Q))
  have hc₀ : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hc₁ : c ≠ ∞ := ENNReal.ofReal_ne_top
  have h (q : Config Q n) :
      ENNReal.ofReal (Real.exp (-energyOn β Q (glue Q q η))) =
        c * ENNReal.ofReal (Real.exp (-interiorEnergy β Q q +
          β * ∑ x : Q, inner ℝ (q x : Amb n) (exteriorField Q η x))) := by
    rw [energy_exterior_field, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  unfold condLaw
  let f (q : Config Q n) := ENNReal.ofReal (Real.exp (-interiorEnergy β Q q +
    β * ∑ x : Q, inner ℝ (q x : Amb n) (exteriorField Q η x)))
  rw [show (fun q => ENNReal.ofReal (Real.exp (-energyOn β Q (glue Q q η)))) = c • f
    from funext h, withDensity_smul' _ _ hc₁, LawTower.normalize_smul _ hc₀ hc₁]
  rfl

end SigmaModel.Bg

