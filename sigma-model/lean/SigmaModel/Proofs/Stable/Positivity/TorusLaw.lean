module

public import SigmaModel.Statements.Stable.Positivity
public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# RotorTorusLaw

The oriented bonds of L200–L209 give the graph interaction of L6404.
The difference between the Gibbs exponents is constant because the spins have unit norm.

-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace SigmaModel

private theorem one_ne_zero_zmod {t : ℕ} (ht : 3 ≤ t) : (1 : ZMod t) ≠ 0 := by
  have h : ((1 : ℕ) : ZMod t) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (Nat.zero_lt_succ 0) hd
    omega
  simpa using h

private theorem step_ne_zero {t w : ℕ} (ht : 3 ≤ t) (hw : 3 ≤ w) (i : Fin 2) :
    step t w i ≠ 0 := by
  have h1t := one_ne_zero_zmod ht
  have h1w := one_ne_zero_zmod hw
  fin_cases i <;> simp [step, Prod.ext_iff, h1t, h1w]

private theorem torus_bond_injective {t w : ℕ} (ht : 3 ≤ t) :
    Function.Injective fun xi : Site t w × Fin 2 => (xi.1, xi.1 + step t w xi.2) := by
  have h1t := one_ne_zero_zmod ht
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hstep : step t w i = step t w j := add_left_cancel h
  fin_cases i <;> fin_cases j <;> simp_all [step, Prod.ext_iff]

private theorem torus_interaction_eq {n t w : ℕ} [NeZero t] [NeZero w] (ht : 3 ≤ t)
    (β : ℝ) (q : Config (Site t w) n) :
    (torusSpinGraph β t w).interaction q = ∑ x : Site t w, ∑ i : Fin 2,
      β * inner ℝ (q x : Amb n) (q (x + step t w i) : Amb n) := by
  rw [SpinGraph.interaction, torusSpinGraph]
  rw [Finset.sum_image (fun _ _ _ _ h => torus_bond_injective ht h),
    ← Finset.univ_product_univ, Finset.sum_product]

private theorem torus_interaction_eq_const_sub_energy {n t w : ℕ} [NeZero t] [NeZero w]
    (ht : 3 ≤ t) (β : ℝ) (q : Config (Site t w) n) :
    (torusSpinGraph β t w).interaction q =
      (∑ _i : Fin 2, ∑ _x : Site t w, β) - torusEnergy β q := by
  rw [torus_interaction_eq ht, Finset.sum_comm, torusEnergy, energyOn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bondsMeeting_univ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hq (y : Site t w) : ‖(q y : Amb n)‖ = 1 := by simp
  rw [bondEnergy, norm_sub_sq_real, hq, hq]
  ring

theorem RotorTorusLaw.proof : RotorTorusLaw.Stmt := by
  intro n _ t w _ _ ht hw β hβ
  constructor
  · intro e he
    simp only [torusSpinGraph, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨⟨x, i⟩, rfl⟩ := he
    exact ⟨by simpa using step_ne_zero ht hw i, hβ⟩
  · let c := ∑ _i : Fin 2, ∑ _x : Site t w, β
    have hE (q : Config (Site t w) n) :
        Real.exp ((torusSpinGraph β t w).interaction q) =
          Real.exp c * Real.exp (-torusEnergy β q) := by
      rw [← Real.exp_add, ← sub_eq_add_neg, torus_interaction_eq_const_sub_energy ht]
    let ρ (q : Config (Site t w) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
    have hρ : Measurable ρ :=
      ((continuous_energyOn β (Finset.univ : Finset (Site t w))).neg.rexp).measurable.ennreal_ofReal
    unfold SpinGraph.law torusLaw
    simp_rw [hE, ENNReal.ofReal_mul (Real.exp_pos c).le]
    change normalize ((productUnif (Site t w) n).withDensity
      (ENNReal.ofReal (Real.exp c) • ρ)) = _
    rw [withDensity_smul _ hρ, Bg.LawTower.normalize_smul _ (by simp [Real.exp_pos])
      ENNReal.ofReal_ne_top]

end SigmaModel
