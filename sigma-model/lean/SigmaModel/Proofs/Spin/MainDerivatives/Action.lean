module

public import SigmaModel.Statements.Spin.Action
import SigmaModel.Proofs.Spin.MainDerivatives.Kinetic
import SigmaModel.Proofs.Spin.Rough.Poly

/-!
# Derivatives of the explicit local action

`SpinActionMainDerivatives` proves the explicit-action part of L3259–L3260 and L3282.
-/

public section

namespace SigmaModel

open LocNear SpinRough SpinMainDerivatives

private theorem fold_main {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) (b σ : ℝ) (κ : Lattice → ℝ) (q : Config G n) :
    spinActionFold T (spinActionMain K i σ b κ) q =
      cutEnergy T b σ κ q + truncatedPoly T K i b σ q := by
  classical
  unfold spinActionFold spinActionMain cutEnergy truncatedPoly polynomialPart polygonOrder
  simp only [Finset.sum_add_distrib, polyLength,
    show ∀ x : Site 0 0, euclNorm (toLattice x) = √(sqNorm x) from fun _ => rfl,
    map_add, T.proj_lift]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset G)) (t := polyOrders)]
  simp only [← Finset.mul_sum]
  rw [show T.extend q = (fun y => q (T.proj (toLattice y))) from rfl]

theorem SpinActionMainDerivatives.proof : SpinActionMainDerivatives.Stmt := by
  classical
  intro n r F σpoly A hA
  let k := r + 1
  have hk : 1 ≤ k := by omega
  by_cases hrates : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2
  · obtain ⟨Ckin, hCkin, hkin⟩ := kinetic_word_bound k hk
    obtain ⟨Cpoly, c, hCpoly, _, hpoly⟩ := poly_word_control n k hk σpoly hrates
    refine ⟨1, Ckin * max 0 F.upper + Cpoly * A, by positivity, ?_⟩
    intro b σ hb hσ _ K i κ hκ ha G _ _ T _ w q hw hl
    let S := (w.map Prod.fst).toFinset
    have hS : ∀ a ∈ w, a.1 ∈ S := fun a ha =>
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
    have hSc : S.card ≤ k := by simpa [S, hl] using List.toFinset_card_le (w.map Prod.fst)
    obtain ⟨hks, hkb⟩ := hkin T hκ hb hσ q w hw hl
    obtain ⟨hps, hpb⟩ := hpoly T (K.poly i) A ha b hb K.sym (fun _ _ d => polyLength d ≤ σ ^ 5)
      0 le_rfl (fun _ _ _ d _ => by unfold polyLength; positivity) S q w hl hw hS hSc
    have he : spinActionFold T (spinActionMain K i σ b κ) = fun p : Config G n =>
        cutEnergy T b σ κ p + truncatedPoly T K i b σ p := funext (fold_main T K i b σ κ)
    rw [he, word_add w q (cutEnergy T b σ κ) (truncatedPoly T K i b σ)
      hks.contDiffAt hps.contDiffAt, pow_one, add_mul]
    have hpb' : |locWordDeriv w (truncatedPoly T K i b σ) q| ≤ Cpoly * A * b := by
      simpa [truncatedPoly] using hpb
    have hkb' : |locWordDeriv w (cutEnergy T b σ κ) q| ≤ Ckin * max 0 F.upper * b :=
      hkb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hCkin.le) (zero_le_one.trans hb))
    exact (abs_add_le _ _).trans (add_le_add hkb' hpb')
  · refine ⟨1, 1, by norm_num, ?_⟩
    intro b σ hb hσ hσb K i κ hκ ha
    exact False.elim (hrates fun p hp => (ha p hp).1)

end SigmaModel
