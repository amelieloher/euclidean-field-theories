module

public import Phi44Eps.Statements.S10.LatticeOperations
public import Phi44Eps.Proofs.S10.LatticeOperations.Pinned
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin

/-!
# The trees on the lattice

Paper `paper/phi44eps.tex`, lines 1856–1866: the points `z_i = w + v_i`, and the points `z_i = w + v_i` for `i ∈ B`, `z_i = w' + v_i` for `i ∉ B`, with independent displacements.
-/

noncomputable section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.LatticeOps

variable {m : ℕ}

/-! ### One centre -/

/-- The displacements against the configuration and the position of its centre. -/
private def starEquiv : (Fin (m + 1) → Site) ≃ PinnedFamily Site (m + 1) × Site where
  toFun y := (pinSite y, -y 0)
  invFun k := fun i => k.1.1 i - k.2
  left_inv y := by
    funext i
    simp only [pinSite_apply]
    abel
  right_inv := by
    rintro ⟨x, u⟩
    refine Prod.ext (pinSite_eq (-u) fun i => sub_eq_add_neg _ _) ?_
    simp only [pinned_zero]
    abel

private theorem sum_edgeShift (v : Fin (m + 1) → Space) : ∑ e, edgeShift {e} (v e) = v := by
  funext i
  simp [edgeShift, Finset.sum_apply]

public theorem star_operation (R : ℝ) (q : Fin (m + 1) → Site → ℝ) (hq : ∀ i, Summable fun x => |q i x|) :
    IsShapeWeight (starShape q) ∧ latticeMeasure R (starShape q) = (treeMeasure (fun i : Fin (m + 1) => {i}) fun i => siteMeasure R (q i)).map pinConfig := by
  obtain ⟨hs, h1⟩ := atoms_tree (fun i : Fin (m + 1) => {i}) hq (scaledSite R)
  change _ ∧ _ = (treeMeasure (fun i : Fin (m + 1) => {i}) fun i => atoms (q i) (scaledSite R)).map pinConfig
  rw [h1, atoms_map hs _ measurable_pinConfig]
  refine operation_eq R (fun x u => ∏ i, q i (x i - u)) (fun c => ⟨Equiv.addRight c, fun x u => ?_⟩) hs _ starEquiv (fun y => ?_) fun y => ?_
  · simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]
  · refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
    change y i = (pinSite y).1 i - -y 0
    rw [pinSite_apply]
    abel
  · rw [sum_edgeShift fun i => scaledSite R (y i)]
    exact pinConfig_scaled R y

/-! ### Two centres -/

/-- The points for the displacements `y`, where `y 0` is the displacement of the second centre. -/
private def pairPoints (B : Finset (Fin (m + 1))) (y : Fin (m + 1 + 1) → Site) : Fin (m + 1) → Site := fun i => y i.succ + if i ∈ B then 0 else y 0

/-- The displacements against the configuration and the positions of its two centres. -/
private def pairEquiv (B : Finset (Fin (m + 1))) : (Fin (m + 1 + 1) → Site) ≃ PinnedFamily Site (m + 1) × (Site × Site) where
  toFun y := (pinSite (pairPoints B y), (-pairPoints B y 0, y 0 - pairPoints B y 0))
  invFun k := Fin.cons (α := fun _ => Site) (k.2.2 - k.2.1) fun i => k.1.1 i - if i ∈ B then k.2.1 else k.2.2
  left_inv y := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]; abel
    · simp only [Fin.cons_succ, pinSite_apply]
      rw [pairPoints]
      split_ifs <;> abel
  right_inv := by
    rintro ⟨x, u, u'⟩
    have h (i : Fin (m + 1)) : pairPoints B (Fin.cons (α := fun _ => Site) (u' - u) fun i => x.1 i - if i ∈ B then u else u') i = x.1 i + -u := by
      simp only [pairPoints, Fin.cons_zero, Fin.cons_succ]
      split_ifs <;> abel
    refine Prod.ext (pinSite_eq (-u) h) (Prod.ext ?_ ?_)
    · simp only [h, pinned_zero]; abel
    · simp only [h, pinned_zero, Fin.cons_zero]; abel

public theorem pair_operation (R : ℝ) (B : Finset (Fin (m + 1))) (q₀ : Site → ℝ) (q : Fin (m + 1) → Site → ℝ) (hq₀ : Summable fun x => |q₀ x|)
    (hq : ∀ i, Summable fun x => |q i x|) :
    IsShapeWeight (pairShape B q₀ q) ∧
      latticeMeasure R (pairShape B q₀ q) =
        (treeMeasure (Fin.cons (α := fun _ => Finset (Fin (m + 1))) Bᶜ fun i => {i})
          (Fin.cons (α := fun _ => SignedMeasure Space) (siteMeasure R q₀) fun i => siteMeasure R (q i))).map pinConfig := by
  let Q : Fin (m + 1 + 1) → Site → ℝ := Fin.cons (α := fun _ => Site → ℝ) q₀ q
  have hQ : ∀ e, Summable fun x => |Q e x| := Fin.cases hq₀ hq
  have h0 : (Fin.cons (α := fun _ => SignedMeasure Space) (siteMeasure R q₀) fun i => siteMeasure R (q i)) = fun e => atoms (Q e) (scaledSite R) := by
    funext e
    refine Fin.cases rfl (fun i => rfl) e
  obtain ⟨hs, h1⟩ := atoms_tree (Fin.cons (α := fun _ => Finset (Fin (m + 1))) Bᶜ fun i => {i}) hQ (scaledSite R)
  rw [h0, h1, atoms_map hs _ measurable_pinConfig]
  refine operation_eq R (fun x (p : Site × Site) => q₀ (p.2 - p.1) * ∏ i, q i (x i - if i ∈ B then p.1 else p.2))
    (fun c => ⟨(Equiv.addRight c).prodCongr (Equiv.addRight c), fun x p => ?_⟩) hs _ (pairEquiv B) (fun y => ?_) fun y => ?_
  · simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_addRight, add_sub_add_right_eq_sub, ← ite_add]
  · rw [Fin.prod_univ_succ]
    change q₀ (y 0) * ∏ i : Fin (m + 1), q i (y i.succ) = q₀ (y 0 - pairPoints B y 0 - -pairPoints B y 0) *
      ∏ i, q i ((pinSite (pairPoints B y)).1 i - if i ∈ B then -pairPoints B y 0 else y 0 - pairPoints B y 0)
    congr 2
    · abel
    · funext i
      rw [pinSite_apply]
      congr 1
      nth_rw 1 [pairPoints]
      split_ifs <;> abel
  · refine Eq.trans (congrArg _ ?_) (pinConfig_scaled R (pairPoints B y))
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [sum_edgeShift fun i : Fin (m + 1) => scaledSite R (y i.succ)]
    funext i
    by_cases hi : i ∈ B <;> simp [edgeShift, pairPoints, hi, scaledSite_add, add_comm]

end Phi44Eps.Proofs.LatticeOps
