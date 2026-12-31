module

public import SigmaModel.Statements.Lift.Chart
import SigmaModel.Proofs.Spin.Smoothing.Kernel

/-!
# Folded kinetic action for the flat score

The compensated kernel of L3870–L3877 and L3890 has exactly zero row sum on the
auxiliary torus, and its matrix action equals the sum over lifted displacements.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

variable {G : Type} [AddCommGroup G] [Fintype G]

private theorem actionKernel_support (σ : ℝ) (hσ : 0 ≤ σ) (κ : Lattice → ℝ) :
    Function.support (spinActionKernel σ κ) ⊆ spinActionSites σ := by
  intro z hz
  by_contra h
  have h0 : z ≠ 0 := by
    intro he
    subst z
    apply h
    simp [spinActionSites, spinWindow, euclNorm]
    positivity
  change z ∉ spinActionSites σ at h
  exact hz (by simp [spinActionKernel, h0, h])

omit [Fintype G] in
open Classical in
private theorem folded_displacements (T : Periods G) {κ : Lattice → ℝ} {S : Finset Lattice}
    (hS : Function.support κ ⊆ S) (x y : G) :
    foldKernel T.lift T.proj (convKer κ) x y =
      ∑ z ∈ S, if x + T.proj z = y then κ z else 0 := by
  classical
  let A : Set Lattice := {u | T.proj u = y}
  let e : Lattice ≃ Lattice := Equiv.addLeft (T.lift x)
  change ∑' u : A, convKer κ (T.lift x) u = _
  rw [tsum_subtype, ← e.tsum_eq]
  have h (z : Lattice) :
      A.indicator (convKer κ (T.lift x)) (e z) =
        if x + T.proj z = y then κ z else 0 := by
    have hz : e z ∈ A ↔ x + T.proj z = y := by
      simp [e, A, map_add, T.proj_lift]
    have hc : convKer κ (T.lift x) (e z) = κ z := by
      simp [e, convKer, add_comm (T.lift x)]
    simp only [Set.indicator, hz, hc]
  simp only [h]
  refine tsum_eq_sum fun z hz => ?_
  have hz' : κ z = 0 := Function.notMem_support.mp (fun hn => hz (hS hn))
  simp [hz']

theorem fold_actionKernel_apply (T : Periods G) (σ : ℝ) (hσ : 0 ≤ σ) (κ : Lattice → ℝ)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : G → E) (x : G) :
    (∑ y, foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)) x y • f y) =
      ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z • f (x + T.proj z) := by
  classical
  simp only [folded_displacements T (actionKernel_support σ hσ κ), Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem fold_actionKernel_zero_row (T : Periods G) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {σ : ℝ} (hσ : 1 ≤ σ) (x : G) :
    ∑ y, foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)) x y = 0 := by
  have h := fold_actionKernel_apply T σ (zero_le_one.trans hσ) κ (fun _ => (1 : ℝ)) x
  simp only [smul_eq_mul, mul_one] at h
  obtain ⟨c, C, _, _, hspec⟩ := SpinActionKernelSpec.proof F
  have hsum : (∑' z, spinActionKernel σ κ z) = ∑ z ∈ spinActionSites σ,
      spinActionKernel σ κ z :=
    tsum_eq_sum fun z hz => Function.notMem_support.mp
      (fun hn => hz (actionKernel_support σ (zero_le_one.trans hσ) κ hn))
  rw [h, ← hsum]
  exact (hspec κ hκ σ hσ).2.1.tsum_eq

theorem folded_kinetic_action {n : ℕ} (T : Periods G) (κ : Lattice → ℝ) (b σ : ℝ)
    (hσ : 0 ≤ σ) (q : Config G n) :
    spinActionFold T (fun x p => b / 2 * ∑ z ∈ spinActionSites σ,
      spinActionKernel σ κ z * inner ℝ (p x : Amb n) (p (x + z))) q =
    (b / 2) * ∑ x, ∑ y, foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)) x y *
      inner ℝ (q x : Amb n) (q y) := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_add, T.proj_lift]
  congr 1
  exact (fold_actionKernel_apply T σ hσ κ (fun y => inner ℝ (q x : Amb n) (q y)) x).symm

end SigmaModel.LiftFlatScore
