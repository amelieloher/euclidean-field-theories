module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeLaws.Torus
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.Interaction.Monotone

/-!
# The interaction on a torus and the interaction in a box

Paper `paper/phi44eps.tex`, line 4637: "The interaction between `Q` and its complement sums to `o(|Q|)`". Let `J = J_R` on `ℤ³`, let `J^N` be the matrix on the torus of side `N`
and `2n + 1 ≤ N`. The matrix `decoupled N n J` on the torus has the entries of `J` between two sites of the box `[-n,n]³`, and otherwise only the diagonal entries `J(0)`.

* `decoupled_le`: its entries are at most those of `J^N`;
* `row_sub_le`: the rows of the difference have the sum `S - ∑_{y ∈ box n} J(x-y)` for `x` in the box, with `S = ∑ J`, since the rows of `J^N` have the sum `S`. So this is at most
  `S - ∑_{box m} J` for `x` in the box `[-(n-m),n-m]³`, and at most `S - J(0)` in general;
* `sum_sub_le`: the sum of all entries of the difference.
-/

public noncomputable section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.UniformField

/-- The interaction of `ℤ³` in the box `[-n,n]³`, without couplings to the other sites of the torus. -/
@[expose] def decoupled (N n : ℕ) (J : Site → ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  fun u v => if torusRep u ∈ box n ∧ torusRep v ∈ box n then J (torusRep u - torusRep v) else if u = v then J 0 else 0

theorem mem_box_iff {n : ℕ} {x : Site} : x ∈ box n ↔ ∀ k, |x k| ≤ n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- The box as a set of sites of the torus. -/
def boxEquiv (N n : ℕ) [NeZero N] (hn : 2 * n + 1 ≤ N) : {u : TorusSite N // torusRep u ∈ box n} ≃ box n where
  toFun u := ⟨torusRep u.1, u.2⟩
  invFun x := ⟨torusProj N x.1, by
    have h : torusRep (torusProj N x.1) = x.1 := FiniteSet.inTorusCube_of_mem_box hn x.2
    rw [h]
    exact x.2⟩
  left_inv u := Subtype.ext (torusProj_torusRep u.1)
  right_inv x := Subtype.ext (FiniteSet.inTorusCube_of_mem_box hn x.2)

theorem boxEquiv_apply (N n : ℕ) [NeZero N] (hn : 2 * n + 1 ≤ N) (u : {u : TorusSite N // torusRep u ∈ box n}) :
    (boxEquiv N n hn u : Site) = torusRep u.1 := by simp only [boxEquiv, Equiv.coe_fn_mk]

/-- The number of sites of the torus in the box. -/
theorem card_box_torus {N n : ℕ} [NeZero N] (hn : 2 * n + 1 ≤ N) : #{u : TorusSite N | torusRep u ∈ box n} = (2 * n + 1) ^ 3 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (boxEquiv N n hn), Fintype.card_coe, box, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

section Kernel

variable {N : ℕ} [NeZero N] {n : ℕ} {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R)

include hε hR

theorem isInteractionKernel_cutInteraction : IsInteractionKernel (cutInteraction ε lam R) := ((interactionIncreases ε hε lam).1 R hR).1

theorem isFerromagnetic_torusCutInteraction : IsFerromagnetic (torusCutInteraction N ε lam R) := ((interactionIncreases ε hε lam).2.2 N).1 R hR

/-- The diagonal entries on the torus are at least `J(0)`. -/
private theorem diagonal_le (u : TorusSite N) : cutInteraction ε lam R 0 ≤ torusCutInteraction N ε lam R u u := by
  have h := FreeLaws.cutInteraction_le_torus hε lam hR (Λ := {torusRep u}) (N := N) (fun x hx y hy _ => by simp_all) (mem_singleton_self _)
    (mem_singleton_self _)
  rwa [sub_self, torusProj_torusRep] at h

theorem decoupled_le (hn : 2 * n + 1 ≤ N) (u v : TorusSite N) :
    decoupled N n (cutInteraction ε lam R) u v ≤ torusCutInteraction N ε lam R u v := by
  unfold decoupled
  split_ifs with h h
  · have := FreeLaws.cutInteraction_le_torus hε lam hR (FiniteSet.embedsInTorus_of_cube fun x hx => FiniteSet.inTorusCube_of_mem_box hn hx) h.1 h.2
    rwa [torusProj_torusRep, torusProj_torusRep] at this
  · subst h
    exact diagonal_le hε lam hR u
  · exact (isFerromagnetic_torusCutInteraction hε lam hR).2 u v h

omit [NeZero N] in
theorem isFerromagnetic_decoupled : IsFerromagnetic (decoupled N n (cutInteraction ε lam R)) := by
  have hJ := isInteractionKernel_cutInteraction hε lam hR
  refine ⟨Matrix.IsSymm.ext fun u v => ?_, fun u v huv => ?_⟩
  · simp only [decoupled, and_comm (a := torusRep v ∈ box n), eq_comm (a := v)]
    rw [← hJ.1 (torusRep u - torusRep v), neg_sub]
  · simp only [decoupled, huv, ite_false]
    split_ifs
    · exact hJ.2.1 _ fun h => huv (FiniteSet.torusRep_injective (sub_eq_zero.1 h))
    · exact le_rfl

/-- The rows of the interaction on the torus have the same sum as on `ℤ³`. -/
theorem sum_torusCutInteraction (u : TorusSite N) : ∑ v, torusCutInteraction N ε lam R u v = ∑' x, cutInteraction ε lam R x := by
  have h1 := Periodisation.hasSum_of_fibres N (f := cutInteraction ε 0 R) (F := fun x => torusCutInteraction N ε lam R x 0 + if x = 0 then lam else 0)
    fun x => by simpa only [sub_zero] using Interaction.hasSum_torusCutInteraction N hε lam hR x 0
  have h2 : HasSum (cutInteraction ε 0 R) (∑' x, cutInteraction ε lam R x + lam) := by
    refine ((isInteractionKernel_cutInteraction hε lam hR).2.2.hasSum.add (hasSum_ite_eq (0 : Site) lam)).congr_fun fun x => ?_
    simp only [cutInteraction, interactionKernel, ite_self]
    ring
  have h3 := h1.unique h2
  rw [sum_add_distrib, sum_ite_eq' univ (0 : TorusSite N), ite_eq_left (mem_univ _)] at h3
  rw [← add_right_cancel h3, ← (Equiv.subLeft u).sum_comp fun x => torusCutInteraction N ε lam R x 0]
  refine sum_congr rfl fun v _ => ?_
  simp only [torusCutInteraction, torusMatrix, Equiv.subLeft_apply, sub_zero, sub_eq_zero]

/-- The rows of the difference. -/
private theorem row_sub_le (hn : 2 * n + 1 ≤ N) (u : TorusSite N) {m : ℕ} (hm : m = 0 ∨ m ≤ n ∧ torusRep u ∈ box (n - m)) :
    ∑ v, (torusCutInteraction N ε lam R u v - decoupled N n (cutInteraction ε lam R) u v) ≤
      ∑' x, cutInteraction ε lam R x - ∑ x ∈ box m, cutInteraction ε lam R x := by
  classical
  have hJ := isInteractionKernel_cutInteraction hε lam hR
  rw [sum_sub_distrib, sum_torusCutInteraction hε lam hR]
  refine sub_le_sub_left ?_ _
  have h00 : ∑ x ∈ box 0, cutInteraction ε lam R x = cutInteraction ε lam R 0 := by
    have : box 0 = {(0 : Site)} := by
      ext x
      simp only [mem_box_iff, mem_singleton, funext_iff, Nat.cast_zero, abs_nonpos_iff, Pi.zero_apply]
    rw [this, sum_singleton]
  by_cases hu : torusRep u ∈ box n
  · have h1 : ∑ v, decoupled N n (cutInteraction ε lam R) u v = ∑ y ∈ box n, cutInteraction ε lam R (torusRep u - y) := by
      rw [← sum_coe_sort (box n), ← (boxEquiv N n hn).sum_comp, ← Fintype.sum_subtype_add_sum_subtype fun v : TorusSite N => torusRep v ∈ box n]
      rw [add_eq_left.2]
      · exact sum_congr rfl fun v _ => by simp only [decoupled, hu, v.2, and_self, ite_true, boxEquiv_apply]
      · refine sum_eq_zero fun v _ => ?_
        have : u ≠ v.1 := fun h => v.2 (h ▸ hu)
        simp only [decoupled, v.2, and_false, this, ite_false]
    have h2 : ∑ y ∈ box n, cutInteraction ε lam R (torusRep u - y) = ∑ w ∈ (box n).image (torusRep u - ·), cutInteraction ε lam R w :=
      (sum_image fun x _ y _ h => sub_right_injective h).symm
    rw [h1, h2]
    refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ hw => hJ.2.1 w fun h0 => hw ?_
    · refine mem_image.2 ⟨torusRep u - w, mem_box_iff.2 fun k => ?_, sub_sub_cancel _ _⟩
      have hw' := mem_box_iff.1 hw k
      have h3 := abs_sub (torusRep u k) (w k)
      rcases hm with rfl | ⟨hmn, hm⟩
      · have := mem_box_iff.1 hu k
        simp only [Pi.sub_apply]
        omega
      · have := mem_box_iff.1 hm k
        simp only [Pi.sub_apply]
        omega
    · rw [h0]
      exact mem_box_iff.2 fun k => by simp
  · have hm0 : m = 0 := hm.resolve_right fun h => hu (mem_box_iff.2 fun k => (mem_box_iff.1 h.2 k).trans (by exact_mod_cast Nat.sub_le _ _))
    subst hm0
    rw [h00]
    simp only [decoupled, hu, false_and, ite_false, sum_ite_eq, mem_univ, ite_true]
    exact le_rfl

/-- The sum of all entries of the difference. -/
theorem sum_sub_le (hn : 2 * n + 1 ≤ N) {m : ℕ} (hm : m ≤ n) :
    ∑ u, ∑ v, |torusCutInteraction N ε lam R u v - decoupled N n (cutInteraction ε lam R) u v| ≤
      (N : ℝ) ^ 3 * (∑' x, cutInteraction ε lam R x - ∑ x ∈ box m, cutInteraction ε lam R x) +
        (∑' x, cutInteraction ε lam R x - ∑ x ∈ box 0, cutInteraction ε lam R x) * ((N : ℝ) ^ 3 - ((2 * (n - m) + 1 : ℕ) : ℝ) ^ 3) := by
  have hJ := isInteractionKernel_cutInteraction hε lam hR
  set τ : ℕ → ℝ := fun m => ∑' x, cutInteraction ε lam R x - ∑ x ∈ box m, cutInteraction ε lam R x with hτ
  have hτ0 (m : ℕ) : 0 ≤ τ m := sub_nonneg.2 (hJ.2.2.sum_le_tsum _ fun x hx => hJ.2.1 x fun h0 => hx (h0 ▸ mem_box_iff.2 fun k => by simp))
  have hrow (u : TorusSite N) : ∑ v, |torusCutInteraction N ε lam R u v - decoupled N n (cutInteraction ε lam R) u v| ≤
      τ m + (τ 0 - if torusRep u ∈ box (n - m) then τ 0 else 0) := by
    simp only [abs_of_nonneg (sub_nonneg.2 (decoupled_le hε lam hR hn _ _))]
    split_ifs with hu
    · rw [sub_self, add_zero]
      exact row_sub_le hε lam hR hn u (.inr ⟨hm, hu⟩)
    · rw [sub_zero]
      exact (row_sub_le hε lam hR hn u (.inl rfl)).trans (le_add_of_nonneg_left (hτ0 m))
  refine (sum_le_sum fun u _ => hrow u).trans (le_of_eq ?_)
  have hc : Fintype.card (TorusSite N) = N ^ 3 := by simp [ZMod.card]
  change _ = (N : ℝ) ^ 3 * τ m + τ 0 * ((N : ℝ) ^ 3 - ((2 * (n - m) + 1 : ℕ) : ℝ) ^ 3)
  clear_value τ
  rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, sum_const, sum_const, sum_const, card_univ, hc, card_box_torus (by omega)]
  simp only [nsmul_eq_mul, Nat.cast_pow]
  ring

end Kernel

end Phi44Eps.Proofs.UniformField
