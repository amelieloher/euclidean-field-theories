module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The rows of the interaction outside a finite set

Paper `paper/phi44eps.tex`, lines 985–988 and 1043–1053. For `u ∈ Λ` the number `excess J Λ u` is `∑_{z ∉ Λ} J(u-z)`, and for `u ∉ Λ` it is `∑_{z ≠ 0} J(z)`. It bounds the row sums of the
difference between the couplings of a larger volume and those in `Λ` alone. It does not contain the diagonal, so it does not depend on the mass.

* `excess_nonneg`, `excess_le`, `tendsto_excess`: it is in `[0, ∑_{z ≠ 0} J(z)]` and tends to `0` as `Λ ↑ ℤ³`.
* `excess_cut`: the mass drops out. `eventually_excess_le`: convergent kernels.
* `exitWeight_eq`: `ρ_Λ(1) = ∑_{u ∈ Λ} E_Λ[φ(0)φ(u)] excess(u)`.
* `sum_box_row_le`, `sum_box_row_le'`, `sum_torus_row`, `sum_torus_row_le`: the rows in a larger finite set and on a torus.
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Limits

/-- `∑_{z ∉ Λ} J(u-z)` for `u ∈ Λ`, and `∑_{z ≠ 0} J(z)` for `u ∉ Λ`. -/
@[expose] noncomputable def excess (J : Site → ℝ) (Λ : Finset Site) (u : Site) : ℝ :=
  open Classical in if u ∈ Λ then ∑' z, J z - ∑ z ∈ Λ, J (u - z) else ∑' z, J z - J 0

variable {J : Site → ℝ} {Λ : Finset Site} {u : Site}

theorem excess_of_mem (hu : u ∈ Λ) : excess J Λ u = ∑' z, J z - ∑ z ∈ Λ, J (u - z) := by simp only [excess, hu, ite_true]

theorem excess_of_notMem (hu : u ∉ Λ) : excess J Λ u = ∑' z, J z - J 0 := by simp only [excess, hu, ite_false]

theorem hasSum_row (hJ : Summable J) (u : Site) : HasSum (fun z => J (u - z)) (∑' z, J z) :=
  (Equiv.subLeft u).hasSum_iff.2 hJ.hasSum

/-- A finite part of a row that contains the diagonal, if necessary, is at most the whole row. -/
theorem sum_row_le (hJ : IsInteractionKernel J) (hu : u ∈ Λ) : ∑ z ∈ Λ, J (u - z) ≤ ∑' z, J z :=
  sum_le_hasSum Λ (fun _ hz => hJ.2.1 _ (sub_ne_zero.2 fun h => hz (h ▸ hu))) (hasSum_row hJ.2.2 u)

private theorem diag_le (hJ : IsInteractionKernel J) (hu : u ∈ Λ) : J 0 ≤ ∑ z ∈ Λ, J (u - z) := by
  classical
  rw [← add_sum_erase Λ _ hu, sub_self]
  exact le_add_of_nonneg_right (sum_nonneg fun z hz => hJ.2.1 _ (sub_ne_zero.2 (ne_of_mem_erase hz).symm))

theorem kappa_nonneg (hJ : IsInteractionKernel J) : 0 ≤ ∑' z, J z - J 0 := by
  have h := sum_row_le hJ (mem_singleton_self (0 : Site))
  rw [sum_singleton, sub_self] at h
  exact sub_nonneg.2 h

theorem excess_nonneg (hJ : IsInteractionKernel J) (Λ : Finset Site) (u : Site) : 0 ≤ excess J Λ u := by
  by_cases hu : u ∈ Λ
  · rw [excess_of_mem hu]
    exact sub_nonneg.2 (sum_row_le hJ hu)
  · rw [excess_of_notMem hu]
    exact kappa_nonneg hJ

theorem excess_le (hJ : IsInteractionKernel J) (Λ : Finset Site) (u : Site) : excess J Λ u ≤ ∑' z, J z - J 0 := by
  by_cases hu : u ∈ Λ
  · rw [excess_of_mem hu]
    exact sub_le_sub_left (diag_le hJ hu) _
  · rw [excess_of_notMem hu]

theorem tendsto_excess (hJ : Summable J) (u : Site) : Tendsto (fun Λ : Finset Site => excess J Λ u) atTop (𝓝 0) := by
  have h : Tendsto (fun Λ : Finset Site => ∑' z, J z - ∑ z ∈ Λ, J (u - z)) atTop (𝓝 (∑' z, J z - ∑' z, J z)) := (hasSum_row hJ u).const_sub _
  rw [sub_self] at h
  exact h.congr' ((eventually_ge_atTop {u}).mono fun Λ hΛ => (excess_of_mem (hΛ (mem_singleton_self u))).symm)

/-! ### The kernels `J_R` -/

theorem cutInteraction_add (ε lam : ℝ) (R : ℝ≥0∞) (z : Site) :
    cutInteraction ε lam R z = cutInteraction ε 0 R z - if z = 0 then lam else 0 := by
  simp only [cutInteraction, interactionKernel, ite_self]
  ring

theorem isInteractionKernel_cutInteraction {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) :
    IsInteractionKernel (cutInteraction ε lam R) := ((interactionIncreases ε hε lam).1 R hR).1

theorem tsum_cutInteraction {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) :
    ∑' z, cutInteraction ε lam R z = ∑' z, cutInteraction ε 0 R z - lam := by
  have h := (Interaction.summable_cutInteraction hε 0 hR).hasSum.sub (hasSum_ite_eq (0 : Site) lam)
  rw [← h.tsum_eq]
  exact tsum_congr fun z => cutInteraction_add ε lam R z

/-- The mass is on the diagonal only, so it drops out. -/
theorem excess_cut {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) (Λ : Finset Site) (u : Site) :
    excess (cutInteraction ε lam R) Λ u = excess (cutInteraction ε 0 R) Λ u := by
  classical
  by_cases hu : u ∈ Λ
  · rw [excess_of_mem hu, excess_of_mem hu, tsum_cutInteraction hε lam hR, sum_congr rfl fun z _ => cutInteraction_add ε lam R (u - z), sum_sub_distrib]
    simp only [sub_eq_zero, sum_ite_eq, hu, ite_true]
    ring
  · rw [excess_of_notMem hu, excess_of_notMem hu, tsum_cutInteraction hε lam hR, cutInteraction_add ε lam R 0]
    simp only [ite_true]
    ring

/-- Convergent kernels with convergent sums: the excess converges uniformly in `u`. -/
theorem eventually_excess_le {ι : Type*} {l : Filter ι} {Js : ι → Site → ℝ} (h1 : ∀ z, Tendsto (fun i => Js i z) l (𝓝 (J z)))
    (h2 : Tendsto (fun i => ∑' z, Js i z) l (𝓝 (∑' z, J z))) (Λ : Finset Site) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ u, excess (Js i) Λ u ≤ excess J Λ u + η := by
  have h3 (u : Site) : Tendsto (fun i => ∑' z, Js i z - ∑ z ∈ Λ, Js i (u - z)) l (𝓝 (∑' z, J z - ∑ z ∈ Λ, J (u - z))) :=
    h2.sub (tendsto_finsetSum _ fun z _ => h1 _)
  filter_upwards [(eventually_all_finset Λ).2 fun u _ => (h3 u).eventually_le_const (lt_add_of_pos_right _ hη),
    (h2.sub (h1 0)).eventually_le_const (lt_add_of_pos_right _ hη)] with i h4 h5 u
  by_cases hu : u ∈ Λ
  · rw [excess_of_mem hu, excess_of_mem hu]
    exact h4 u hu
  · rw [excess_of_notMem hu, excess_of_notMem hu]
    exact h5

theorem tendsto_excess_param {ι : Type*} {l : Filter ι} {Js : ι → Site → ℝ} (h1 : ∀ z, Tendsto (fun i => Js i z) l (𝓝 (J z)))
    (h2 : Tendsto (fun i => ∑' z, Js i z) l (𝓝 (∑' z, J z))) (Λ : Finset Site) (u : Site) :
    Tendsto (fun i => excess (Js i) Λ u) l (𝓝 (excess J Λ u)) := by
  by_cases hu : u ∈ Λ
  · simp only [excess_of_mem hu]
    exact h2.sub (tendsto_finsetSum _ fun z _ => h1 _)
  · simp only [excess_of_notMem hu]
    exact h2.sub (h1 0)

/-- `ρ_Λ(1)` in terms of the excess. -/
theorem exitWeight_eq (hJ : IsInteractionKernel J) (g : ℝ≥0∞) (b : ℝ) (Λ : Finset Site) :
    exitWeight g b J Λ (fun x => Real.exp (0 * siteNorm x)) =
      ∑ u ∈ Λ, ENNReal.ofReal (twoPoint (boxLaw g b J Λ 0) u) * ENNReal.ofReal (excess J Λ u) := by
  classical
  refine sum_congr rfl fun u hu => congrArg _ ?_
  have h1 : HasSum (fun z => if z ∈ Λ then J (u - z) else 0) (∑ z ∈ Λ, if z ∈ Λ then J (u - z) else 0) :=
    hasSum_sum_of_ne_finset_zero fun z hz => ite_eq_right hz
  rw [sum_congr rfl fun z hz => ite_eq_left hz] at h1
  have h2 := (hasSum_row hJ.2.2 u).sub h1
  have h0 (z : Site) : 0 ≤ J (u - z) - if z ∈ Λ then J (u - z) else 0 := by
    split_ifs with hz
    · simp
    · rw [sub_zero]
      exact hJ.2.1 _ (sub_ne_zero.2 fun h => hz (h ▸ hu))
  rw [excess_of_mem hu, ← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h0 h2.summable]
  refine tsum_congr fun z => ?_
  split_ifs <;> simp

/-! ### Rows in a larger volume -/

theorem sum_box_row_le (hJ : IsInteractionKernel J) {Λ' : Finset Site} (hΛ : Λ ⊆ Λ') (hu : u ∈ Λ) :
    ∑ z ∈ Λ', J (u - z) - ∑ z ∈ Λ, J (u - z) ≤ excess J Λ u := by
  rw [excess_of_mem hu]
  exact sub_le_sub_right (sum_row_le hJ (hΛ hu)) _

theorem sum_box_row_le' (hJ : IsInteractionKernel J) {Λ' : Finset Site} (hu : u ∈ Λ') (hu' : u ∉ Λ) :
    ∑ z ∈ Λ', J (u - z) - J (u - u) ≤ excess J Λ u := by
  rw [excess_of_notMem hu', sub_self]
  exact sub_le_sub_right (sum_row_le hJ hu) _

/-- The rows on a torus have the same sum as those on `ℤ³`. -/
theorem sum_torus_row (N : ℕ) [NeZero N] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) (x : TorusSite N) :
    ∑ y, torusCutInteraction N ε lam R x y = ∑' z, cutInteraction ε lam R z := by
  classical
  have h1 := hasSum_sum fun (y : TorusSite N) (_ : y ∈ univ) => Interaction.hasSum_torusCutInteraction N hε lam hR x y
  have h2 : (fun z : Site => ∑ y : TorusSite N, if torusProj N z = x - y then cutInteraction ε 0 R z else 0) = cutInteraction ε 0 R := by
    funext z
    have h3 (y : TorusSite N) : (torusProj N z = x - y) = (y = x - torusProj N z) := propext
      ⟨fun h => by rw [h, sub_sub_cancel], fun h => by rw [h, sub_sub_cancel]⟩
    simp only [h3, sum_ite_eq', mem_univ, ite_true]
  rw [h2, sum_add_distrib] at h1
  simp only [sum_ite_eq, mem_univ, ite_true] at h1
  rw [tsum_cutInteraction hε lam hR, h1.tsum_eq]
  ring

theorem sum_torus_row_le (N : ℕ) [NeZero N] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) (x : TorusSite N) :
    ∑ y, torusCutInteraction N ε lam R x y - torusCutInteraction N ε lam R x x ≤ ∑' z, cutInteraction ε lam R z - cutInteraction ε lam R 0 := by
  rw [sum_torus_row N hε lam hR]
  refine sub_le_sub_left ?_ _
  have h := le_hasSum (Interaction.hasSum_torusCutInteraction N hε lam hR x x) 0 fun z hz => by
    split_ifs
    · exact (Interaction.cutInteraction_pos hε 0 hR hz).le
    · exact le_rfl
  simp only [sub_self, FiniteSet.torusProj_zero, ite_true] at h
  rw [cutInteraction_add ε lam R 0]
  simp only [ite_true]
  linarith

end Phi44Eps.Proofs.Limits
