module

public import Phi44Eps.Proofs.S7.Bounds.Pins
import Phi44Eps.Proofs.S7.Bounds.Operations
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Abel

/-!
# Sums over configurations with some points in a block

Paper `paper/phi44eps.tex`, lines 2683–2698. For a finite set `Q` of sites and a set `S` of labels let `cover Q S x` be the number of translations that bring the points `x_i`, `i ∈ S`, into `Q`. The sum
`∑_{x₁,…,x_m ∈ Q} ∑_{x_{m+1},…,x_4} V₂(x)` of the paper is the sum of `V₂(x) cover Q S x` over the configurations modulo translations, with `S = {1,…,m}`. Every set `S` is admitted, so that no symmetry of `V₂` is
needed.

* `pairing_jump_le`: a point that is not confined is moved at no cost, and a confined point is freed with the factor `|Q| sup q`.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.BlockSpin

open Present

variable {ι : Type} {Q : Finset Site} {S S' : Finset ι}

/-- The number of translations that bring the points with labels in `S` into `Q`. -/
@[expose] noncomputable def cover (Q : Finset Site) (S : Finset ι) (x : ι → Site) : ℝ≥0∞ := ∑' a : Site, ∏ i ∈ S, if x i + a ∈ Q then 1 else 0

/-- The sum of `w(x) cover Q S x` over the configurations modulo translations. -/
@[expose] noncomputable def pairing (w : (ι → Site) → ℝ) (Q : Finset Site) (S : Finset ι) (i₀ : ι) : ℝ≥0∞ := ∑' x : Pin i₀, ENNReal.ofReal (w x.1) * cover Q S x.1

theorem shift_cover : Shift (cover Q S) := fun x c => by
  rw [cover, cover, ← (Equiv.addLeft c).tsum_eq fun a => ∏ i ∈ S, if x i + a ∈ Q then (1 : ℝ≥0∞) else 0]
  exact tsum_congr fun a => prod_congr rfl fun i _ => by rw [Equiv.coe_addLeft, add_assoc]

theorem cover_anti (h : S' ⊆ S) (x : ι → Site) : cover Q S x ≤ cover Q S' x :=
  ENNReal.tsum_le_tsum fun a => prod_le_prod_of_subset_of_le_one h fun i _ _ => by split_ifs <;> simp

theorem tsum_indicator (y : Site) : ∑' a : Site, (if y + a ∈ Q then (1 : ℝ≥0∞) else 0) = #Q := by
  refine ((Equiv.addLeft y).tsum_eq fun a => if a ∈ Q then (1 : ℝ≥0∞) else 0).trans ?_
  rw [tsum_eq_sum (s := Q) fun a ha => ite_eq_right ha]
  simp

theorem cover_singleton (i : ι) (x : ι → Site) : cover Q {i} x = #Q := by
  simp only [cover, prod_singleton]
  exact tsum_indicator _

theorem cover_le (hS : S.Nonempty) (x : ι → Site) : cover Q S x ≤ #Q := by
  obtain ⟨i, hi⟩ := hS
  exact (cover_anti (singleton_subset_iff.2 hi) x).trans_eq (cover_singleton i x)

theorem cover_ne_top (hS : S.Nonempty) (x : ι → Site) : cover Q S x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (cover_le hS x)

theorem pairing_move {w : (ι → Site) → ℝ} (hw : Shift w) (i₀ i₁ : ι) : pairing w Q S i₀ = pairing w Q S i₁ :=
  tsum_pinMove (F := fun x => ENNReal.ofReal (w x) * cover Q S x) (fun x c => by
    change ENNReal.ofReal (w fun i => x i + c) * cover Q S (fun i => x i + c) = _
    rw [hw, shift_cover]) i₀ i₁

theorem pairing_anti (w : (ι → Site) → ℝ) (h : S' ⊆ S) (i₀ : ι) : pairing w Q S i₀ ≤ pairing w Q S' i₀ :=
  ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (cover_anti h x.1)

theorem pairing_singleton (w : (ι → Site) → ℝ) (i i₀ : ι) : pairing w Q {i} i₀ = #Q * ∑' x : Pin i₀, ENNReal.ofReal (w x.1) := by
  simp only [pairing, cover_singleton]
  rw [ENNReal.tsum_mul_right, mul_comm]

variable [DecidableEq ι]

theorem cover_update_of_notMem {l : ι} (h : l ∉ S) (x : ι → Site) (b : Site) : cover Q S (Function.update x l b) = cover Q S x :=
  tsum_congr fun a => prod_congr rfl fun i hi => by
    have h1 : i ≠ l := fun h1 => h (h1 ▸ hi)
    rw [Function.update_of_ne h1]

/-- A confined point is freed. -/
theorem tsum_cover_le {q : Site → ℝ} {κ : ℝ} (hκ : ∀ v, q v ≤ κ) {l : ι} (h : l ∈ S) (x : ι → Site) :
    ∑' v : Site, ENNReal.ofReal (q v) * cover Q S (Function.update x l (x l + v)) ≤ ENNReal.ofReal κ * #Q * cover Q (S.erase l) x := by
  have h1 (v a : Site) : ∏ i ∈ S, (if Function.update x l (x l + v) i + a ∈ Q then (1 : ℝ≥0∞) else 0) =
      (if x l + a + v ∈ Q then 1 else 0) * ∏ i ∈ S.erase l, if x i + a ∈ Q then 1 else 0 := by
    rw [← mul_prod_erase S _ h, Function.update_self, add_right_comm]
    exact congrArg _ (prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])
  simp only [cover, h1, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun a => ?_
  simp only [← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  refine mul_le_mul' ?_ le_rfl
  rw [← tsum_indicator (Q := Q) (x l + a), ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun v => mul_le_mul' (ENNReal.ofReal_le_ofReal (hκ v)) le_rfl

/-- One jump against `cover Q S`. -/
theorem pairing_jump_le [Nontrivial ι] {q : Site → ℝ} {w : (ι → Site) → ℝ} {κ : ℝ} (hq : ∀ v, 0 ≤ q v) (hq1 : HasSum q 1) (hκ : ∀ v, q v ≤ κ) (hw : ∀ x, 0 ≤ w x)
    (hs : Shift w) (l i₀ : ι) :
    pairing (jumpShape q l w) Q S i₀ ≤ if l ∈ S then ENNReal.ofReal κ * #Q * pairing w Q (S.erase l) i₀ else pairing w Q S i₀ := by
  obtain ⟨i₁, hi⟩ := exists_ne l
  have hq2 : ∑' v, ENNReal.ofReal (q v) = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg hq hq1.summable, hq1.tsum_eq, ENNReal.ofReal_one]
  rw [pairing_move (shift_jumpShape hs l) i₀ i₁, pairing_move hs i₀ i₁, pairing_move hs i₀ i₁]
  refine (tsum_jump_le hq hw (cover Q S) hi).trans ?_
  split_ifs with h
  · rw [pairing, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    simp only [mul_assoc (ENNReal.ofReal (w x.1))]
    rw [ENNReal.tsum_mul_left, mul_left_comm]
    exact mul_le_mul' le_rfl (tsum_cover_le hκ h x.1)
  · refine ENNReal.tsum_le_tsum fun x => ?_
    simp only [cover_update_of_notMem h, mul_right_comm _ _ (cover Q S x.1)]
    rw [ENNReal.tsum_mul_left, hq2, mul_one]

end Phi44Eps.Proofs.BlockSpin
