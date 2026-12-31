module

public import SigmaModel.Proofs.Obs.FreeStep.Symbol
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Fourier positivity by finite square truncations (P2:L2423)

A summable real lattice kernel with nonnegative finite quadratic forms has
nonnegative real symbol.
-/

public section

namespace SigmaModel.CutHeat

open Filter Finset FreeStep
open scoped Topology

private def box (n : ℕ) : Finset Lattice :=
  Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))

private theorem mem_box (n : ℕ) (x : Lattice) :
    x ∈ box n ↔ ∀ i, |x i| ≤ (n : ℤ) := by
  simp only [box, mem_Icc, Pi.le_def, abs_le]
  exact forall_and.symm

private theorem card_box (n : ℕ) : (box n).card = (2 * n + 1)^2 := by
  rw [box, Pi.card_Icc]
  simp only [Fin.prod_univ_two, Int.card_Icc]
  have h : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [h, pow_two]

private def overlap (n : ℕ) (z : Lattice) : Finset Lattice :=
  (box n).filter fun x => x + z ∈ box n

private theorem overlap_le (n : ℕ) (z : Lattice) :
    (overlap n z).card ≤ (box n).card :=
  card_le_card (filter_subset _ _)

private theorem overlap_ge (n : ℕ) (z : Lattice) (hn : stepNorm z ≤ n) :
    (box (n - stepNorm z)).card ≤ (overlap n z).card := by
  apply card_le_card
  intro x hx
  rw [mem_box] at hx
  have hz (i : Fin 2) : |z i| ≤ (stepNorm z : ℤ) := by
    rw [stepNorm]
    rw [Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs]
    fin_cases i
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  simp only [overlap, mem_filter, mem_box, Pi.add_apply]
  constructor
  · intro i
    specialize hx i
    omega
  · intro i
    have h := (abs_add_le (x i) (z i)).trans (add_le_add (hx i) (hz i))
    omega

private theorem overlap_ratio (z : Lattice) :
    Tendsto (fun n : ℕ => ((overlap n z).card : ℝ) / (box n).card) atTop (𝓝 1) := by
  let m := stepNorm z
  have hn : ∀ n : ℕ, 0 < ((box n).card : ℝ) := by
    intro n
    rw [card_box]
    positivity
  have hu (n : ℕ) : ((overlap n z).card : ℝ) / (box n).card ≤ 1 := by
    apply (div_le_one (hn n)).mpr
    exact_mod_cast overlap_le n z
  have hl : Tendsto (fun n : ℕ => (1 - (2 * (m : ℝ)) / (2 * n + 1))^2)
      atTop (𝓝 1) := by
    have hden : Tendsto (fun n : ℕ => (2 : ℝ) * n + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (1 : ℝ)
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have h := (tendsto_const_nhds (x := (1 : ℝ)) :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
      (tendsto_const_nhds.div_atTop hden : Tendsto (fun n : ℕ =>
        (2 * (m : ℝ)) / (2 * n + 1)) atTop (𝓝 0))
    simpa using h.pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall hu)
  filter_upwards [eventually_ge_atTop m] with n hnm
  have h := overlap_ge n z hnm
  rw [card_box] at h
  have hr : (((2 * (n - m) + 1)^2 : ℕ) : ℝ) ≤ (overlap n z).card := by
    exact_mod_cast h
  refine le_trans ?_ ((div_le_div_iff_of_pos_right (hn n)).mpr hr)
  rw [card_box]
  push_cast [Nat.cast_sub hnm]
  apply le_of_eq
  rw [← div_pow]
  congr 1
  field_simp
  ring

private theorem sum_translate (f : Lattice → ℝ) (s : Finset Lattice) (x : Lattice) :
    (∑ y ∈ s, f (y - x)) = ∑' z, if x + z ∈ s then f z else 0 := by
  classical
  rw [← (Equiv.subRight x).tsum_eq]
  simp only [Equiv.subRight_apply, show ∀ y : Lattice, x + (y - x) = y by
    intro y; abel]
  rw [tsum_eq_sum (s := s)]
  · exact sum_congr rfl fun y hy => by rw [ite_eq_left hy]
  · intro y hy
    simp [hy]

private theorem pair_sum (κ : Lattice → ℝ) (hκ : Summable fun z => |κ z|)
    (p : Fin 2 → ℝ) (n : ℕ) :
    (∑ x ∈ box n, ∑ y ∈ box n,
      κ (y - x) * Real.cos (∑ i, p i * ((y - x) i : ℝ))) =
      ∑' z, ((overlap n z).card : ℝ) *
        (κ z * Real.cos (∑ i, p i * (z i : ℝ))) := by
  classical
  let f (z : Lattice) := κ z * Real.cos (∑ i, p i * (z i : ℝ))
  have hs (x : Lattice) : Summable fun z => if x + z ∈ box n then f z else 0 := by
    apply Summable.of_norm
    refine hκ.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_
    split_ifs
    · dsimp [f]
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · simp
  change (∑ x ∈ box n, ∑ y ∈ box n, f (y - x)) = _
  simp_rw [sum_translate f (box n)]
  rw [← Summable.tsum_finsetSum (fun x _ => hs x)]
  apply tsum_congr
  intro z
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, overlap, f]

/-- Positivity of every finite plane-wave test implies a nonnegative Fourier symbol. -/
theorem symbol_nonneg_of_finite (κ : Lattice → ℝ) (hκ : Summable fun z => |κ z|)
    (h : ∀ s : Finset Lattice, ∀ p : Fin 2 → ℝ,
      0 ≤ ∑ x ∈ s, ∑ y ∈ s, κ (y - x) *
        Real.cos (∑ i, p i * ((y - x) i : ℝ))) (p : Fin 2 → ℝ) :
    0 ≤ formSymbol κ p := by
  let F (n : ℕ) (z : Lattice) :=
    ((overlap n z).card : ℝ) / (box n).card *
      (κ z * Real.cos (∑ i, p i * (z i : ℝ)))
  have hlim (z : Lattice) : Tendsto (fun n => F n z) atTop
      (𝓝 (κ z * Real.cos (∑ i, p i * (z i : ℝ)))) := by
    simpa [F] using (overlap_ratio z).mul_const
      (κ z * Real.cos (∑ i, p i * (z i : ℝ)))
  have hdom (n : ℕ) (z : Lattice) : ‖F n z‖ ≤ |κ z| := by
    have hc : 0 < ((box n).card : ℝ) := by rw [card_box]; positivity
    have ho : ((overlap n z).card : ℝ) ≤ (box n).card := by
      exact_mod_cast overlap_le n z
    dsimp only [F]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by positivity) hc.le), abs_mul]
    calc
      _ ≤ 1 * (|κ z| * |Real.cos (∑ i, p i * (z i : ℝ))|) := by
        gcongr
        exact (div_le_one hc).mpr ho
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hlim' := tendsto_tsum_of_dominated_convergence hκ hlim
    (Eventually.of_forall hdom)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim'
  apply Eventually.of_forall
  intro n
  have he : (∑' z, F n z) =
      (∑ x ∈ box n, ∑ y ∈ box n, κ (y - x) *
        Real.cos (∑ i, p i * ((y - x) i : ℝ))) / (box n).card := by
    rw [pair_sum κ hκ, ← tsum_div_const]
    apply tsum_congr
    intro z
    dsimp [F]
    ring
  change 0 ≤ ∑' z, F n z
  rw [he]
  exact div_nonneg (h (box n) p) (by positivity)

end SigmaModel.CutHeat
