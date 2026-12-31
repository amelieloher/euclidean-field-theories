module

public import Phi44.Statements.Foundations.Fnd.Fourier
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Riemann sum bounds on a cube

The oscillation estimate uses a partition into half-open cells. The derivative
estimate applies the mean-value inequality on their closures. These bounds
address the Riemann sums in the paper at lines 781–785, 790, 2896, 2989, 3085,
and 3785.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Phi44.Proofs

private def cellCorner {n : ℕ} (c : Fin 4 → ℝ) (h : ℝ) (j : Fin 4 → Fin n) : Fin 4 → ℝ :=
  fun k => c k + h * (j k : ℕ)

private def cellUpper {n : ℕ} (c : Fin 4 → ℝ) (h : ℝ) (j : Fin 4 → Fin n) : Fin 4 → ℝ :=
  fun k => c k + h * ((j k : ℕ) + 1)

private theorem cell_width {n : ℕ} (c : Fin 4 → ℝ) (h : ℝ)
    (j : Fin 4 → Fin n) (k : Fin 4) : cellUpper c h j k - cellCorner c h j k = h := by
  unfold cellUpper cellCorner
  ring

private def halfOpenCell {n : ℕ} (c : Fin 4 → ℝ) (h : ℝ)
    (j : Fin 4 → Fin n) : Set (Fin 4 → ℝ) :=
  univ.pi fun k => Ico (cellCorner c h j k) (cellUpper c h j k)

private theorem halfOpenCell_subset_cube {n : ℕ} {c : Fin 4 → ℝ} {h : ℝ} (hh : 0 < h)
    (j : Fin 4 → Fin n) :
    halfOpenCell c h j ⊆ univ.pi (fun k => Ico (c k) (c k + h * n)) := by
  intro u hu
  rw [halfOpenCell, mem_univ_pi] at hu
  rw [mem_univ_pi]
  intro k
  have hj : ((j k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (j k).isLt
  have hl : c k ≤ cellCorner c h j k := by
    dsimp [cellCorner]
    exact le_add_of_nonneg_right (by positivity)
  have hr : cellUpper c h j k ≤ c k + h * n :=
    add_le_add_right (mul_le_mul_of_nonneg_left hj hh.le) (c k)
  exact ⟨hl.trans (hu k).1, (hu k).2.trans_le hr⟩

private theorem iUnion_halfOpenCell {n : ℕ} (c : Fin 4 → ℝ) {h : ℝ} (hh : 0 < h) :
    (⋃ j : Fin 4 → Fin n, halfOpenCell c h j) =
      univ.pi (fun k => Ico (c k) (c k + h * n)) := by
  apply Subset.antisymm
  · exact iUnion_subset (halfOpenCell_subset_cube hh)
  · intro u hu
    rw [mem_univ_pi] at hu
    let x := fun k => (u k - c k) / h
    have hx (k) : 0 ≤ x k := div_nonneg (sub_nonneg.mpr (hu k).1) hh.le
    have hxn (k) : x k < n := by
      apply (div_lt_iff₀ hh).mpr
      rw [mul_comm]
      exact sub_lt_iff_lt_add'.mpr (hu k).2
    let j (k : Fin 4) : Fin n := ⟨⌊x k⌋₊, (Nat.floor_lt (hx k)).mpr (hxn k)⟩
    refine mem_iUnion.mpr ⟨j, mem_univ_pi.mpr fun k => ⟨?_, ?_⟩⟩
    · have hleft := (le_div_iff₀ hh).mp (Nat.floor_le (hx k))
      rw [mul_comm] at hleft
      exact le_sub_iff_add_le'.mp hleft
    · have hright := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x k))
      rw [mul_comm] at hright
      exact sub_lt_iff_lt_add'.mp hright

private theorem pairwiseDisjoint_halfOpenCell {n : ℕ} (c : Fin 4 → ℝ) {h : ℝ} (hh : 0 < h) :
    Pairwise (fun i j : Fin 4 → Fin n => Disjoint (halfOpenCell c h i) (halfOpenCell c h j)) := by
  intro i j hij
  refine disjoint_left.mpr fun u hui huj => hij (funext fun k => ?_)
  rw [halfOpenCell, mem_univ_pi] at hui huj
  apply Fin.ext
  apply le_antisymm
  · by_contra! hji
    have hj : ((j k : ℕ) : ℝ) + 1 ≤ (i k : ℕ) := by exact_mod_cast hji
    have hji' : cellUpper c h j k ≤ cellCorner c h i k :=
      add_le_add_right (mul_le_mul_of_nonneg_left hj hh.le) (c k)
    exact ((huj k).2.trans_le (hji'.trans (hui k).1)).false
  · by_contra! hij'
    have hi : ((i k : ℕ) : ℝ) + 1 ≤ (j k : ℕ) := by exact_mod_cast hij'
    have hij'' : cellUpper c h i k ≤ cellCorner c h j k :=
      add_le_add_right (mul_le_mul_of_nonneg_left hi hh.le) (c k)
    exact ((hui k).2.trans_le (hij''.trans (huj k).1)).false

private theorem volume_halfOpenCell {n : ℕ} (c : Fin 4 → ℝ) {h : ℝ}
    (hh : 0 ≤ h) (j : Fin 4 → Fin n) :
    volume.real (halfOpenCell c h j) = h ^ 4 := by
  have hle : cellCorner c h j ≤ cellUpper c h j := by
    intro k
    apply sub_nonneg.mp
    rwa [cell_width]
  rw [measureReal_def, halfOpenCell, Real.volume_pi_Ico_toReal hle]
  simp only [cell_width, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The error of the corner Riemann sum is bounded by the sum of the cell
volumes times the respective oscillation bounds. -/
theorem riemannSumOfCellOscillation : RiemannSum.ofCellOscillation.Stmt := by
  intro E _ _ _ c a n F G ha hn hF hG
  classical
  let h := a / (n : ℝ)
  let cell := halfOpenCell c h (n := n)
  have hh : 0 < h := div_pos ha (Nat.cast_pos.mpr hn)
  have hhn : h * n = a := div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'
  have hcube :
      (⋃ j, cell j) =ᵐ[volume] Icc c (fun k => c k + a) := by
    rw [iUnion_halfOpenCell _ hh, hhn]
    exact Measure.univ_pi_Ico_ae_eq_Icc
  have hsub (j) : cell j ⊆ Icc c (fun k => c k + a) := by
    intro u hu
    have hu' := halfOpenCell_subset_cube hh j hu
    rw [hhn, mem_univ_pi] at hu'
    exact ⟨fun k => (hu' k).1, fun k => (hu' k).2.le⟩
  have hint (j) : IntegrableOn F (cell j) := hF.mono_set (hsub j)
  have hfinite (j) : volume (cell j) < ⊤ :=
    (measure_mono (hsub j)).trans_lt isCompact_Icc.measure_lt_top
  have hsplit : (∫ u in Icc c (fun k => c k + a), F u) = ∑ j, ∫ u in cell j, F u := by
    rw [← setIntegral_congr_set hcube]
    exact integral_iUnion_fintype (fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
      (pairwiseDisjoint_halfOpenCell c hh) hint
  have hcell (j) : ‖h ^ 4 • F (cellCorner c h j) - ∫ u in cell j, F u‖ ≤ h ^ 4 * G j := by
    have hvol : volume.real (cell j) = h ^ 4 := volume_halfOpenCell c hh.le j
    have hconst : IntegrableOn (fun _ => F (cellCorner c h j)) (cell j) :=
      integrableOn_const (hfinite j).ne
    rw [← hvol, ← setIntegral_const, ← integral_sub hconst (hint j), mul_comm]
    apply norm_setIntegral_le_of_norm_le_const (hfinite j)
    intro u hu
    have hu' := mem_univ_pi.mp hu
    exact hG j u fun k => ⟨(hu' k).1, (hu' k).2.le⟩
  change ‖h ^ 4 • ∑ j, F (cellCorner c h j) - _‖ ≤ h ^ 4 * ∑ j, G j
  rw [hsplit, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hcell j)

/-- The derivative bound gives the oscillation on each cell by the
mean-value inequality and the sup-norm diameter of the cell. -/
theorem riemannSum : RiemannSum.Stmt := by
  intro E _ _ _ c a n F G ha hn hF hG
  let h := a / (n : ℝ)
  have hh : 0 < h := div_pos ha (Nat.cast_pos.mpr hn)
  have hint : IntegrableOn F (Icc c (fun k => c k + a)) :=
    hF.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hosc (j : Fin 4 → Fin n) (u : Fin 4 → ℝ)
      (hu : ∀ k, cellCorner c h j k ≤ u k ∧ u k ≤ cellUpper c h j k) :
      ‖F (cellCorner c h j) - F u‖ ≤ h * G j := by
    let lo := cellCorner c h j
    let hi := cellUpper c h j
    have hmem : u ∈ Icc lo hi := ⟨fun k => (hu k).1, fun k => (hu k).2⟩
    have hcorner : lo ∈ Icc lo hi := ⟨le_rfl, hmem.1.trans hmem.2⟩
    have hnonneg : 0 ≤ G j :=
      (norm_nonneg _).trans (hG j u hu)
    have hdist : ‖lo - u‖ ≤ h := by
      apply (pi_norm_le_iff_of_nonneg hh.le).mpr
      intro k
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hu k).1), neg_sub]
      exact (sub_le_sub_right (hu k).2 _).trans_eq (cell_width c h j k)
    calc
      ‖F lo - F u‖ ≤ G j * ‖lo - u‖ :=
        (convex_Icc lo hi).norm_image_sub_le_of_norm_fderiv_le
          (fun v _ => hF v) (fun v hv => hG j v (fun k => ⟨hv.1 k, hv.2 k⟩)) hmem hcorner
      _ ≤ h * G j := (mul_le_mul_of_nonneg_left hdist hnonneg).trans_eq (mul_comm _ _)
  have hbound := riemannSumOfCellOscillation E c a n F (fun j => h * G j) ha hn hint hosc
  change _ ≤ h ^ 5 * ∑ j, G j
  rw [← Finset.mul_sum, ← mul_assoc, ← pow_succ] at hbound
  exact hbound

end Phi44.Proofs
