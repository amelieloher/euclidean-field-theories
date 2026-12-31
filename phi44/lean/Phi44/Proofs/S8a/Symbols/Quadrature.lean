module

public import Phi44.Proofs.S8a.Symbols.Radial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cell comparison for the long line

Paper line 1731. Compare each sample with values in its own cell.
The cells near zero use the positive-mass bound, and the other cells
use the gradient estimate.
-/

open Filter MeasureTheory Metric Set
open scoped BigOperators

namespace Phi44.Proofs.Symbols


@[expose] public def cellCorner {n : ℕ} (c : Fin 4 → ℝ) (h : ℝ) (j : Fin 4 → Fin n) : Fin 4 → ℝ :=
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

/-- The centered grid with period \(2\pi\). -/
@[expose] public noncomputable def centeredCorner {n : ℕ} (j : Fin 4 → Fin n) : (Fin 4 → ℝ) :=
  cellCorner (fun _ => -Real.pi) (2 * Real.pi / n) j

private theorem singular_integrable : IntegrableOn (fun q : (Fin 4 → ℝ) => (‖q‖ ^ 3)⁻¹) momentumBox := by
  apply IntegrableOn.mono_set _ momentumBox_subset_ball
  rw [integrableOn_fun_norm_addHaar (volume : Measure (Fin 4 → ℝ)) (f := fun r : ℝ => (r ^ 3)⁻¹)]
  simp only [Module.finrank_pi, Fintype.card_fin, show 4 - 1 = 3 by decide, smul_eq_mul]
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 4) :=
    (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  exact hc.congr_fun (fun r hr => (mul_inv_cancel₀ (pow_ne_zero _ hr.1.ne')).symm) measurableSet_Ioo

/-- The finite integral of the off-origin gradient majorant. -/
@[expose] public noncomputable def singularIntegral : ℝ :=
  ∫ q : (Fin 4 → ℝ) in momentumBox, (‖q‖ ^ 3)⁻¹

public theorem singularIntegral_nonneg : 0 ≤ singularIntegral :=
  integral_nonneg fun q => inv_nonneg.mpr (pow_nonneg (norm_nonneg q) _)

private theorem cell_distance {n : ℕ} {c : (Fin 4 → ℝ)} {h : ℝ} (hh : 0 ≤ h)
    {j : Fin 4 → Fin n} {u : (Fin 4 → ℝ)}
    (hu : ∀ k, cellCorner c h j k ≤ u k ∧ u k ≤ cellUpper c h j k) :
    ‖u - cellCorner c h j‖ ≤ h := by
  apply (pi_norm_le_iff_of_nonneg hh).mpr
  intro k
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hu k).1)]
  exact (sub_le_sub_right (hu k).2 (cellCorner c h j k)).trans_eq (cell_width c h j k)

private theorem box_eq_Icc :
    momentumBox = Icc (fun _ : Fin 4 => -Real.pi) (fun _ : Fin 4 => -Real.pi + 2 * Real.pi) := by
  ext q
  simp only [momentumBox, mem_univ_pi, mem_Icc, Pi.le_def, ← forall_and]
  simp only [show -Real.pi + 2 * Real.pi = Real.pi by ring]

private theorem oscillation {F : (Fin 4 → ℝ) → ℝ} (hF : Differentiable ℝ F) {U L h : ℝ}
    (hL : 0 ≤ L) (hh : 0 < h)
    (hsize : ∀ q ∈ momentumBox, ‖F q‖ ≤ U)
    (hgrad : ∀ q ∈ momentumBox, q ≠ 0 → ‖fderiv ℝ F q‖ ≤ L / ‖q‖ ^ 3)
    {v u : (Fin 4 → ℝ)} (hv : v ∈ momentumBox) (hu : u ∈ momentumBox) (hd : ‖u - v‖ ≤ h) :
    ‖F v - F u‖ ≤ (8 * L * h) * (‖u‖ ^ 3)⁻¹ +
      (closedBall (0 : (Fin 4 → ℝ)) (2 * h)).indicator (fun _ => 2 * U) u := by
  have hn : 0 ≤ (8 * L * h) * (‖u‖ ^ 3)⁻¹ := by positivity
  by_cases hu' : ‖u‖ ≤ 2 * h
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hu')]
    exact ((norm_sub_le ..).trans (by linarith only [hsize v hv, hsize u hu])).trans
      (le_add_of_nonneg_left hn)
  · rw [indicator_of_notMem (fun he => hu' (mem_closedBall_zero_iff.mp he)), add_zero]
    let s := momentumBox ∩ closedBall u h
    have hc : Convex ℝ momentumBox := by rw [box_eq_Icc]; exact convex_Icc ..
    have hs : Convex ℝ s := hc.inter (convex_closedBall ..)
    have hsb (z : (Fin 4 → ℝ)) (hz : z ∈ s) : ‖u‖ / 2 ≤ ‖z‖ := by
      have hh' := mem_closedBall_iff_norm.mp hz.2
      have hb := norm_le_norm_sub_add u z
      rw [norm_sub_rev] at hb
      linarith only [hh', hb, lt_of_not_ge hu']
    have hpos : 0 < ‖u‖ / 2 := by linarith only [lt_of_not_ge hu', hh]
    have hD (z : (Fin 4 → ℝ)) (hz : z ∈ s) :
        ‖fderiv ℝ F z‖ ≤ L / (‖u‖ / 2) ^ 3 :=
      (hgrad z hz.1 (norm_pos_iff.mp (hpos.trans_le (hsb z hz)))).trans
        (div_le_div_of_nonneg_left hL (pow_pos hpos 3)
          (pow_le_pow_left₀ hpos.le (hsb z hz) 3))
    have huS : u ∈ s := ⟨hu, mem_closedBall_self hh.le⟩
    have hvS : v ∈ s := ⟨hv, mem_closedBall_iff_norm.mpr (by rwa [norm_sub_rev])⟩
    calc
      _ ≤ (L / (‖u‖ / 2) ^ 3) * ‖v - u‖ :=
        hs.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hF z) hD huS hvS
      _ ≤ (L / (‖u‖ / 2) ^ 3) * h := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by
        rw [div_pow, div_div_eq_mul_div]
        norm_num
        ring

private theorem integral_near_bound {U h : ℝ} (hU : 0 ≤ U) (hh : 0 < h) :
    ∫ q : (Fin 4 → ℝ) in momentumBox, (closedBall (0 : (Fin 4 → ℝ)) (2 * h)).indicator (fun _ => 2 * U) q ≤
      8 * radialConstant * U * h ^ 4 := by
  rw [integral_indicator measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall]
  have hi : IntegrableOn (fun _ : (Fin 4 → ℝ) => (2 : ℝ) * U) (closedBall 0 (2 * h)) :=
    integrableOn_const measure_closedBall_lt_top.ne
  calc
    _ ≤ ∫ _ : (Fin 4 → ℝ) in closedBall 0 (2 * h), (2 : ℝ) * U :=
      setIntegral_mono_set (μ := volume) hi
        (Eventually.of_forall fun _ => mul_nonneg (by norm_num) hU) inter_subset_left.eventuallyLE
    _ = _ := by
      rw [setIntegral_const, Measure.addHaar_real_closedBall _ _ (by positivity)]
      simp only [Module.finrank_pi, Fintype.card_fin, radialConstant, smul_eq_mul]
      ring

/-- Mesh-size error away from zero plus a volume times a supremum near zero. -/
public theorem centered_quadrature {F : (Fin 4 → ℝ) → ℝ} (hF : Differentiable ℝ F) {U L : ℝ}
    (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hsize : ∀ q ∈ momentumBox, ‖F q‖ ≤ U)
    (hgrad : ∀ q ∈ momentumBox, q ≠ 0 → ‖fderiv ℝ F q‖ ≤ L / ‖q‖ ^ 3)
    {n : ℕ} (hn : 0 < n) :
    let h := 2 * Real.pi / (n : ℝ)
    |h ^ 4 * (∑ j : Fin 4 → Fin n, F (centeredCorner j)) -
        ∫ q in momentumBox, F q| ≤
      (8 * L * h) * singularIntegral + 8 * radialConstant * U * h ^ 4 := by
  classical
  intro h
  let c : (Fin 4 → ℝ) := fun _ => -Real.pi
  let cell := halfOpenCell c h (n := n)
  have hh : 0 < h := div_pos (by positivity [Real.pi_pos]) (Nat.cast_pos.mpr hn)
  have hhn : h * n = 2 * Real.pi := div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'
  have hcube : (⋃ j, cell j) =ᵐ[volume] momentumBox := by
    rw [box_eq_Icc, iUnion_halfOpenCell _ hh, hhn]
    exact Measure.univ_pi_Ico_ae_eq_Icc
  have hsub (j) : cell j ⊆ momentumBox := by
    intro u hu
    have hu' := halfOpenCell_subset_cube hh j hu
    rw [hhn, mem_univ_pi] at hu'
    rw [box_eq_Icc]
    exact ⟨fun k => (hu' k).1, fun k => (hu' k).2.le⟩
  have hj (j : Fin 4 → Fin n) : centeredCorner j ∈ cell j := by
    apply mem_univ_pi.mpr
    intro k
    change cellCorner c h j k ≤ cellCorner c h j k ∧ cellCorner c h j k < cellUpper c h j k
    exact ⟨le_rfl, sub_pos.mp (by rw [cell_width]; exact hh)⟩
  have hcompact : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc
  have hFI : IntegrableOn F momentumBox := hF.continuous.continuousOn.integrableOn_compact hcompact
  have hsplit (g : (Fin 4 → ℝ) → ℝ) (hg : IntegrableOn g momentumBox) :
      ∫ u in momentumBox, g u = ∑ j, ∫ u in cell j, g u := by
    rw [← setIntegral_congr_set hcube]
    exact integral_iUnion_fintype (fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
      (pairwiseDisjoint_halfOpenCell c hh) fun j => hg.mono_set (hsub j)
  let near : (Fin 4 → ℝ) → ℝ := (closedBall 0 (2 * h)).indicator (fun _ => 2 * U)
  let G (u : (Fin 4 → ℝ)) := (8 * L * h) * (‖u‖ ^ 3)⁻¹ + near u
  have hnI : IntegrableOn near momentumBox :=
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)).integrableOn
  have hGI : IntegrableOn G momentumBox := (singular_integrable.const_mul _).add hnI
  have hGint : ∫ u in momentumBox, G u ≤
      (8 * L * h) * singularIntegral + 8 * radialConstant * U * h ^ 4 := by
    unfold G
    rw [integral_add (singular_integrable.const_mul _) hnI, integral_const_mul]
    exact add_le_add le_rfl (integral_near_bound hU hh)
  have hcell (j : Fin 4 → Fin n) :
      |h ^ 4 * F (centeredCorner j) - ∫ u in cell j, F u| ≤ ∫ u in cell j, G u := by
    have hf : IntegrableOn F (cell j) := hFI.mono_set (hsub j)
    have hfinite : volume (cell j) < ⊤ := (measure_mono (hsub j)).trans_lt hcompact.measure_lt_top
    have hc : IntegrableOn (fun _ => F (centeredCorner j)) (cell j) :=
      integrableOn_const hfinite.ne
    rw [← volume_halfOpenCell c hh.le j, ← smul_eq_mul, ← setIntegral_const, ← integral_sub hc hf,
      ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hGI.mono_set (hsub j))
    filter_upwards [self_mem_ae_restrict (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with u hu
    have hu' := mem_univ_pi.mp hu
    exact oscillation hF hL hh hsize hgrad (hsub j (hj j)) (hsub j hu)
      (cell_distance hh.le (fun k => ⟨(hu' k).1, (hu' k).2.le⟩))
  rw [hsplit F hFI, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |h ^ 4 * F (centeredCorner j) - ∫ u in cell j, F u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∫ u in cell j, G u := Finset.sum_le_sum fun j _ => hcell j
    _ ≤ _ := (hsplit G hGI).symm.trans_le hGint

end Phi44.Proofs.Symbols
