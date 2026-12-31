module

public import Phi44Eps.Statements.Foundations.FndB.LatticeDynamics
import Phi44Eps.Proofs.Foundations.LatticeLangevin.Lattice
import Phi44Eps.Proofs.Foundations.LangevinComparison.Gronwall
import Phi44Eps.Proofs.Foundations.LangevinComparison.Paths
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The Langevin equation on `ℤ³` has exactly one solution for every path of the noise

The target is `latticeLangevinWellPosedPath`. Existence is `LatticeLangevin.exists_solution`. Uniqueness, in the class of all solutions, is Step 1 of the proof of
Proposition 15.6 (`paper/phi44eps.tex`, lines 5692–5697): `∑ₓ ϱ(x) |u - u'|(t,x)` is integrable in time by the lower bound for the interaction in (e.vol.weight), and it is
bounded by a multiple of its time integral, so it vanishes by Grönwall's lemma.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

namespace LatticeLangevin

variable {ε m g K : ℝ}

/-- The weighted sums of a solution are integrable on bounded time intervals. -/
private theorem lintegral_weighted_lt_top (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {w : Site → ℝ≥0 → ℝ} {u : ℝ≥0 → Field}
    (hu : IsLangevinPath (latticeInteraction ε) m g w u) (T : ℝ≥0) :
    ∫⁻ s in Icc (0 : ℝ) T, ∑' y, ‖dynamicsWeight ε y * u s.toNNReal y‖ₑ < ⊤ := by
  obtain ⟨C, hC, hle⟩ := exists_weight_le_interaction hε
  have hc : Continuous fun s : ℝ => dynamicsWeight ε 0 * u s.toNNReal 0 := ((hu.continuous 0).comp continuous_real_toNNReal).const_mul _
  have h1 : ∀ s : ℝ, ∑' y, ‖dynamicsWeight ε y * u s.toNNReal y‖ₑ ≤
      ENNReal.ofReal C * ∑' y, ‖latticeInteraction ε 0 y * u s.toNNReal y‖ₑ + ‖dynamicsWeight ε 0 * u s.toNNReal 0‖ₑ := fun s => by
    rw [← ENNReal.tsum_mul_left, ← tsum_ite_eq (0 : Site) (fun _ => ‖dynamicsWeight ε 0 * u s.toNNReal 0‖ₑ), ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y = 0
    · subst hy
      simp only [ite_true]
      exact le_add_self
    · simp only [hy, ite_false, add_zero]
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((abs_of_nonneg ?_).trans_le (hle y hy)) (abs_nonneg _)
      exact Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _
  refine (lintegral_mono h1).trans_lt ?_
  rw [lintegral_add_right _ hc.measurable.enorm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : IntegrableOn (fun s : ℝ => dynamicsWeight ε 0 * u s.toNNReal 0) (Icc 0 T) := hc.integrableOn_Icc
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.interaction_integrable 0 T), h2.hasFiniteIntegral⟩

/-- The comparison (e.vol.cone) with extended nonnegative integrals. -/
private theorem enorm_sub_le_lintegral (hg : 0 ≤ g) {w : Site → ℝ≥0 → ℝ} {u u' : ℝ≥0 → Field} (hu : IsLangevinPath (latticeInteraction ε) m g w u)
    (hu' : IsLangevinPath (latticeInteraction ε) m g w u') (h0 : u 0 = u' 0) (t : ℝ≥0) (x : Site) :
    ‖u t x - u' t x‖ₑ ≤ ∫⁻ s in Icc (0 : ℝ) t, ∑' y, ‖siteMatrix ε m x y * (u s.toNNReal y - u' s.toNNReal y)‖ₑ := by
  have h := (langevinComparison Site (latticeInteraction ε) m m g w w u u' hg hu hu' x (latticeInteraction_diag_nonneg ε x) rfl t).2
  rw [h0, sub_self, abs_zero, zero_add, intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_Icc_eq_integral_Ioc] at h
  simp only [sub_self, abs_zero, zero_mul, add_zero] at h
  rw [← ofReal_norm, Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (h.trans (Real.le_norm_self _))).trans ?_
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s => ?_)
  refine (enorm_add_le _ _).trans ((add_le_add_left (enorm_tsum_le_tsum_enorm) _).trans (le_of_eq ?_))
  rw [← tsum_ite_eq x (fun _ => ‖|m| * |u s.toNNReal x - u' s.toNNReal x|‖ₑ), ← ENNReal.tsum_add]
  refine tsum_congr fun y => ?_
  by_cases hy : y = x
  · subst hy
    simp [siteMatrix, enorm_mul]
  · simp [siteMatrix, hy, enorm_mul]

/-- **Uniqueness** in the class of all solutions. -/
theorem langevinPath_unique (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : 0 ≤ g) {w : Site → ℝ≥0 → ℝ} {u u' : ℝ≥0 → Field}
    (hu : IsLangevinPath (latticeInteraction ε) m g w u) (hu' : IsLangevinPath (latticeInteraction ε) m g w u') (h0 : u 0 = u' 0) : u = u' := by
  obtain ⟨K, hM⟩ := exists_isWeightedKernel hε m
  have hr := continuous_real_toNNReal
  set F : ℝ → ℝ≥0∞ := fun s => ∑' x, ‖dynamicsWeight ε x * (u s.toNNReal x - u' s.toNNReal x)‖ₑ with hF
  have hdc : ∀ x, Continuous fun s : ℝ => u s.toNNReal x - u' s.toNNReal x := fun x => ((hu.continuous x).comp hr).sub ((hu'.continuous x).comp hr)
  have hFm : Measurable F := .tsum fun x => ((hdc x).const_mul _).measurable.enorm
  have hFi : ∀ T : ℝ≥0, ∫⁻ s in Icc (0 : ℝ) T, F s < ⊤ := fun T => by
    have hm : Measurable fun s : ℝ => ∑' y, ‖dynamicsWeight ε y * u s.toNNReal y‖ₑ := .tsum fun y => (((hu.continuous y).comp hr).const_mul _).measurable.enorm
    refine (lintegral_mono fun s => ?_).trans_lt ((lintegral_add_left hm _).trans_lt
      (ENNReal.add_lt_top.2 ⟨lintegral_weighted_lt_top hε hu T, lintegral_weighted_lt_top hε hu' T⟩))
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [mul_sub]
    exact enorm_sub_le
  -- the weighted sum of the comparison
  have hcol : ∀ y, ∑' x, ‖dynamicsWeight ε x * siteMatrix ε m x y‖ₑ ≤ ENNReal.ofReal K * ‖dynamicsWeight ε y‖ₑ := fun y => by
    have h1 : ∀ x, ‖dynamicsWeight ε x * siteMatrix ε m x y‖ₑ = ENNReal.ofReal (dynamicsWeight ε x * |siteMatrix ε m x y|) := fun x => by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (hM.pos x)]
    simp only [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hM.pos x).le (abs_nonneg _)) (hM.summable y), ← ofReal_norm, Real.norm_of_nonneg (hM.pos y).le,
      ← ENNReal.ofReal_mul hM.nonneg]
    exact ENNReal.ofReal_le_ofReal (hM.tsum_le y)
  have hFle : ∀ t : ℝ≥0, F t ≤ ENNReal.ofReal K * ∫⁻ s in Icc (0 : ℝ) t, F s := fun t => by
    have hm : ∀ x y, Measurable fun s : ℝ => ‖siteMatrix ε m x y * (u s.toNNReal y - u' s.toNNReal y)‖ₑ := fun x y => ((hdc y).const_mul _).measurable.enorm
    have h1 : F t ≤ ∑' x, ∫⁻ s in Icc (0 : ℝ) t, ‖dynamicsWeight ε x‖ₑ * ∑' y, ‖siteMatrix ε m x y * (u s.toNNReal y - u' s.toNNReal y)‖ₑ := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      rw [Real.toNNReal_coe, enorm_mul, lintegral_const_mul _ (.tsum fun y => hm x y)]
      gcongr
      exact enorm_sub_le_lintegral hg hu hu' h0 t x
    rw [← lintegral_tsum fun x => ((Measurable.tsum fun y => hm x y).const_mul _).aemeasurable] at h1
    refine h1.trans ?_
    rw [← lintegral_const_mul _ hFm]
    refine lintegral_mono fun s => ?_
    simp only [hF, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun y => ?_
    calc ∑' x, ‖dynamicsWeight ε x‖ₑ * ‖siteMatrix ε m x y * (u s.toNNReal y - u' s.toNNReal y)‖ₑ
        = (∑' x, ‖dynamicsWeight ε x * siteMatrix ε m x y‖ₑ) * ‖u s.toNNReal y - u' s.toNNReal y‖ₑ := by
          rw [← ENNReal.tsum_mul_right]
          simp only [enorm_mul, mul_assoc]
      _ ≤ ENNReal.ofReal K * ‖dynamicsWeight ε y‖ₑ * ‖u s.toNNReal y - u' s.toNNReal y‖ₑ := by gcongr; exact hcol y
      _ = _ := by rw [enorm_mul, mul_assoc]
  have hFtop : ∀ t : ℝ≥0, F t < ⊤ := fun t => (hFle t).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFi t))
  funext T x
  have hint : IntegrableOn (fun s => (F s).toReal) (Icc 0 T) := integrable_toReal_of_lintegral_ne_top hFm.aemeasurable (hFi T).ne
  have hG := integralGronwall (fun s => (F s).toReal) 0 K T hM.nonneg hint (fun t ht => by
    lift t to ℝ≥0 using ht.1
    rw [zero_add, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
      integral_toReal hFm.aemeasurable (ae_lt_top hFm (hFi t).ne), ← ENNReal.toReal_ofReal hM.nonneg, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFi t)).ne (hFle t)) T ⟨T.2, le_rfl⟩
  rw [zero_mul] at hG
  have h1 : F T = 0 := ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hG ENNReal.toReal_nonneg)).resolve_right (hFtop T).ne
  have h2 := ENNReal.tsum_eq_zero.1 h1 x
  rw [enorm_eq_zero, Real.toNNReal_coe] at h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (hM.pos x).ne')

end LatticeLangevin

open LatticeLangevin

/-- **The equation on `ℤ³` has exactly one solution for every path of the noise** (`Phi44Eps.LatticeLangevinWellPosed.partPath.Stmt`; paper, lines 5692–5712). -/
theorem latticeLangevinWellPosedPath : Phi44Eps.LatticeLangevinWellPosed.partPath.Stmt := by
  intro ε hε m g hg u₀ w hu₀ hw
  obtain ⟨K, hM⟩ := exists_isWeightedKernel hε m
  obtain ⟨u, hu0, hu⟩ := exists_solution hM (latticeInteraction_diag_nonneg ε) hg (isData_of_weighted hu₀ hw)
  have hL := isLangevinPath_of_isSolution hM hu
  refine ⟨u, ⟨hu0, hL⟩, fun u' h0 h' => langevinPath_unique hε hg h' hL (h0.trans hu0.symm), fun T => ?_⟩
  obtain ⟨B, hB, hle⟩ := hu.classPath.bound T
  refine ⟨fun x => ⟨B x, by rintro _ ⟨t, rfl⟩; exact hle t t.2.2 x⟩, ?_⟩
  have : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  exact hB.summable.of_nonneg_of_le (fun x => mul_nonneg (hM.pos x).le (Real.iSup_nonneg fun _ => abs_nonneg _)) fun x =>
    mul_le_mul_of_nonneg_left (ciSup_le fun t => hle t t.2.2 x) (hM.pos x).le

end Phi44Eps.Proofs
