module

public import Phi44Eps.Statements.S10.Calculus
public import Phi44Eps.Proofs.S10.Stationary.Growth
import Phi44Eps.Proofs.S10.Calculus.Gauss
import Phi44Eps.Proofs.S10.LocalLimit.Cells
import Phi44Eps.Proofs.S10.LocalLimit.HeatLaw
import Phi44Eps.Proofs.S10.LocalLimit.HeatLimit
import Phi44Eps.Proofs.S7.Bounds.Pairing
import Phi44Eps.Proofs.S7.Series.Kernel
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The heat kernel of the lattice converges against functions of polynomial growth

Paper `paper/phi44eps.tex`, line 3542: "`K_R` converges to `K` with its density". The integral against `K_R` is the integral over `ℝ³` of a function that is constant on the cells of `R⁻¹ℤ³`; it converges pointwise
by the local limit theorem, with an integrable bound.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace Phi44Eps.Proofs.FixedStationary

open LocalLimit KernelNorm

/-- The site of the cell of `v`. -/
private noncomputable def near (r : ℝ) (v : Space) : Site := fun i => ⌊r * v i + 1 / 2⌋

private theorem mem_near {r : ℝ} (hr : 0 < r) (v : Space) : v ∈ cell r (near r v) := by
  obtain ⟨x, hx⟩ := mem_iUnion.1 ((iUnion_cell hr).symm ▸ mem_univ v : v ∈ ⋃ x, cell r x)
  suffices near r v = x by rwa [this]
  funext i
  have h : (↑(x i) - 1 / 2) / r ≤ v i ∧ v i < (↑(x i) + 1 / 2) / r := (Set.mem_univ_pi.mp hx) i
  rw [div_le_iff₀ hr, lt_div_iff₀ hr] at h
  refine Int.floor_eq_iff.2 ⟨?_, ?_⟩ <;> linarith [h.1, h.2, mul_comm r (v i)]

private theorem near_eq {r : ℝ} (hr : 0 < r) {v : Space} {x : Site} (h : v ∈ cell r x) : near r v = x := by
  by_contra hne
  exact disjoint_left.1 (disjoint_cell hr hne) (mem_near hr v) h

private theorem measurable_near (r : ℝ) : Measurable (near r) := by
  refine measurable_pi_iff.2 fun i => Int.measurable_floor.comp ?_
  exact ((by fun_prop : Continuous fun v : Space => r * v i + 1 / 2)).measurable

/-- The density of the heat kernel at time one is bounded by an exponential. -/
private theorem heat_le_exp (c : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ v : Space, spaceHeatKernel 1 v ≤ D * Real.exp (-(c * ‖v‖)) := by
  refine ⟨(4 * Real.pi * 1 ^ 2) ^ (-(3 / 2) : ℝ) * Real.exp (c ^ 2), by positivity, fun v => ?_⟩
  rw [spaceHeatKernel, mul_assoc _ (Real.exp (c ^ 2)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith [sq_nonneg (‖v‖ / 2 - c)]

/-- **The heat kernel of the lattice** converges to the one of `ℝ³` against continuous functions of polynomial growth. -/
theorem heat_polyConv : PolyConv atTop latticeHeatLaw heatLaw := by
  intro F hF hg
  obtain ⟨c, hc, C, hloc⟩ := latticeHeatKernelLimit
  obtain ⟨D, hD0, hD⟩ := heat_le_exp c
  obtain ⟨A, p, hA, hg⟩ := hg.exists_pos
  have hK := FlowSeries.smoothingKernel_nonneg
  -- an integrable bound
  set B := A * ((p + 4).factorial / c ^ (p + 4) * Real.exp c) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hweight (v : Space) : Real.exp (-(c * ‖v‖)) * |F v| ≤ B * ((1 + ‖v‖) ^ 4)⁻¹ := by
    have hn := norm_nonneg v
    have h1 := Present.pow_le_exp hc (show 0 ≤ 1 + ‖v‖ by positivity) (p + 4)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ ≤ Real.exp (-(c * ‖v‖)) * (A * (1 + ‖v‖) ^ p) * (1 + ‖v‖) ^ 4 := by gcongr; exact hg v
      _ = A * Real.exp (-(c * ‖v‖)) * (1 + ‖v‖) ^ (p + 4) := by rw [pow_add]; ring
      _ ≤ A * Real.exp (-(c * ‖v‖)) * ((p + 4).factorial / c ^ (p + 4) * Real.exp (c * (1 + ‖v‖))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = B * (Real.exp (-(c * ‖v‖)) * Real.exp (c * ‖v‖)) := by rw [mul_add, mul_one, Real.exp_add]; ring
      _ = B := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hint : Integrable fun v : Space => ((1 + ‖v‖) ^ 4)⁻¹ := by
    have h := integrable_one_add_norm (E := Space) (μ := volume) (r := 4) (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)
    refine h.congr (Eventually.of_forall fun v => ?_)
    have hn : 0 ≤ 1 + ‖v‖ := by positivity
    simp only [Real.rpow_neg hn]
    norm_cast
  -- the function that is constant on the cells
  let φ (R : ℝ) (v : Space) : ℝ := R ^ 3 * smoothingKernel R (near R v) * F (scaledSite R (near R v))
  have hφm (R : ℝ) : Measurable (φ R) := (measurable_of_countable fun x : Site => R ^ 3 * smoothingKernel R x * F (scaledSite R x)).comp (measurable_near R)
  have hclose {R : ℝ} (hR : 1 ≤ R) (v : Space) : ‖v - scaledSite R (near R v)‖ ≤ R⁻¹ := norm_mem_cell (one_pos.trans_le hR) (mem_near (one_pos.trans_le hR) v)
  have hφb {R : ℝ} (hR : 1 ≤ R) (v : Space) : |φ R v| ≤ (|C| + D) * B * 2 ^ 4 * ((1 + ‖v‖) ^ 4)⁻¹ := by
    set u := scaledSite R (near R v)
    have h1 := (hloc R hR).1 (near R v)
    have h0 : 0 ≤ R ^ 3 * smoothingKernel R (near R v) := mul_nonneg (by positivity) (hK _ _)
    have hR2 : R ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
    have h2 : R ^ 3 * smoothingKernel R (near R v) ≤ (|C| + D) * Real.exp (-(c * ‖u‖)) := by
      have h3 := (abs_le.1 h1).2
      have h4 : C * R ^ (-2 : ℝ) * Real.exp (-(c * ‖u‖)) ≤ |C| * Real.exp (-(c * ‖u‖)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_of_le_one_right (abs_nonneg C) hR2)
      linarith [hD u]
    have h5 : 1 + ‖v‖ ≤ 2 * (1 + ‖u‖) := by
      have h6 := norm_le_norm_add_norm_sub' v u
      have h7 := (hclose hR v).trans (inv_le_one_of_one_le₀ hR)
      linarith [norm_nonneg u]
    calc |φ R v| = R ^ 3 * smoothingKernel R (near R v) * |F u| := by rw [abs_mul, abs_of_nonneg h0]
      _ ≤ (|C| + D) * Real.exp (-(c * ‖u‖)) * |F u| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = (|C| + D) * (Real.exp (-(c * ‖u‖)) * |F u|) := by ring
      _ ≤ (|C| + D) * (B * ((1 + ‖u‖) ^ 4)⁻¹) := mul_le_mul_of_nonneg_left (hweight u) (by positivity)
      _ ≤ (|C| + D) * (B * (2 ^ 4 * ((1 + ‖v‖) ^ 4)⁻¹)) := by
        gcongr
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h5 4
      _ = _ := by ring
  have hφi {R : ℝ} (hR : 1 ≤ R) : Integrable (φ R) := (hint.const_mul ((|C| + D) * B * 2 ^ 4)).mono' (hφm R).aestronglyMeasurable (Eventually.of_forall (hφb hR))
  -- its integral is the one against `K_R`
  have hsum {R : ℝ} (hR : 1 ≤ R) : HasSum (fun x => smoothingKernel R x * F (scaledSite R x)) (∫ v, φ R v) := by
    have hR0 := one_pos.trans_le hR
    have h := hasSum_integral_iUnion (f := φ R) (μ := volume) (measurableSet_cell R) (disjoint_cell hR0) (hφi hR).integrableOn
    rw [iUnion_cell hR0, setIntegral_univ] at h
    refine h.congr_fun fun x => ?_
    rw [setIntegral_congr_fun (g := fun _ => R ^ 3 * smoothingKernel R x * F (scaledSite R x)) (measurableSet_cell R x) fun v hv => by simp only [φ, near_eq hR0 hv],
      setIntegral_const, measureReal_def, volume_cell hR0, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp
  have hFi {R : ℝ} (hR : 1 ≤ R) : Integrable F (latticeHeatLaw R) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, latticeHeatLaw, lintegral_sum_measure]
    refine lt_of_le_of_lt (le_of_eq (tsum_congr fun x => ?_)) (hsum hR).summable.abs.tsum_ofReal_ne_top.lt_top
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (hK R x), abs_mul, abs_of_nonneg (hK R x)]
  have hlim : Integrable F heatLaw := by
    rw [heatLaw, integrable_withDensity_iff_integrable_smul' continuous_heatKernel.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (hint.const_mul (D * B)).mono' ?_ (Eventually.of_forall fun v => ?_)
    · simp only [ENNReal.toReal_ofReal (spaceHeatKernel_nonneg 1 _), smul_eq_mul]
      exact (continuous_heatKernel.mul hF).aestronglyMeasurable
    · rw [ENNReal.toReal_ofReal (spaceHeatKernel_nonneg 1 _), smul_eq_mul, norm_mul, Real.norm_of_nonneg (spaceHeatKernel_nonneg 1 _), Real.norm_eq_abs]
      calc _ ≤ D * Real.exp (-(c * ‖v‖)) * |F v| := mul_le_mul_of_nonneg_right (hD v) (abs_nonneg _)
        _ = D * (Real.exp (-(c * ‖v‖)) * |F v|) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (hweight v) hD0).trans_eq (by ring)
  refine ⟨hlim, (eventually_ge_atTop 1).mono fun R hR => hFi hR, ?_⟩
  rw [integral_heatLaw_eq]
  have ht : Tendsto (fun R => ∫ v, φ R v) atTop (𝓝 (∫ v, spaceHeatKernel 1 v * F v)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun R => (hφm R).aestronglyMeasurable)
      ((eventually_ge_atTop 1).mono fun R hR => Eventually.of_forall (hφb hR)) (hint.const_mul ((|C| + D) * B * 2 ^ 4)) (Eventually.of_forall fun v => ?_)
    have h1 : Tendsto (fun R => scaledSite R (near R v)) atTop (𝓝 v) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun R => norm_nonneg _) ((eventually_ge_atTop 1).mono fun R hR => ?_) tendsto_inv_atTop_zero
      rw [norm_sub_rev]
      exact hclose hR v
    have h2 : Tendsto (fun R : ℝ => |C| * R ^ (-2 : ℝ)) atTop (𝓝 0) := by simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).const_mul |C|
    have h3 : Tendsto (fun R => R ^ 3 * smoothingKernel R (near R v)) atTop (𝓝 (spaceHeatKernel 1 v)) := by
      have h4 := (continuous_heatKernel.tendsto v).comp h1
      have h5 : Tendsto (fun R => R ^ 3 * smoothingKernel R (near R v) - spaceHeatKernel 1 (scaledSite R (near R v))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun R hR => ?_) h2
        refine ((hloc R hR).1 (near R v)).trans ?_
        have h6 : Real.exp (-(c * ‖scaledSite R (near R v)‖)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
        have h7 : 0 ≤ R ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
        calc _ ≤ |C| * R ^ (-2 : ℝ) * Real.exp (-(c * ‖scaledSite R (near R v)‖)) := by gcongr; exact le_abs_self C
          _ ≤ _ := mul_le_of_le_one_right (by positivity) h6
      simpa using h5.add h4
    exact h3.mul ((hF.tendsto v).comp h1)
  refine ht.congr' ((eventually_ge_atTop 1).mono fun R hR => ?_)
  exact (hsum hR).unique (hasSum_latticeHeatLaw R (hFi hR))

end Phi44Eps.Proofs.FixedStationary
