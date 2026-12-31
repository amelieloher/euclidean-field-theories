module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.Foundations.Convexity.LaplaceLogConvex
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.SHF.KernelLimit.MomentsBound
import KPZ.Proofs.SHF.KernelLimit.FunctionsForms
import KPZ.Proofs.SHF.KernelLimit.FunctionsPositive
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.Round

/-!
# Lemma 2.3(c) of the SHF paper, first part: the smoothed kernels of a limit point

Source: `paper-shf/sections/02-setting.tex:153-154` (statement) and `:164-166` (proof): "The
limit is finite (its mean is finite at countably many arguments, and the convexity below extends
the finiteness to all arguments) and it is positive ... `log K + (|x|²+|y|²)/(2b)` is the
logarithm of an integral of exponentials of affine functions of `(x, y)`, hence convex."

For a measure `μ` on pairs of points and `b > 0`, `gaussLaplace b μ w = ∫ e^{gaussLog b w z} μ(dz)`
with the affine function `gaussLog b w z = log(p_b(z₁ - w₁) p_b(w₂ - z₂)) + (|w₁|²+|w₂|²)/(2b)` of
`w`; so `gaussLaplace b μ w = e^{(|w₁|²+|w₂|²)/(2b)} K_μ(w)` with the smoothed kernel `K_μ`. By
Hölder (`Foundations.laplaceLogConvex`) the set where `gaussLaplace` is finite is convex, so
finiteness at the integer points of `ℝ⁴` gives finiteness everywhere, and `log gaussLaplace` is
convex. Positivity everywhere follows from `μ ≠ 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF

/-- The four real coordinates of a pair of points of the plane (a copy of
`KernelEstimates.endpointCoordinates`). -/
@[expose] public noncomputable def pairCoords : (Fin 4 → ℝ) →ₗ[ℝ] Plane × Plane where
  toFun w := (WithLp.toLp 2 (fun i : Fin 2 => w (i.castAdd 2)),
    WithLp.toLp 2 (fun i : Fin 2 => w (i.natAdd 2)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public theorem pairCoords_surjective : Function.Surjective pairCoords := by
  intro z
  refine ⟨Fin.append (fun i => z.1 i) (fun i => z.2 i), ?_⟩
  apply Prod.ext
  · apply WithLp.ofLp_injective
    funext i
    exact Fin.append_left _ _ i
  · apply WithLp.ofLp_injective
    funext i
    exact Fin.append_right _ _ i

/-- The integer points of `ℝ⁴` as pairs of points of the plane. -/
@[expose] public noncomputable def gridPoint (m : Fin 4 → ℤ) : Plane × Plane :=
  pairCoords fun i => (m i : ℝ)

/-- The exponent `log(p_b(z₁ - w₁) p_b(w₂ - z₂)) + (|w₁|²+|w₂|²)/(2b)`, affine in `w`. -/
private noncomputable def gaussLog (b : ℝ) (w z : Plane × Plane) : ℝ :=
  Real.log (heatKernel b (z.1 - w.1) * heatKernel b (w.2 - z.2)) +
    (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / (2 * b)

/-- The smoothed kernel `K_μ(w) = ∫ p_b(z₁ - w₁) p_b(w₂ - z₂) μ(dz)`. -/
private noncomputable def gaussKernel (b : ℝ) (μ : Measure (Plane × Plane)) (w : Plane × Plane) :
    ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (heatKernel b (z.1 - w.1) * heatKernel b (w.2 - z.2)) ∂μ

/-- The Laplace transform `∫ e^{gaussLog b w z} μ(dz)`. -/
private noncomputable def gaussLaplace (b : ℝ) (μ : Measure (Plane × Plane)) (w : Plane × Plane) :
    ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Real.exp (gaussLog b w z)) ∂μ

variable {b : ℝ}

private theorem log_heatKernel (hb : 0 < b) (u : Plane) :
    Real.log (heatKernel b u) = -Real.log (2 * Real.pi * b) - ‖u‖ ^ 2 / (2 * b) := by
  rw [heatKernel, Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_pos _).ne', Real.log_inv,
    Real.log_exp]
  ring

private theorem gaussLog_eq (hb : 0 < b) (w z : Plane × Plane) :
    gaussLog b w z = (-2 * Real.log (2 * Real.pi * b) - (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * b)) +
      b⁻¹ * (inner ℝ z.1 w.1 + inner ℝ z.2 w.2) := by
  rw [gaussLog, Real.log_mul (Foundations.HeightHeat.kernel_pos hb _).ne'
    (Foundations.HeightHeat.kernel_pos hb _).ne', log_heatKernel hb, log_heatKernel hb,
    norm_sub_sq_real, norm_sub_sq_real, real_inner_comm w.2 z.2]
  field_simp
  ring

private theorem convexOn_gaussLog (hb : 0 < b) (z : Plane × Plane) :
    ConvexOn ℝ univ fun w => gaussLog b w z := by
  simp_rw [gaussLog_eq hb]
  set c := -2 * Real.log (2 * Real.pi * b) - (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * b)
  refine ⟨convex_univ, fun x _ y _ a a' _ _ hab => le_of_eq ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_add_right,
    real_inner_smul_right, smul_eq_mul]
  linear_combination (-c) * hab

private theorem measurable_gaussLog (w : Plane × Plane) : Measurable (gaussLog b w) := by
  unfold gaussLog heatKernel
  fun_prop

private theorem gaussLaplace_eq (hb : 0 < b) (μ : Measure (Plane × Plane)) (w : Plane × Plane) :
    gaussLaplace b μ w =
      gaussKernel b μ w * ENNReal.ofReal (Real.exp ((‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / (2 * b))) := by
  rw [gaussLaplace, gaussKernel, ← lintegral_mul_const _ (by unfold heatKernel; fun_prop)]
  refine lintegral_congr fun z => ?_
  rw [gaussLog, Real.exp_add, Real.exp_log (mul_pos (Foundations.HeightHeat.kernel_pos hb _)
    (Foundations.HeightHeat.kernel_pos hb _)), ENNReal.ofReal_mul (mul_pos
    (Foundations.HeightHeat.kernel_pos hb _) (Foundations.HeightHeat.kernel_pos hb _)).le]

/-- Positivity: if `μ ≠ 0`, the smoothed kernel is positive everywhere. -/
private theorem gaussKernel_pos (hb : 0 < b) {μ : Measure (Plane × Plane)} (hμ : μ ≠ 0)
    (w : Plane × Plane) : 0 < gaussKernel b μ w := by
  refine pos_iff_ne_zero.2 fun h0 => hμ ?_
  rw [gaussKernel, lintegral_eq_zero_iff (by unfold heatKernel; fun_prop)] at h0
  rw [← Measure.measure_univ_eq_zero]
  refine measure_mono_null (fun z _ => ?_) (ae_iff.1 h0)
  simp only [mem_ofPred_eq, Pi.zero_apply, ENNReal.ofReal_eq_zero, not_le]
  exact mul_pos (Foundations.HeightHeat.kernel_pos hb _) (Foundations.HeightHeat.kernel_pos hb _)

/-- **Hölder**: the Laplace transform at a convex combination. -/
private theorem gaussLaplace_le (hb : 0 < b) (μ : Measure (Plane × Plane)) (x y : Plane × Plane)
    {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hab : a + a' = 1) :
    gaussLaplace b μ (a • x + a' • y) ≤ gaussLaplace b μ x ^ a * gaussLaplace b μ y ^ a' := by
  have h := Foundations.laplaceLogConvex (Plane × Plane) (Plane × Plane) μ (gaussLog b)
    measurable_gaussLog (convexOn_gaussLog hb) x y a' ha' (by linarith)
  rwa [show 1 - a' = a by linarith] at h

/-- **Finiteness everywhere** from finiteness at the integer points of `ℝ⁴`. -/
private theorem gaussLaplace_lt_top (hb : 0 < b) {μ : Measure (Plane × Plane)}
    (hfin : ∀ m : Fin 4 → ℤ, gaussLaplace b μ (gridPoint m) < ⊤)
    (w : Plane × Plane) : gaussLaplace b μ w < ⊤ := by
  set S := {w : Plane × Plane | gaussLaplace b μ w < ⊤}
  have hS : Convex ℝ S := fun x hx y hy a a' ha ha' hab => by
    refine lt_of_le_of_lt (gaussLaplace_le hb μ x y ha ha' hab) (ENNReal.mul_lt_top ?_ ?_)
    · exact ENNReal.rpow_lt_top_of_nonneg ha hx.ne
    · exact ENNReal.rpow_lt_top_of_nonneg ha' hy.ne
  obtain ⟨w₄, rfl⟩ := pairCoords_surjective w
  have hsub : (Set.pi univ fun i => ({(⌊w₄ i⌋ : ℝ), (⌊w₄ i⌋ : ℝ) + 1} : Set ℝ)) ⊆
      pairCoords ⁻¹' S := by
    intro u hu
    have hint : ∀ i, ∃ k : ℤ, u i = k := fun i => by
      rcases hu i (mem_univ i) with h | h
      · exact ⟨_, h⟩
      · exact ⟨⌊w₄ i⌋ + 1, by rw [h]; push_cast; rfl⟩
    choose m hm using hint
    have hu' : u = fun i => (m i : ℝ) := funext hm
    rw [hu']
    exact hfin m
  refine convexHull_min hsub (hS.linear_preimage pairCoords) (mem_convexHull_pi fun i _ => ?_)
  rw [convexHull_pair, segment_eq_Icc (by linarith)]
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

/-- **The logarithm of the Laplace transform is convex** where it is positive and finite. -/
private theorem convexOn_log_gaussLaplace (hb : 0 < b) {μ : Measure (Plane × Plane)}
    (hpos : ∀ w, 0 < gaussLaplace b μ w) (hfin : ∀ w, gaussLaplace b μ w < ⊤) :
    ConvexOn ℝ univ fun w => Real.log (gaussLaplace b μ w).toReal := by
  have hpr (w) : 0 < (gaussLaplace b μ w).toReal := ENNReal.toReal_pos (hpos w).ne' (hfin w).ne
  refine ⟨convex_univ, fun x _ y _ a a' ha ha' hab => ?_⟩
  have h := gaussLaplace_le hb μ x y ha ha' hab
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha
    (hfin x).ne) (ENNReal.rpow_ne_top_of_nonneg ha' (hfin y).ne)) h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hto
  have hlog := Real.log_le_log (hpr (a • x + a' • y)) hto
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpr x) _).ne' (Real.rpow_pos_of_pos (hpr y) _).ne',
    Real.log_rpow (hpr x), Real.log_rpow (hpr y)] at hlog
  exact hlog

/-- **The pathwise statement**: if `μ ≠ 0` and `K_μ` is finite at the integer points, then `K_μ`
is positive and finite everywhere and `log K_μ + (|x|²+|y|²)/(2b)` is convex. -/
private theorem gaussKernel_props (hb : 0 < b) {μ : Measure (Plane × Plane)} (hμ : μ ≠ 0)
    (hfin : ∀ m : Fin 4 → ℤ, gaussKernel b μ (gridPoint m) < ⊤) :
    (∀ w, 0 < gaussKernel b μ w ∧ gaussKernel b μ w < ⊤) ∧
      ConvexOn ℝ univ fun w : Plane × Plane =>
        Real.log (gaussKernel b μ w).toReal + (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / (2 * b) := by
  have hE : ∀ w : Plane × Plane,
      ENNReal.ofReal (Real.exp ((‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / (2 * b))) ≠ ⊤ := fun _ =>
    ENNReal.ofReal_ne_top
  have hE0 : ∀ w : Plane × Plane,
      ENNReal.ofReal (Real.exp ((‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / (2 * b))) ≠ 0 := fun _ =>
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hLfin : ∀ w, gaussLaplace b μ w < ⊤ := gaussLaplace_lt_top hb fun m => by
    rw [gaussLaplace_eq hb]
    exact ENNReal.mul_lt_top (hfin m) (hE _).lt_top
  have hLpos : ∀ w, 0 < gaussLaplace b μ w := fun w => by
    rw [gaussLaplace_eq hb]
    exact ENNReal.mul_pos (gaussKernel_pos hb hμ w).ne' (hE0 w)
  have hKfin : ∀ w, gaussKernel b μ w < ⊤ := fun w => by
    have h := hLfin w
    rw [gaussLaplace_eq hb] at h
    refine lt_top_iff_ne_top.2 fun htop => ?_
    rw [htop, ENNReal.top_mul (hE0 w)] at h
    exact lt_irrefl _ h
  refine ⟨fun w => ⟨gaussKernel_pos hb hμ w, hKfin w⟩, ?_⟩
  convert convexOn_log_gaussLaplace hb hLpos hLfin using 2 with w
  rw [gaussLaplace_eq hb, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_mul (ENNReal.toReal_pos (gaussKernel_pos hb hμ w).ne' (hKfin w).ne).ne'
      (Real.exp_pos _).ne', Real.log_exp]

/-- The smoothed kernel of a flow is `K_μ` for `μ = Z_{s+b,t-b}`. -/
private theorem flowKernel_eq_gaussKernel {Ω : Type*} (Z : Flow Ω) (q : SmoothingTriple)
    (x y : Plane) (ω : Ω) :
    flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω =
      gaussKernel q.1.1 (Z (q.1.2.1 + q.1.1) (q.1.2.2 - q.1.1) ω) (x, y) := by
  rw [flowKernel, ite_eq_left q.2.2, gaussKernel]

/-- **The pathwise statement for a flow**: if `K^{Z,b}_{s,t}(0,0) > 0` and `K^{Z,b}_{s,t}` is finite at
the integer points, then it is positive and finite everywhere and
`log K^{Z,b}_{s,t}(x,y) + (|x|²+|y|²)/(2b)` is convex. -/
public theorem flowKernel_props_of {Ω : Type*} (Z : Flow Ω) (q : SmoothingTriple) (ω : Ω)
    (h0 : 0 < flowKernel Z q.1.1 q.1.2.1 q.1.2.2 0 0 ω)
    (hfin : ∀ m : Fin 4 → ℤ,
      flowKernel Z q.1.1 q.1.2.1 q.1.2.2 (gridPoint m).1 (gridPoint m).2 ω < ⊤) :
    (∀ x y : Plane, 0 < flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω ∧
        flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω < ⊤) ∧
      ConvexOn ℝ Set.univ (fun z : Plane × Plane =>
        Real.log (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω).toReal +
          (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * q.1.1)) := by
  have hμ : Z (q.1.2.1 + q.1.1) (q.1.2.2 - q.1.1) ω ≠ 0 := fun h => by
    rw [flowKernel_eq_gaussKernel, gaussKernel, h, lintegral_zero_measure] at h0
    exact lt_irrefl _ h0
  obtain ⟨h1, h2⟩ := gaussKernel_props q.2.1 hμ fun m => by
    have := hfin m
    rwa [flowKernel_eq_gaussKernel] at this
  refine ⟨fun x y => ?_, ?_⟩
  · rw [flowKernel_eq_gaussKernel]
    exact h1 (x, y)
  · simp_rw [flowKernel_eq_gaussKernel]
    exact h2

/-- **Lemma 2.3(c), first part**, given the mean of limit points ((T4), `LimitMean.Stmt`). -/
public theorem kernelLimit_partFunctions_pathwise (hM : LimitMean.Stmt) (η : Mollifier)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω)
    (hRef : IsRefLimitPoint η P Z) (q : SmoothingTriple) :
    ∀ᵐ ω ∂P, (∀ x y : Plane, 0 < flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω ∧
        flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω < ⊤) ∧
      ConvexOn ℝ Set.univ (fun z : Plane × Plane =>
        Real.log (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω).toReal +
          (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * q.1.1)) := by
  have hmean := hM η Ω P Z hRef (q.1.2.1 + q.1.1) (q.1.2.2 - q.1.1) (by linarith [q.2.2, q.2.1])
  obtain ⟨hZ, v, hv, hv0, N, hconv⟩ := hRef
  have h00 := ae_flowKernel_toReal_pos hM hv hv0 hZ hconv q 0 0
  have hfin : ∀ m : Fin 4 → ℤ, ∀ᵐ ω ∂P, flowKernel Z q.1.1 q.1.2.1 q.1.2.2
      (gridPoint m).1 (gridPoint m).2 ω < ⊤ := fun m =>
    ae_lt_top (measurable_flowKernel_of_isRandomFlow hZ q _ _)
      (by rw [lintegral_flowKernel_of_mean q hmean]; exact ENNReal.ofReal_ne_top)
  rw [← ae_all_iff] at hfin
  filter_upwards [h00, hfin] with ω h0 hm
  exact flowKernel_props_of Z q ω (ENNReal.toReal_pos_iff.1 h0).1 hm

end KPZ.SHF
