module

public import Phi44Eps.Defs.S10.SignedConfigurations
public import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Evolution.Scaling
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A kernel for dilated measures (paper, proof of Lemma 10.6 (iii), lines 3628–3636)

If the form of a measure `ν` is bounded by `u³ ∫ κ(b,a) s_μ(b) db`, where `κ(b,a)` is the quotient of the weights of `b` and `a` for points `a_i` close to `u b_i` or to `u b_j`, and zero otherwise,
then `‖ν‖ ≤ C ‖μ‖` (`configNorm_dilate_le`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

variable {m : ℕ}

/-- The configurations `a` whose points are close to `u b_i` or to `u b_j`. -/
@[expose] public def Close (u : ℝ) (j : Fin m) (b a : Fin m → Space) : Prop := ∀ i, ‖u • b i - a i‖ ≤ 4 ∨ ‖u • b j - a i‖ ≤ 4

/-- The indicator of `Close`. -/
@[irreducible] public def closeOne (u : ℝ) (j : Fin m) (b a : Fin m → Space) : ℝ≥0∞ := {a | Close u j b a}.indicator 1 a

public theorem closeOne_pos {u : ℝ} {j : Fin m} {b a : Fin m → Space} (h : Close u j b a) : closeOne u j b a = 1 := by
  unfold closeOne
  exact Set.indicator_of_mem h 1

private theorem closeOne_eq (u : ℝ) (j : Fin m) (b : Fin m → Space) : closeOne u j b = {a | Close u j b a}.indicator 1 := by
  unfold closeOne
  rfl

private theorem measurable_closeOne (u : ℝ) (j : Fin m) : Measurable fun p : (Fin m → Space) × (Fin m → Space) => closeOne u j p.1 p.2 := by
  have h : MeasurableSet {p : (Fin m → Space) × (Fin m → Space) | Close u j p.1 p.2} := by
    have : {p : (Fin m → Space) × (Fin m → Space) | Close u j p.1 p.2} = ⋂ i, ({p | ‖u • p.1 i - p.2 i‖ ≤ 4} ∪ {p | ‖u • p.1 j - p.2 i‖ ≤ 4}) := by
      ext
      simp [Close]
    rw [this]
    exact MeasurableSet.iInter fun i => (isClosed_le (by fun_prop) continuous_const).measurableSet.union (isClosed_le (by fun_prop) continuous_const).measurableSet
  have h2 : (fun p : (Fin m → Space) × (Fin m → Space) => closeOne u j p.1 p.2) = {p : (Fin m → Space) × (Fin m → Space) | Close u j p.1 p.2}.indicator 1 := by
    funext p
    rw [closeOne_eq]
    rfl
  rw [h2]
  exact measurable_one.indicator h

private theorem measurable_closeOne_right (u : ℝ) (j : Fin m) (b : Fin m → Space) : Measurable (closeOne u j b) :=
  (measurable_closeOne u j).comp measurable_prodMk_left

private theorem closeOne_add (u : ℝ) (j : Fin m) (b a : Fin m → Space) (x : Space) : closeOne u j (fun i => b i + x) a = closeOne u j b fun i => a i + -(u • x) := by
  have h (y z : Space) : u • (y + x) - z = u • y - (z + -(u • x)) := by rw [smul_add]; abel
  have h2 : Close u j (fun i => b i + x) a ↔ Close u j b fun i => a i + -(u • x) := by simp only [Close, h]
  rw [closeOne_eq, closeOne_eq]
  by_cases hc : Close u j b fun i => a i + -(u • x)
  · rw [Set.indicator_of_mem (show a ∈ {a | Close u j (fun i => b i + x) a} from h2.2 hc), Set.indicator_of_mem (show _ ∈ {a | Close u j b a} from hc)]
    rfl
  · rw [Set.indicator_of_notMem (show a ∉ {a | Close u j (fun i => b i + x) a} from fun h3 => hc (h2.1 h3)), Set.indicator_of_notMem (show _ ∉ {a | Close u j b a} from hc)]

/-- Twice the volume of the ball of radius four. -/
@[irreducible] public def closeVol : ℝ≥0∞ := 2 * volume (Metric.closedBall (0 : Space) 4)

public theorem closeVol_ne_top : closeVol ≠ ⊤ := by
  unfold closeVol
  exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top measure_closedBall_lt_top.ne

private theorem lintegral_closeOne_le (u : ℝ) (j : Fin m) (b : Fin m → Space) : ∫⁻ a, closeOne u j b a ≤ closeVol ^ m := by
  have hS : {a | Close u j b a} = Set.pi Set.univ fun i => Metric.closedBall (u • b i) 4 ∪ Metric.closedBall (u • b j) 4 := by
    ext a
    simp only [Close, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_union, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev (a _)]
  have hv (x : Space) : volume (Metric.closedBall x 4) = volume (Metric.closedBall (0 : Space) 4) := Measure.addHaar_closedBall_center volume x 4
  have h1 (i : Fin m) : volume (Metric.closedBall (u • b i) 4 ∪ Metric.closedBall (u • b j) 4) ≤ closeVol := by
    refine (measure_union_le _ _).trans_eq ?_
    rw [hv (u • b i), hv (u • b j), closeVol, two_mul]
  rw [closeOne_eq, hS, lintegral_indicator_one (MeasurableSet.univ_pi fun i => measurableSet_closedBall.union measurableSet_closedBall), volume_pi_pi]
  refine (Finset.prod_le_prod fun i _ => h1 i).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The kernel in the bounds of the form of a dilated measure. -/
@[irreducible] public def dilationKernel (u : ℝ) (j : Fin m) (b a : Fin m → Space) : ℝ≥0∞ := weight b * closeOne u j b a * (weight a)⁻¹

private theorem weight_ne_zero (a : Fin m → Space) : weight a ≠ 0 := (zero_lt_one.trans_le (one_le_weight a)).ne'

private theorem weight_ne_top (a : Fin m → Space) : weight a ≠ ⊤ := by rw [weight_eq]; exact ENNReal.ofReal_ne_top

public theorem measurable_dilationKernel (u : ℝ) (j : Fin m) (a : Fin m → Space) : Measurable fun b => dilationKernel u j b a := by
  unfold dilationKernel
  exact (measurable_weight.mul ((measurable_closeOne u j).comp (measurable_id.prodMk measurable_const))).mul_const _

/-- `W(b)/W(a)` bounds the kernel from below on close configurations. -/
public theorem le_dilationKernel {u : ℝ} {j : Fin m} {b a : Fin m → Space} (h : Close u j b a) {x : ℝ≥0∞} (hx : x * weight a ≤ weight b) : x ≤ dilationKernel u j b a := by
  rw [dilationKernel, closeOne_pos h, mul_one, ← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (weight_ne_zero a)) (Or.inl (weight_ne_top a))).2 hx

private theorem dilationKernel_add {u : ℝ} (j : Fin m) (b a : Fin m → Space) (x : Space) :
    dilationKernel u j (fun i => b i + x) (fun i => a i + u • x) = dilationKernel u j b a := by
  simp only [dilationKernel, weight_add, closeOne_add, add_neg_cancel_right]

section Norm

variable {u : ℝ} {j : Fin m} {S : (Fin m → Space) → ℝ≥0∞}

private theorem weight_mul_integral (hS : Measurable S) (a : Fin m → Space) :
    weight a * ∫⁻ b, dilationKernel u j b a * S b = ∫⁻ b, weight b * S b * closeOne u j b a := by
  have h0 : Measurable fun b => dilationKernel u j b a * S b := (measurable_dilationKernel u j a).mul hS
  rw [← lintegral_const_mul _ h0]
  refine lintegral_congr fun b => ?_
  calc weight a * (dilationKernel u j b a * S b) = weight a * (weight a)⁻¹ * (weight b * S b * closeOne u j b a) := by rw [dilationKernel]; ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (weight_ne_zero a) (weight_ne_top a), one_mul]

private theorem integral_shift (hu : 0 < u) (g : ℝ≥0∞) (b a : Fin m → Space) :
    ENNReal.ofReal (u ^ 3) * ∫⁻ x : Space, g * closeOne u j (fun i => b i + x) a = ∫⁻ x : Space, g * closeOne u j b fun i => a i + x := by
  have hm1 : Measurable fun x : Space => g * closeOne u j b fun i => a i + -x := ((measurable_closeOne_right u j b).comp (by fun_prop)).const_mul _
  simp only [closeOne_add]
  rw [lintegral_space_smul hu hm1]
  exact lintegral_neg_eq_self fun x : Space => g * closeOne u j b fun i => a i + x

private theorem weight_mul_pinned (hm : 1 ≤ m) (hu : 0 < u) (hS : Measurable S) (hSa : ∀ b (x : Space), S (fun i => b i + x) = S b) (a : Fin m → Space) :
    ENNReal.ofReal (u ^ 3) * (weight a * ∫⁻ b, dilationKernel u j b a * S b) =
      ∫⁻ b, (∫⁻ x : Space, weight b * S b * closeOne u j b fun i => a i + x) ∂pinnedVolume m := by
  have h1 : Measurable fun b => weight b * S b * closeOne u j b a := (measurable_weight.mul hS).mul ((measurable_closeOne u j).comp (measurable_id.prodMk measurable_const))
  have h2 : Measurable fun p : (Fin m → Space) × Space => weight p.1 * S p.1 * closeOne u j (fun i => p.1 i + p.2) a :=
    ((measurable_weight.comp measurable_fst).mul (hS.comp measurable_fst)).mul
      ((measurable_closeOne u j).comp (Measurable.prodMk (f := fun p : (Fin m → Space) × Space => (fun i => p.1 i + p.2 : Fin m → Space)) (by fun_prop) measurable_const))
  rw [weight_mul_integral hS, lintegral_eq_pinned hm h1]
  simp only [weight_add, hSa]
  rw [← lintegral_const_mul _ h2.lintegral_prod_right']
  exact lintegral_congr fun b => integral_shift hu (weight b * S b) b a

private theorem pinned_bound (hm : 1 ≤ m) (hu : 0 < u) (hS : Measurable S) (hSa : ∀ b (x : Space), S (fun i => b i + x) = S b) :
    ∫⁻ a, ENNReal.ofReal (u ^ 3) * (weight a * ∫⁻ b, dilationKernel u j b a * S b) ∂pinnedVolume m ≤ closeVol ^ m * ∫⁻ b, weight b * S b ∂pinnedVolume m := by
  have := sigmaFinite_pinnedVolume m
  simp only [weight_mul_pinned hm hu hS hSa]
  have h3 : Measurable fun p : ((Fin m → Space) × (Fin m → Space)) × Space => weight p.1.2 * S p.1.2 * closeOne u j p.1.2 fun i => p.1.1 i + p.2 := by
    refine ((measurable_weight.comp (measurable_snd.comp measurable_fst)).mul (hS.comp (measurable_snd.comp measurable_fst))).mul ?_
    exact (measurable_closeOne u j).comp (Measurable.prodMk (measurable_snd.comp measurable_fst)
      (g := fun p : ((Fin m → Space) × (Fin m → Space)) × Space => (fun i => p.1.1 i + p.2 : Fin m → Space)) (by fun_prop))
  have h4 : Measurable fun b => weight b * S b := measurable_weight.mul hS
  rw [lintegral_lintegral_swap h3.lintegral_prod_right'.aemeasurable, ← lintegral_const_mul _ h4]
  refine lintegral_mono fun b => ?_
  dsimp only
  rw [← lintegral_eq_pinned (G := fun a => weight b * S b * closeOne u j b a) hm ((measurable_closeOne_right u j b).const_mul _),
    lintegral_const_mul _ (measurable_closeOne_right u j b), mul_comm]
  exact mul_le_mul_left (lintegral_closeOne_le u j b) _

end Norm

/-- **The norm of a dilated measure**, if its form is bounded by an integral with `dilationKernel`. -/
public theorem configNorm_dilate_le (hm : 1 ≤ m) (j : Fin m) (μ ν : SignedMeasure (Fin m → Space)) {u : ℝ} (hu : 0 < u) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ∀ a q, (∀ i, IsUnitTest (a i) (q i)) → ‖configForm ν q‖ₑ ≤ ENNReal.ofReal (u ^ 3) * (B * ∫⁻ b, dilationKernel u j b a * testSup μ b)) :
    configNorm ν ≤ B * (closeVol ^ m * configNorm μ) := by
  have hS := measurable_testSup hm μ
  let K : (Fin m → Space) → ℝ≥0∞ := fun a => ENNReal.ofReal (u ^ 3) * (B * ∫⁻ b, dilationKernel u j b a * testSup μ b)
  have hK : ∀ a, testSup ν a ≤ K a := by
    refine testSup_le (fun a x => ?_) h
    simp only [K]
    congr 2
    rw [← lintegral_add_right_eq_self _ fun _ : Fin m => u⁻¹ • x]
    refine lintegral_congr fun b => ?_
    have h1 := dilationKernel_add (u := u) j b a (u⁻¹ • x)
    rw [smul_inv_smul₀ hu.ne'] at h1
    exact congrArg₂ (· * ·) h1 (testSup_add μ b _)
  rw [configNorm_eq, configNorm_eq]
  calc _ ≤ ∫⁻ a, B * (ENNReal.ofReal (u ^ 3) * (weight a * ∫⁻ b, dilationKernel u j b a * testSup μ b)) ∂pinnedVolume m :=
        lintegral_mono fun a => (mul_le_mul_right (hK a) _).trans_eq (by simp only [K]; ring)
    _ = B * ∫⁻ a, ENNReal.ofReal (u ^ 3) * (weight a * ∫⁻ b, dilationKernel u j b a * testSup μ b) ∂pinnedVolume m := lintegral_const_mul' _ _ hB
    _ ≤ _ := mul_le_mul_right (pinned_bound hm hu hS (testSup_add μ)) _

end Phi44Eps.Proofs.KernelEvolution
