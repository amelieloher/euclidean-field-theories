module

public import Phi44Eps.Proofs.S10.Evolution.Mild
import Phi44Eps.Proofs.S10.Evolution.Shift
import Phi44Eps.Proofs.S10.Calculus.Weights
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The integral inequality for the norms (paper, line 3614)

Duhamel's formula is integrated with the weight over the centres. A jump at the length `r` is contracted by `r/R`, so it increases the norm at most by the factor `1 + M r/R` (`moment_jump_le`), and
the excess `M r/R` is integrable with respect to `dr/r`, uniformly in the lengths.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

/-- On `[0,1]` the power of the affine function lies below its secant. (From `Phi44Eps/Proofs/S8/JumpSum/Moments.lean`.) -/
private theorem pow_secant (k : ℕ) {s v : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hv : 0 ≤ v) : (1 + s * v) ^ k ≤ 1 + s * ((1 + v) ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + s * v), pow_succ (1 + v)]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    have h1 : 0 ≤ (1 + v) ^ k - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith only [hv]))
    have h2 : 0 ≤ s * (1 - s) * v * ((1 + v) ^ k - 1) := mul_nonneg (mul_nonneg (mul_nonneg hs (sub_nonneg.2 hs1)) hv) h1
    generalize (1 + v) ^ k = X at h2 ⊢
    refine sub_nonneg.1 (h2.trans_eq ?_)
    ring

private theorem pow_jump_le (k : ℕ) {s v : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hv : 0 ≤ v) : (1 + s * v) ^ k ≤ 1 + s * (1 + v) ^ k :=
  (pow_secant k hs hs1 hv).trans (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hs) 1)

/-- The factor for a jump that is contracted by `s ≤ 1`. -/
private theorem moment_jump_le {Q : Measure Space} [IsProbabilityMeasure Q] {M s : ℝ} (hM : displacementNormOne Q ≤ ENNReal.ofReal M) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫⁻ v, ENNReal.ofReal ((1 + ‖s • v‖) ^ 400) ∂Q ≤ ENNReal.ofReal (1 + s * max M 0) := by
  have h1 (v : Space) : ENNReal.ofReal ((1 + ‖s • v‖) ^ 400) ≤ 1 + ENNReal.ofReal s * ENNReal.ofReal ((1 + ‖v‖) ^ 400) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    exact ENNReal.ofReal_le_ofReal (pow_jump_le 400 hs hs1 (norm_nonneg v))
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_one, measure_univ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_mul hs]
  refine add_le_add_right (mul_le_mul_right ?_ _) 1
  exact hM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

private theorem weight_ne_top {m : ℕ} (a : Fin m → Space) : weight a ≠ ⊤ := by rw [weight_eq]; exact ENNReal.ofReal_ne_top

namespace IsFlow

variable {m : ℕ} {M A R₀ R : ℝ} {p j b : ℝ → ℝ} {Q : ℝ → Measure Space} {μ f : ℝ → SignedMeasure (Fin m → Space)}

private theorem continuous_ratio (h : IsFlow M A R₀ R p j b Q μ f) : Continuous fun r => p r / R := h.p_continuous.div_const R

public theorem ratio_nonneg (h : IsFlow M A R₀ R p j b Q μ f) (r : ℝ) : 0 ≤ p r / R := div_nonneg (h.p_pos r).le h.R_pos.le

public theorem ratio_le_one (h : IsFlow M A R₀ R p j b Q μ f) (r : ℝ) : p r / R ≤ 1 := (div_le_one h.R_pos).2 (h.p_mem r).2

private theorem measurable_sup (hm : 1 ≤ m) (h : IsFlow M A R₀ R p j b Q μ f) {ν : ℝ → SignedMeasure (Fin m → Space)} (hν : IsWeakFamily ν A) :
    Measurable fun x : ℝ × (Fin m → Space) => testSup (dilated p R ν x.1) x.2 := by
  have h1 := measurable_testSup_dilate (μ := ν) hm hν (σ := fun r => p r / R) h.continuous_ratio
  unfold dilated
  exact h1

public theorem measurable_norm (hm : 1 ≤ m) (h : IsFlow M A R₀ R p j b Q μ f) {ν : ℝ → SignedMeasure (Fin m → Space)} (hν : IsWeakFamily ν A) :
    Measurable fun r => configNorm (dilated p R ν r) := by
  have := sigmaFinite_pinnedVolume m
  simp only [configNorm_eq]
  have h1 : Measurable fun x : ℝ × (Fin m → Space) => weight x.2 * testSup (dilated p R ν x.1) x.2 := (measurable_weight.comp measurable_snd).mul (h.measurable_sup hm hν)
  exact h1.lintegral_prod_right'

private theorem continuous_single_smul {σ : ℝ → ℝ} (hσ : Continuous σ) (i : Fin m) :
    Continuous fun x : (ℝ × (Fin m → Space)) × Space => (Pi.single i (-(σ x.1.1 • x.2)) : Fin m → Space) := by
  have h1 : Continuous fun x : (ℝ × (Fin m → Space)) × Space => -(σ x.1.1 • x.2) := ((hσ.comp (continuous_fst.comp continuous_fst)).smul continuous_snd).neg
  exact (continuous_single (A := fun _ : Fin m => Space) i).comp h1

private theorem measurable_shift {σ : ℝ → ℝ} (hσ : Continuous σ) (i : Fin m) :
    Measurable fun x : (ℝ × (Fin m → Space)) × Space => (x.1.1, x.1.2 + (Pi.single i (-(σ x.1.1 • x.2)) : Fin m → Space)) := by
  have h2 : Continuous fun x : (ℝ × (Fin m → Space)) × Space => x.1.2 + (Pi.single i (-(σ x.1.1 • x.2)) : Fin m → Space) :=
    (continuous_snd.comp continuous_fst).add (continuous_single_smul hσ i)
  exact (measurable_fst.comp measurable_fst).prodMk h2.measurable

private theorem measurable_comp_shift {T : ℝ → (Fin m → Space) → ℝ≥0∞} (hT : Measurable fun x : ℝ × (Fin m → Space) => T x.1 x.2) {σ : ℝ → ℝ} (hσ : Continuous σ) (i : Fin m) :
    Measurable fun x : (ℝ × (Fin m → Space)) × Space => T x.1.1 (x.1.2 + (Pi.single i (-(σ x.1.1 • x.2)) : Fin m → Space)) :=
  hT.comp (measurable_shift hσ i)

private theorem measurable_displaced (hm : 1 ≤ m) (h : IsFlow M A R₀ R p j b Q μ f) (i : Fin m) :
    Measurable fun x : (ℝ × (Fin m → Space)) × Space => testSup (dilated p R μ x.1.1) (x.1.2 + Pi.single i (-((p x.1.1 / R) • x.2))) := by
  exact measurable_comp_shift (T := fun r => testSup (dilated p R μ r)) (h.measurable_sup hm h.weak) h.continuous_ratio i

private theorem measurable_flowSource (hm : 1 ≤ m) (h : IsFlow M A R₀ R p j b Q μ f) : Measurable fun x : ℝ × (Fin m → Space) => flowSource p j Q μ f R x.1 x.2 := by
  let κ : ProbabilityTheory.Kernel ℝ Space := ⟨Q, measurable_of_weak h.prob h.law_continuous⟩
  have hκ : ProbabilityTheory.IsMarkovKernel κ := ⟨h.prob⟩
  unfold flowSource
  refine ((h.j_continuous.measurable.comp measurable_fst).ennreal_ofReal.mul (Finset.measurable_fun_sum _ fun i _ => ?_)).add (h.measurable_sup hm h.forcing)
  exact Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst) (h.measurable_displaced hm i)

private theorem flowSource_add (r : ℝ) (a : Fin m → Space) (x : Space) : flowSource p j Q μ f R r (fun i => a i + x) = flowSource p j Q μ f R r a := by
  have e (d : Fin m → Space) : (fun i => a i + x) + d = fun i => (a + d) i + x := by
    funext i
    simp only [Pi.add_apply]
    abel
  simp only [flowSource, e, testSup_add]

/-- The gain term, integrated with the weight. -/
private theorem lintegral_flowSource_le (hm : 1 ≤ m) (h : IsFlow M A R₀ R p j b Q μ f) (r : ℝ) :
    ∫⁻ a, weight a * flowSource p j Q μ f R r a ∂pinnedVolume m ≤
      ENNReal.ofReal (j r) * (m * (ENNReal.ofReal (1 + p r / R * max M 0) * configNorm (dilated p R μ r))) + configNorm (dilated p R f r) := by
  have := sigmaFinite_pinnedVolume m
  have := h.prob r
  have hi (i : Fin m) : Measurable fun x : (Fin m → Space) × Space => testSup (dilated p R μ r) (x.1 + Pi.single i (-((p r / R) • x.2))) :=
    (h.measurable_displaced hm i).comp (f := fun x : (Fin m → Space) × Space => ((r, x.1), x.2)) (by fun_prop)
  have hw (i : Fin m) : Measurable fun x : (Fin m → Space) × Space => weight x.1 * testSup (dilated p R μ r) (x.1 + Pi.single i (-((p r / R) • x.2))) :=
    (measurable_weight.comp measurable_fst).mul (hi i)
  have h1 (i : Fin m) : ∫⁻ a, weight a * (∫⁻ v, testSup (dilated p R μ r) (a + Pi.single i (-((p r / R) • v))) ∂Q r) ∂pinnedVolume m ≤
      ENNReal.ofReal (1 + p r / R * max M 0) * configNorm (dilated p R μ r) := by
    simp only [← lintegral_const_mul' _ _ (weight_ne_top _)]
    rw [lintegral_lintegral_swap (hw i).aemeasurable]
    refine (lintegral_mono fun v => lintegral_displace_le hm (dilated p R μ r) i ((p r / R) • v)).trans ?_
    have hc : Measurable fun v : Space => ENNReal.ofReal ((1 + ‖(p r / R) • v‖) ^ 400) := by
      have : Continuous fun v : Space => (1 + ‖(p r / R) • v‖) ^ 400 := (continuous_const.add (continuous_const_smul (p r / R)).norm).pow 400
      exact this.measurable.ennreal_ofReal
    rw [lintegral_mul_const _ hc]
    exact mul_le_mul_left (moment_jump_le (h.moment r) (h.ratio_nonneg r) (h.ratio_le_one r)) _
  have hg (i : Fin m) : Measurable fun a : Fin m → Space => weight a * ∫⁻ v, testSup (dilated p R μ r) (a + Pi.single i (-((p r / R) • v))) ∂Q r :=
    measurable_weight.mul (hi i).lintegral_prod_right'
  have e (a : Fin m → Space) : weight a * flowSource p j Q μ f R r a =
      ENNReal.ofReal (j r) * (∑ i, weight a * ∫⁻ v, testSup (dilated p R μ r) (a + Pi.single i (-((p r / R) • v))) ∂Q r) + weight a * testSup (dilated p R f r) a := by
    rw [flowSource, mul_add, ← Finset.mul_sum, mul_left_comm]
  simp only [e]
  rw [lintegral_add_left ((Finset.measurable_fun_sum _ fun i _ => hg i).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun i _ => hg i,
    ← configNorm_eq]
  refine add_le_add (mul_le_mul_right ((Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_) _) le_rfl
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The integral inequality for the norms** of the dilated measures. -/
public theorem norm_mild (hm : 1 ≤ m) (h : IsFlow M A R₀ R p j b Q μ f) {x : ℝ} (hx : x ∈ Icc R₀ R) :
    configNorm (dilated p R μ x) ≤ ENNReal.ofReal (Real.exp (flowExponent m R₀ p j b x)) *
      (configNorm (dilated p R μ R₀) + ∫⁻ r in Ioc R₀ x, ENNReal.ofReal (Real.exp (-flowExponent m R₀ p j b r) / p r) *
        (ENNReal.ofReal (j r) * (m * (ENNReal.ofReal (1 + p r / R * max M 0) * configNorm (dilated p R μ r))) + configNorm (dilated p R f r))) := by
  have := sigmaFinite_pinnedVolume m
  let c : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-flowExponent m R₀ p j b r) / p r)
  have hc : Measurable c := ((Real.continuous_exp.comp h.continuous_exponent.neg).div h.p_continuous fun r => (h.p_pos r).ne').measurable.ennreal_ofReal
  have hK := testSup_le (μ := dilated p R μ x) (K := fun a => ENNReal.ofReal (Real.exp (flowExponent m R₀ p j b x)) *
      (testSup (dilated p R μ R₀) a + ∫⁻ r in Ioc R₀ x, c r * flowSource p j Q μ f R r a)) (fun a y => by simp only [testSup_add, flowSource_add]) fun a q hq => h.mild hm hx hq
  have hS := h.measurable_flowSource hm
  have hS1 : Measurable fun y : (Fin m → Space) × ℝ => weight y.1 * (c y.2 * flowSource p j Q μ f R y.2 y.1) :=
    (measurable_weight.comp measurable_fst).mul ((hc.comp measurable_snd).mul (hS.comp measurable_swap))
  have hS0 : Measurable fun a => weight a * testSup (dilated p R μ R₀) a := measurable_weight.mul (measurable_testSup hm _)
  have e (a : Fin m → Space) : weight a * (ENNReal.ofReal (Real.exp (flowExponent m R₀ p j b x)) * (testSup (dilated p R μ R₀) a + ∫⁻ r in Ioc R₀ x, c r * flowSource p j Q μ f R r a)) =
      ENNReal.ofReal (Real.exp (flowExponent m R₀ p j b x)) * (weight a * testSup (dilated p R μ R₀) a + ∫⁻ r in Ioc R₀ x, weight a * (c r * flowSource p j Q μ f R r a)) := by
    rw [lintegral_const_mul' _ _ (weight_ne_top a), ← mul_add, mul_left_comm]
  rw [configNorm_eq]
  refine (lintegral_mono fun a => mul_le_mul_right (hK a) _).trans ?_
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hS0, ← configNorm_eq, lintegral_lintegral_swap hS1.aemeasurable]
  refine mul_le_mul_right (add_le_add_right (lintegral_mono fun r => ?_) _) _
  dsimp only
  have e2 (a : Fin m → Space) : weight a * (c r * flowSource p j Q μ f R r a) = c r * (weight a * flowSource p j Q μ f R r a) := mul_left_comm _ _ _
  simp only [e2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (h.lintegral_flowSource_le hm r) _

end IsFlow

end Phi44Eps.Proofs.KernelEvolution
