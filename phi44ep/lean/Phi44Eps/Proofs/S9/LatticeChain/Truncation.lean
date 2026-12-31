module

public import Phi44Eps.Proofs.S9.LatticeChain.Shift
public import Phi44Eps.Proofs.S9.LatticeChain.Tests
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Truncation of the observations and of the source

Paper `paper/phi44eps.tex`, line 3001. The observation is `h_t = ζ_t + ∑_y d(t,y) φ(y)` with an infinite sum (`fullObs`), and the conditional law is `κ(h_ι)`, a kernel in the source
`h_ι = (h_{ι w})_w`. Both sides of the identity for the conditional law change little if the sum is restricted to a finite set `B` and the source is replaced by zero outside a finite set `C`.
The errors `errA` and `errB` depend only on bounds for the first moments and on the function `q` that bounds the influence of the source, and not on the law of the field; so they are
uniform in the boxes.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LatticeChain

variable {T Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ζ : T → Ω → ℝ} {ι : Site → T} {d : T → Site → ℝ}

/-- The observations `h_t = ζ_t + ∑_y d(t,y) φ(y)`. -/
@[expose] noncomputable def fullObs (d : T → Site → ℝ) (ζ : T → Ω → ℝ) (φ : Field) (ω : Ω) (t : T) : ℝ := ζ t ω + ∑' y, d t y * φ y

/-- The source `k` on `C`, and zero outside. -/
@[expose] noncomputable def cutTo (C : Finset Site) (k : Field) : Field := fun w => if w ∈ C then k w else 0

/-- `∑_{y ∉ B} d(t,y)`. -/
@[expose] noncomputable def tailSum (d : T → Site → ℝ) (B : Finset Site) (t : T) : ℝ≥0∞ := ∑' y : {y // y ∉ B}, ENNReal.ofReal (d t y)

/-- The mean of a test function in the law `κ(k)` of the field. -/
@[expose] noncomputable def kernelMean (κ : Kernel Field Field) (Ψ : Field × (T → ℝ) → ℝ) (p : Field × (T → ℝ)) : ℝ := ∫ φ', Ψ (φ', p.2) ∂κ p.1

/-- A bound `q` for the influence of the source on the means of Lipschitz functions of the spins in `s`, for sources in `G`. -/
@[expose] def Influence (s : Finset Site) (G : Set Field) (q : Site → Site → ℝ≥0∞) (κ : Kernel Field Field) : Prop :=
  ∀ k ∈ G, ∀ k' ∈ G, ∀ (F : Field → ℝ) (l : ℝ), (∀ φ φ', |F φ - F φ'| ≤ ∑ x ∈ s, l * |φ x - φ' x|) →
    ENNReal.ofReal |∫ φ, F φ ∂κ k - ∫ φ, F φ ∂κ k'| ≤ ∑ x ∈ s, ∑' z : Site, ENNReal.ofReal l * q x z * ENNReal.ofReal |k z - k' z|

/-! ### Measurability -/

private theorem measurable_ofReal_abs {X : Type} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) : Measurable fun x => ENNReal.ofReal |f x| :=
  ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)

private theorem measurable_spin (y : Site) : Measurable fun p : Field × Ω => p.1 y := (measurable_pi_apply y).comp measurable_fst

theorem measurable_fullObs (hm : ∀ t, Measurable (ζ t)) : Measurable fun p : Field × Ω => fullObs d ζ p.1 p.2 :=
  Measurable.of_eval fun t => ((hm t).comp measurable_snd).add
    (StronglyMeasurable.tsum fun y => ((measurable_spin y).const_mul (d t y)).stronglyMeasurable).measurable

theorem measurable_observed (hm : ∀ t, Measurable (ζ t)) (B : Finset Site) : Measurable fun p : Field × Ω => observed B d ζ p.1 p.2 :=
  Measurable.of_eval fun t => ((hm t).comp measurable_snd).add (Finset.measurable_fun_sum _ fun y _ => (measurable_spin y).const_mul (d t y))

theorem measurable_kernelMean {κ : Kernel Field Field} {Ψ : Field × (T → ℝ) → ℝ} (hΨ : Measurable Ψ) [IsMarkovKernel κ] : Measurable (kernelMean κ Ψ) := by
  have h1 : StronglyMeasurable fun q : (Field × (T → ℝ)) × Field => Ψ (q.2, q.1.2) :=
    (hΨ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).stronglyMeasurable
  exact (h1.integral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)).measurable

theorem measurable_cutTo (C : Finset Site) : Measurable (cutTo C) := by
  refine Measurable.of_eval fun w => ?_
  by_cases hw : w ∈ C
  · simp only [cutTo, hw, ite_true]
    exact measurable_pi_apply w
  · simp only [cutTo, hw, ite_false]
    exact measurable_const

/-! ### The means of test functions in a kernel -/

section KernelMean

variable {κ : Kernel Field Field} [IsMarkovKernel κ] {s : Finset Site} {I : Finset T} {L : ℝ} {Ψ : Field × (T → ℝ) → ℝ}

private theorem integrable_test (hΨ : IsTest s I L Ψ) (ρ : Measure Field) [IsProbabilityMeasure ρ] (z : T → ℝ) : Integrable (fun φ => Ψ (φ, z)) ρ :=
  Integrable.of_bound (hΨ.measurable.comp measurable_prodMk_right).aestronglyMeasurable 1 (.of_forall fun φ => abs_le.2 ⟨by linarith [hΨ.nonneg (φ, z)], hΨ.le_one _⟩)

omit [IsMarkovKernel κ] in
theorem kernelMean_nonneg (hΨ : IsTest s I L Ψ) (p : Field × (T → ℝ)) : 0 ≤ kernelMean κ Ψ p := integral_nonneg fun _ => hΨ.nonneg _

theorem kernelMean_le_one (hΨ : IsTest s I L Ψ) (p : Field × (T → ℝ)) : kernelMean κ Ψ p ≤ 1 := by
  have h := integral_mono (integrable_test hΨ (κ p.1) p.2) (integrable_const (1 : ℝ)) fun φ => hΨ.le_one (φ, p.2)
  simpa [kernelMean] using h

theorem abs_kernelMean_sub_obs_le (hΨ : IsTest s I L Ψ) (k : Field) (z z' : T → ℝ) : |kernelMean κ Ψ (k, z) - kernelMean κ Ψ (k, z')| ≤ L * ∑ t ∈ I, |z t - z' t| := by
  rw [kernelMean, kernelMean, ← integral_sub (integrable_test hΨ _ z) (integrable_test hΨ _ z')]
  have h := norm_integral_le_of_norm_le_const (μ := κ k) (f := fun φ => Ψ (φ, z) - Ψ (φ, z')) (C := L * ∑ t ∈ I, |z t - z' t|)
    (.of_forall fun φ => (hΨ.lip (φ, z) (φ, z')).trans_eq (by simp))
  simpa using h

theorem ofReal_abs_kernelMean_sub_le {G : Set Field} {q : Site → Site → ℝ≥0∞} (hκ : Influence s G q κ) (hL : 0 ≤ L) (hΨ : IsTest s I L Ψ) {k k' : Field} (hk : k ∈ G)
    (hk' : k' ∈ G) (z z' : T → ℝ) : ENNReal.ofReal |kernelMean κ Ψ (k, z) - kernelMean κ Ψ (k', z')| ≤
      ENNReal.ofReal L * (∑ t ∈ I, ENNReal.ofReal |z t - z' t| + ∑ x ∈ s, ∑' w, q x w * ENNReal.ofReal |k w - k' w|) := by
  have h1 := ENNReal.ofReal_le_ofReal (abs_kernelMean_sub_obs_le (κ := κ) hΨ k z z')
  have h2 := hκ k hk k' hk' (fun φ => Ψ (φ, z')) L fun φ φ' => (hΨ.lip (φ, z') (φ', z')).trans_eq (by simp [Finset.mul_sum])
  rw [ENNReal.ofReal_mul hL, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _] at h1
  have h3 : |kernelMean κ Ψ (k, z) - kernelMean κ Ψ (k', z')| ≤
      |kernelMean κ Ψ (k, z) - kernelMean κ Ψ (k, z')| + |kernelMean κ Ψ (k, z') - kernelMean κ Ψ (k', z')| := abs_sub_le _ _ _
  refine (ENNReal.ofReal_le_ofReal h3).trans ((ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).trans_le ?_)
  rw [mul_add]
  refine add_le_add h1 (h2.trans_eq ?_)
  simp only [mul_assoc, ENNReal.tsum_mul_left, Finset.mul_sum]

end KernelMean

/-! ### First moments -/

private theorem ofReal_abs_tsum_sub_le (a : Site → ℝ) (B : Finset Site) :
    ENNReal.ofReal |∑' y, a y - ∑ y ∈ B, a y| ≤ ∑' y : {y // y ∉ B}, ENNReal.ofReal |a y| := by
  by_cases ha : Summable a
  · rw [← ha.sum_add_tsum_subtype_compl B, add_sub_cancel_left]
    simpa only [Real.enorm_eq_ofReal_abs] using enorm_tsum_le_tsum_enorm (f := fun y : {y // y ∉ B} => a y)
  · suffices h : ∑' y : {y // y ∉ B}, ENNReal.ofReal |a y| = ⊤ by rw [h]; exact le_top
    by_contra h
    refine ha ((B.summable_compl_iff).1 (Summable.of_abs ?_))
    exact (ENNReal.summable_toReal h).congr fun y => ENNReal.toReal_ofReal (abs_nonneg _)

variable {ν : Measure Field} [IsProbabilityMeasure ν] [IsProbabilityMeasure P] {K₀ K₁ : ℝ≥0∞}

omit [IsProbabilityMeasure ν] in
/-- The mean error of the truncated observation. -/
theorem lintegral_fullObs_sub_le (hd : ∀ t y, 0 ≤ d t y) (hν : ∀ y, ∫⁻ φ, ENNReal.ofReal |φ y| ∂ν ≤ K₁) (B : Finset Site) (t : T) :
    ∫⁻ p, ENNReal.ofReal |fullObs d ζ p.1 p.2 t - observed B d ζ p.1 p.2 t| ∂ν.prod P ≤ K₁ * tailSum d B t := by
  have hm (y : Site) : Measurable fun φ : Field => ENNReal.ofReal |φ y| := measurable_ofReal_abs (measurable_pi_apply y)
  have h1 (p : Field × Ω) : ENNReal.ofReal |fullObs d ζ p.1 p.2 t - observed B d ζ p.1 p.2 t| ≤ ∑' y : {y // y ∉ B}, ENNReal.ofReal (d t y) * ENNReal.ofReal |p.1 y| := by
    rw [fullObs, observed, add_sub_add_left_eq_sub]
    refine (ofReal_abs_tsum_sub_le _ B).trans_eq (tsum_congr fun y => ?_)
    rw [abs_mul, abs_of_nonneg (hd t y), ENNReal.ofReal_mul (hd t y)]
  refine (lintegral_mono h1).trans ?_
  have hm' (y : Site) : Measurable fun p : Field × Ω => ENNReal.ofReal |p.1 y| := measurable_ofReal_abs (measurable_spin y)
  rw [lintegral_tsum fun y : {y // y ∉ B} => ((hm' y).const_mul _).aemeasurable, tailSum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [lintegral_const_mul _ (hm' y), mul_comm]
  refine mul_le_mul_left ?_ _
  have h2 := lintegral_map (μ := ν.prod P) (hm y) measurable_fst
  rw [← Measure.fst, Measure.fst_prod] at h2
  exact h2.symm.trans_le (hν y)

/-- The first moments of the observations. -/
theorem lintegral_fullObs_le (hd : ∀ t y, 0 ≤ d t y) (hm : ∀ t, Measurable (ζ t)) (hν : ∀ y, ∫⁻ φ, ENNReal.ofReal |φ y| ∂ν ≤ K₁)
    (hζ : ∀ t, ∫⁻ ω, ENNReal.ofReal |ζ t ω| ∂P ≤ K₀) (t : T) :
    ∫⁻ p, ENNReal.ofReal |fullObs d ζ p.1 p.2 t| ∂ν.prod P ≤ K₀ + K₁ * ∑' y, ENNReal.ofReal (d t y) := by
  have hz : Measurable fun ω => ENNReal.ofReal |ζ t ω| := measurable_ofReal_abs (hm t)
  have h1 (p : Field × Ω) : ENNReal.ofReal |fullObs d ζ p.1 p.2 t| ≤ ENNReal.ofReal |ζ t p.2| + ENNReal.ofReal |fullObs d ζ p.1 p.2 t - observed ∅ d ζ p.1 p.2 t| := by
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : fullObs d ζ p.1 p.2 t = ζ t p.2 + (fullObs d ζ p.1 p.2 t - observed ∅ d ζ p.1 p.2 t) := by simp [observed]
    exact (congrArg _ h2).trans_le (abs_add_le _ _)
  refine (lintegral_mono h1).trans ?_
  have hz' : Measurable fun p : Field × Ω => ENNReal.ofReal |ζ t p.2| := hz.comp measurable_snd
  rw [lintegral_add_left hz']
  have h2 := lintegral_map (μ := ν.prod P) hz measurable_snd
  rw [← Measure.snd, Measure.snd_prod] at h2
  refine add_le_add (h2.symm.trans_le (hζ t)) ((lintegral_fullObs_sub_le hd hν ∅ t).trans ?_)
  have h3 : tailSum d ∅ t ≤ ∑' y, ENNReal.ofReal (d t y) := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun y => ENNReal.ofReal (d t y)
  exact mul_le_mul_right h3 _

/-! ### The two comparisons -/

/-- The error of the truncation in the mean of a test function. -/
@[expose] noncomputable def errA (K₁ : ℝ≥0∞) (d : T → Site → ℝ) (I : Finset T) (L : ℝ) (B : Finset Site) : ℝ≥0∞ := ENNReal.ofReal L * ∑ t ∈ I, K₁ * tailSum d B t

/-- The error of the two truncations in the mean of a conditional mean. -/
@[expose] noncomputable def errB (K₁ K₂ : ℝ≥0∞) (d : T → Site → ℝ) (ι : Site → T) (q : Site → Site → ℝ≥0∞) (s : Finset Site) (I : Finset T) (L : ℝ) (C B : Finset Site) :
    ℝ≥0∞ := ENNReal.ofReal L * (∑ t ∈ I, K₁ * tailSum d B t + ∑ x ∈ s, ∑' w, q x w * if w ∈ C then K₁ * tailSum d B (ι w) else K₂)

private theorem ofReal_abs_integral_sub_le {X : Type} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ] {f f' : X → ℝ} (hf : Measurable f) (hf' : Measurable f')
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (h0' : ∀ x, 0 ≤ f' x) (h1' : ∀ x, f' x ≤ 1) :
    ENNReal.ofReal |∫ x, f x ∂ρ - ∫ x, f' x ∂ρ| ≤ ∫⁻ x, ENNReal.ofReal |f x - f' x| ∂ρ := by
  have hi {u : X → ℝ} (hu : Measurable u) (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1) : Integrable u ρ :=
    Integrable.of_bound hu.aestronglyMeasurable 1 (.of_forall fun x => abs_le.2 ⟨by linarith [h0 x], h1 x⟩)
  rw [← integral_sub (hi hf h0 h1) (hi hf' h0' h1')]
  simpa only [Real.enorm_eq_ofReal_abs] using enorm_integral_le_lintegral_enorm (μ := ρ) fun x => f x - f' x

variable {s : Finset Site} {I : Finset T} {L : ℝ} {Ψ : Field × (T → ℝ) → ℝ}

theorem test_sub_le (hd : ∀ t y, 0 ≤ d t y) (hm : ∀ t, Measurable (ζ t)) (hν : ∀ y, ∫⁻ φ, ENNReal.ofReal |φ y| ∂ν ≤ K₁) (hL : 0 ≤ L) (hΨ : IsTest s I L Ψ) (B : Finset Site) :
    ENNReal.ofReal |∫ p, Ψ (p.1, fullObs d ζ p.1 p.2) ∂ν.prod P - ∫ p, Ψ (p.1, observed B d ζ p.1 p.2) ∂ν.prod P| ≤ errA K₁ d I L B := by
  have hF := measurable_fullObs (d := d) hm
  have hB := measurable_observed (d := d) hm B
  have he (t : T) : Measurable fun p : Field × Ω => ENNReal.ofReal |fullObs d ζ p.1 p.2 t - observed B d ζ p.1 p.2 t| :=
    measurable_ofReal_abs (((measurable_pi_apply t).comp hF).sub ((measurable_pi_apply t).comp hB))
  refine (ofReal_abs_integral_sub_le _ (hΨ.measurable.comp (measurable_fst.prodMk hF)) (hΨ.measurable.comp (measurable_fst.prodMk hB)) (fun _ => hΨ.nonneg _)
    (fun _ => hΨ.le_one _) (fun _ => hΨ.nonneg _) fun _ => hΨ.le_one _).trans ?_
  have h1 (p : Field × Ω) : ENNReal.ofReal |Ψ (p.1, fullObs d ζ p.1 p.2) - Ψ (p.1, observed B d ζ p.1 p.2)| ≤
      ENNReal.ofReal L * ∑ t ∈ I, ENNReal.ofReal |fullObs d ζ p.1 p.2 t - observed B d ζ p.1 p.2 t| := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _, ← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal ((hΨ.lip _ _).trans_eq (by simp))
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun t _ => he t), lintegral_finsetSum _ fun t _ => he t]
  exact mul_le_mul_right (Finset.sum_le_sum fun t _ => lintegral_fullObs_sub_le hd hν B t) _

theorem kernelMean_sub_le {κ : Kernel Field Field} [IsMarkovKernel κ] {G : Set Field} {q : Site → Site → ℝ≥0∞} {K₂ : ℝ≥0∞} (hκ : Influence s G q κ) (hd : ∀ t y, 0 ≤ d t y)
    (hm : ∀ t, Measurable (ζ t)) (hν : ∀ y, ∫⁻ φ, ENNReal.ofReal |φ y| ∂ν ≤ K₁) (hK : ∀ w, ∫⁻ p, ENNReal.ofReal |fullObs d ζ p.1 p.2 (ι w)| ∂ν.prod P ≤ K₂) (hL : 0 ≤ L)
    (hΨ : IsTest s I L Ψ) (C B : Finset Site) (hC : ∀ k, cutTo C k ∈ G) (hG : ∀ᵐ p ∂ν.prod P, (fun w => fullObs d ζ p.1 p.2 (ι w)) ∈ G) :
    ENNReal.ofReal |∫ p, kernelMean κ Ψ (fun w => fullObs d ζ p.1 p.2 (ι w), fullObs d ζ p.1 p.2) ∂ν.prod P -
      ∫ p, kernelMean κ Ψ (cutTo C fun w => observed B d ζ p.1 p.2 (ι w), observed B d ζ p.1 p.2) ∂ν.prod P| ≤ errB K₁ K₂ d ι q s I L C B := by
  have hF := measurable_fullObs (d := d) hm
  have hB := measurable_observed (d := d) hm B
  have hι : Measurable fun (z : T → ℝ) (w : Site) => z (ι w) := Measurable.of_eval fun w => measurable_pi_apply _
  have hM := measurable_kernelMean (κ := κ) hΨ.measurable
  have hc := (measurable_cutTo C).comp (hι.comp hB)
  have he (t : T) : Measurable fun p : Field × Ω => ENNReal.ofReal |fullObs d ζ p.1 p.2 t - observed B d ζ p.1 p.2 t| :=
    measurable_ofReal_abs (((measurable_pi_apply t).comp hF).sub ((measurable_pi_apply t).comp hB))
  have he' (w : Site) : Measurable fun p : Field × Ω => ENNReal.ofReal |fullObs d ζ p.1 p.2 (ι w) - cutTo C (fun w => observed B d ζ p.1 p.2 (ι w)) w| :=
    measurable_ofReal_abs (((measurable_pi_apply _).comp hF).sub ((measurable_pi_apply w).comp hc))
  refine (ofReal_abs_integral_sub_le _ (hM.comp ((hι.comp hF).prodMk hF)) (hM.comp (hc.prodMk hB)) (fun _ => kernelMean_nonneg hΨ _) (fun _ => kernelMean_le_one hΨ _)
    (fun _ => kernelMean_nonneg hΨ _) fun _ => kernelMean_le_one hΨ _).trans ?_
  refine (lintegral_mono_ae (hG.mono fun p hp => ofReal_abs_kernelMean_sub_le hκ hL hΨ hp (hC fun w => observed B d ζ p.1 p.2 (ι w)) (fullObs d ζ p.1 p.2)
    (observed B d ζ p.1 p.2))).trans ?_
  have hs1 : Measurable fun p : Field × Ω => ∑ t ∈ I, ENNReal.ofReal |fullObs d ζ p.1 p.2 t - observed B d ζ p.1 p.2 t| := Finset.measurable_fun_sum _ fun t _ => he t
  have hs2 (x : Site) : Measurable fun p : Field × Ω => ∑' w, q x w * ENNReal.ofReal |fullObs d ζ p.1 p.2 (ι w) - cutTo C (fun w => observed B d ζ p.1 p.2 (ι w)) w| :=
    Measurable.tsum fun w => (he' w).const_mul _
  have hs3 := Finset.measurable_fun_sum s fun x _ => hs2 x
  rw [lintegral_const_mul _ (hs1.fun_add hs3), lintegral_add_left hs1, lintegral_finsetSum _ fun t _ => he t,
    lintegral_finsetSum _ fun x _ => hs2 x, errB]
  refine mul_le_mul_right (add_le_add (Finset.sum_le_sum fun t _ => lintegral_fullObs_sub_le hd hν B t) (Finset.sum_le_sum fun x _ => ?_)) _
  rw [lintegral_tsum fun w => ((he' w).const_mul _).aemeasurable]
  refine ENNReal.tsum_le_tsum fun w => ?_
  rw [lintegral_const_mul _ (he' w)]
  refine mul_le_mul_right ?_ _
  by_cases hw : w ∈ C
  · simp only [cutTo, hw, ite_true]
    exact lintegral_fullObs_sub_le hd hν B (ι w)
  · simp only [cutTo, hw, ite_false, sub_zero]
    exact hK w

/-! ### The errors tend to zero -/

private theorem tendsto_tailSum (hs : ∀ t, ∑' y, ENNReal.ofReal (d t y) ≠ ⊤) (t : T) : Tendsto (fun B : Finset Site => tailSum d B t) atTop (𝓝 0) :=
  ENNReal.tendsto_tsum_compl_atTop_zero (hs t)

private theorem tendsto_sum_tail (hs : ∀ t, ∑' y, ENNReal.ofReal (d t y) ≠ ⊤) (hK : K₁ ≠ ⊤) (I : Finset T) :
    Tendsto (fun B : Finset Site => ∑ t ∈ I, K₁ * tailSum d B t) atTop (𝓝 0) := by
  have h := tendsto_finsetSum I fun t _ => ENNReal.Tendsto.const_mul (tendsto_tailSum hs t) (Or.inr hK)
  simpa using h

theorem tendsto_errA (hs : ∀ t, ∑' y, ENNReal.ofReal (d t y) ≠ ⊤) (hK : K₁ ≠ ⊤) (I : Finset T) (L : ℝ) : Tendsto (errA K₁ d I L) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (tendsto_sum_tail hs hK I) (Or.inr (ENNReal.ofReal_ne_top (r := L)))
  rwa [mul_zero] at h

/-- First the set `C` is chosen, and then `B`. -/
theorem exists_errB_le (hs : ∀ t, ∑' y, ENNReal.ofReal (d t y) ≠ ⊤) (hK : K₁ ≠ ⊤) {K₂ : ℝ≥0∞} (hK₂ : K₂ ≠ ⊤) {q : Site → Site → ℝ≥0∞} (hq : ∀ x, ∑' w, q x w ≠ ⊤)
    (ι : Site → T) (s : Finset Site) (I : Finset T) (L : ℝ) {η : ℝ≥0∞} (hη : 0 < η) : ∃ C : Finset Site, ∀ᶠ B in atTop, errB K₁ K₂ d ι q s I L C B < η := by
  have h1 : Tendsto (fun C : Finset Site => ENNReal.ofReal L * ∑ x ∈ s, (∑' w : {w // w ∉ C}, q x w) * K₂) atTop (𝓝 0) := by
    have h := tendsto_finsetSum s fun x _ => ENNReal.Tendsto.mul_const (ENNReal.tendsto_tsum_compl_atTop_zero (hq x)) (Or.inr hK₂)
    have h' := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := L)))
    simpa using h'
  obtain ⟨C, hC⟩ := (h1.eventually_lt_const hη).exists
  refine ⟨C, ?_⟩
  have hqx (x w : Site) : q x w ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top (hq x) w
  have h2 : Tendsto (fun B : Finset Site => ENNReal.ofReal L * (∑ t ∈ I, K₁ * tailSum d B t + ∑ x ∈ s, (∑ w ∈ C, q x w * (K₁ * tailSum d B (ι w)) + (∑' w : {w // w ∉ C}, q x w) * K₂)))
      atTop (𝓝 (ENNReal.ofReal L * (0 + ∑ x ∈ s, (∑ w ∈ C, q x w * (K₁ * 0) + (∑' w : {w // w ∉ C}, q x w) * K₂)))) := by
    refine ENNReal.Tendsto.const_mul ((tendsto_sum_tail hs hK I).add (tendsto_finsetSum s fun x _ => Tendsto.add (tendsto_finsetSum C fun w _ => ?_) tendsto_const_nhds))
      (Or.inr ENNReal.ofReal_ne_top)
    exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (tendsto_tailSum hs (ι w)) (Or.inr hK)) (Or.inr (hqx x w))
  simp only [mul_zero, Finset.sum_const_zero, zero_add] at h2
  refine (h2.eventually_lt_const hC).mono fun B hB => (le_of_eq ?_).trans_lt hB
  rw [errB]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← ENNReal.sum_add_tsum_compl C, ← ENNReal.tsum_mul_right]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w hw => by rw [ite_eq_left hw]) (tsum_congr fun w => ?_)
  have hw : (w : Site) ∉ C := fun h => w.2 h
  simp only [hw, ite_false]

end Phi44Eps.Proofs.LatticeChain
