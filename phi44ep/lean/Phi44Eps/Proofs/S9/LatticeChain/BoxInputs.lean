module

public import Phi44Eps.Proofs.S9.LatticeChain.Truncation
import Phi44Eps.Proofs.S5.GrowingSource.BoxLaws
import Phi44Eps.Proofs.S5.GrowingSource.Influence
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Decay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# The free laws in boxes satisfy the hypotheses of the passage to the limit

Paper `paper/phi44eps.tex`, line 3001.
* `influence_boxKernel`, `influence_lattice`: the influence of the source is bounded by the two-point function of the free state, uniformly in the finite sets (Lemma 5.5(iii)).
* `lintegral_abs_le`: the first moments are bounded, uniformly in the finite sets.
* `test_eq_boxLaw`: the identity for the conditional law, for the free law in a finite set.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LatticeChain

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

theorem influence_boxKernel (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {s Λ : Finset Site} (hs : s ⊆ Λ) :
    Influence s Set.univ (fun x z => ENNReal.ofReal (pairMoment (freeState g b J 0) x z)) (boxKernel g b J Λ) := by
  intro k _ k' _ F l hF
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have h1 := GrowingSource.abs_integral_boxLaw_sub_le hgb hJ hs k k' hF
    simp only [Finset.sum_empty] at h1 ⊢
    exact (ENNReal.ofReal_of_nonpos h1).le
  have hl : 0 ≤ l := by
    classical
    have h1 := (abs_nonneg _).trans (hF (Pi.single x₀ 1) 0)
    rwa [Finset.sum_eq_single_of_mem x₀ hx₀ (fun y _ hy => by simp [Pi.single_eq_of_ne hy]), Pi.single_eq_same, Pi.zero_apply, sub_zero, abs_one, mul_one] at h1
  have hG := Sources.pairMoment_boxLaw_nonneg hgb hJ Λ
  have h0 (x z : Site) : 0 ≤ l * pairMoment (boxLaw g b J Λ 0) x z * |k z - k' z| := mul_nonneg (mul_nonneg hl (hG x z)) (abs_nonneg _)
  refine (ENNReal.ofReal_le_ofReal (GrowingSource.abs_integral_boxLaw_sub_le hgb hJ hs k k' hF)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun z _ => h0 x z]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun z _ => h0 x z]
  refine (Finset.sum_le_sum fun z _ => ?_).trans (ENNReal.sum_le_tsum Λ)
  rw [ENNReal.ofReal_mul (mul_nonneg hl (hG x z)), ENNReal.ofReal_mul hl]
  have h1 := ENNReal.ofReal_le_ofReal (Sources.pairMoment_boxLaw_le hgb hJ Λ x z)
  gcongr

theorem influence_lattice (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {G : Set Field} (hE : ∀ k ∈ G, FreeStateExists g b J k) {κ : Kernel Field Field}
    (hκ : ∀ k ∈ G, κ k = freeState g b J k) (s : Finset Site) : Influence s G (fun x z => ENNReal.ofReal (pairMoment (freeState g b J 0) x z)) κ := by
  intro k hk k' hk' F l hF
  rw [hκ k hk, hκ k' hk']
  exact GrowingSource.ofReal_abs_integral_sub_le hgb hJ (hE k hk) (hE k' hk') hF

/-- `E|φ(y)| ≤ 1 + E[φ(y)²]`. -/
theorem lintegral_abs_le {ν : Measure Field} (hν : HasExpMoments ν) {K : ℝ} (hK : ∀ y, pairMoment ν y y ≤ K) (y : Site) :
    ∫⁻ φ, ENNReal.ofReal |φ y| ∂ν ≤ ENNReal.ofReal (1 + K) := by
  have hP := hν.1
  have hi : Integrable (fun φ : Field => φ y * φ y) ν := ((GrowingSource.isLocal_apply y).mul (GrowingSource.isLocal_apply y)).integrable hν
  have h1 (φ : Field) : |φ y| ≤ 1 + φ y * φ y := by nlinarith [abs_mul_abs_self (φ y), sq_nonneg (|φ y| - 1), abs_nonneg (φ y)]
  refine (lintegral_mono fun φ => ENNReal.ofReal_le_ofReal (h1 φ)).trans ?_
  have hi1 : Integrable (fun φ : Field => 1 + φ y * φ y) ν := (integrable_const 1).add hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (.of_forall fun φ => (abs_nonneg _).trans (h1 φ))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ∫ φ : Field, (1 + φ y * φ y) ∂ν = 1 + pairMoment ν y y := by
    rw [integral_add (integrable_const 1) hi, integral_const, probReal_univ, one_smul]
    rfl
  exact h2.trans_le (by linarith [hK y])

/-- Under a free law in `Λ` the field vanishes outside `Λ`. -/
private theorem ae_boxLaw_eq_zero (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) : ∀ᵐ φ ∂boxLaw g b J Λ 0, ∀ y ∉ Λ, φ y = 0 := by
  rw [boxLaw]
  have hS : MeasurableSet {φ : Field | ∀ y ∉ Λ, φ y = 0} := by
    have h1 : {φ : Field | ∀ y ∉ Λ, φ y = 0} = ⋂ y : Site, ⋂ _ : y ∉ Λ, (fun φ : Field => φ y) ⁻¹' {0} := by
      ext φ
      simp
    rw [h1]
    exact MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ => measurable_pi_apply y (measurableSet_singleton 0)
  exact (ae_map_iff (measurable_extendZero Λ).aemeasurable hS).2 (.of_forall fun φ y hy => by simp [extendZero, hy])

variable {T Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ζ : T → Ω → ℝ}

/-- **The conditional law in a finite set**, for test functions. -/
theorem test_eq_boxLaw (hgb : IsFerroParam g b) (J : Site → ℝ) (hG : IsGaussianProcess ζ P) (h0 : ∀ t, ∫ ω, ζ t ω ∂P = 0) (hm : ∀ t, Measurable (ζ t))
    {ι : Site → T} {d : T → Site → ℝ} {D : Site → ℝ} (hd : ∀ t y, ∫ ω, ζ t ω * ζ (ι y) ω ∂P = d t y) (hD : ∀ x y, d (ι x) y = D (x - y)) (Λ : Finset Site)
    {s : Finset Site} {I : Finset T} {L : ℝ} {Ψ : Field × (T → ℝ) → ℝ} (hΨ : IsTest s I L Ψ) :
    ∫ p, Ψ (p.1, fullObs d ζ p.1 p.2) ∂(boxLaw g b J Λ 0).prod P =
      ∫ p, kernelMean (boxKernel g b (J - D) Λ) Ψ (fun w => fullObs d ζ p.1 p.2 (ι w), fullObs d ζ p.1 p.2) ∂(boxLaw g b J Λ 0).prod P := by
  have hP := hG.isProbabilityMeasure
  have hB : IsProbabilityMeasure (boxLaw g b J Λ 0) := (Sources.hasExpMoments_boxLaw hgb.1 b J Λ 0).1
  have hK := isMarkovKernel_boxKernel hgb.1 b (J - D) Λ
  have hO := measurable_observed (d := d) hm Λ
  have hι : Measurable fun (z : T → ℝ) (w : Site) => z (ι w) := Measurable.of_eval fun w => measurable_pi_apply _
  have hae : ∀ᵐ p ∂(boxLaw g b J Λ 0).prod P, fullObs d ζ p.1 p.2 = observed Λ d ζ p.1 p.2 := by
    have h1 : ∀ᵐ p ∂(boxLaw g b J Λ 0).prod P, ∀ y ∉ Λ, p.1 y = 0 := Measure.quasiMeasurePreserving_fst.ae (ae_boxLaw_eq_zero g b J Λ)
    filter_upwards [h1] with p hp
    funext t
    rw [fullObs, observed, tsum_eq_sum fun y hy => by rw [hp y hy, mul_zero]]
  have e1 : ∫ p, Ψ (p.1, fullObs d ζ p.1 p.2) ∂(boxLaw g b J Λ 0).prod P = ∫ p, Ψ (p.1, observed Λ d ζ p.1 p.2) ∂(boxLaw g b J Λ 0).prod P :=
    integral_congr_ae (hae.mono fun p hp => by simp only [hp])
  have e2 : ∫ p, kernelMean (boxKernel g b (J - D) Λ) Ψ (fun w => fullObs d ζ p.1 p.2 (ι w), fullObs d ζ p.1 p.2) ∂(boxLaw g b J Λ 0).prod P =
      ∫ p, kernelMean (boxKernel g b (J - D) Λ) Ψ (fun w => observed Λ d ζ p.1 p.2 (ι w), observed Λ d ζ p.1 p.2) ∂(boxLaw g b J Λ 0).prod P :=
    integral_congr_ae (hae.mono fun p hp => by simp only [hp])
  have hF : Measurable fun q : Field × (T → ℝ) => ENNReal.ofReal (Ψ q) := ENNReal.measurable_ofReal.comp hΨ.measurable
  have hu1 : Measurable fun p : Field × Ω => Ψ (p.1, observed Λ d ζ p.1 p.2) := hΨ.measurable.comp (measurable_fst.prodMk hO)
  have hu2 : Measurable fun p : Field × Ω => kernelMean (boxKernel g b (J - D) Λ) Ψ (fun w => observed Λ d ζ p.1 p.2 (ι w), observed Λ d ζ p.1 p.2) :=
    (measurable_kernelMean hΨ.measurable).comp ((hι.comp hO).prodMk hO)
  have h2 (q : Field × (T → ℝ)) : ENNReal.ofReal (kernelMean (boxKernel g b (J - D) Λ) Ψ q) = ∫⁻ φ', ENNReal.ofReal (Ψ (φ', q.2)) ∂boxLaw g b (J - D) Λ q.1 := by
    have hi : Integrable (fun φ' => Ψ (φ', q.2)) (boxKernel g b (J - D) Λ q.1) :=
      Integrable.of_bound (hΨ.measurable.comp measurable_prodMk_right).aestronglyMeasurable 1 (.of_forall fun φ => abs_le.2 ⟨by linarith [hΨ.nonneg (φ, q.2)], hΨ.le_one _⟩)
    exact ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun φ => hΨ.nonneg _)
  have hu1' : Measurable fun p : Field × Ω => ENNReal.ofReal (Ψ (p.1, observed Λ d ζ p.1 p.2)) := ENNReal.measurable_ofReal.comp hu1
  have hu2' : Measurable fun p : Field × Ω => ENNReal.ofReal (kernelMean (boxKernel g b (J - D) Λ) Ψ (fun w => observed Λ d ζ p.1 p.2 (ι w), observed Λ d ζ p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp hu2
  rw [e1, e2, integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => hΨ.nonneg _) hu1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => kernelMean_nonneg hΨ _) hu2.aestronglyMeasurable, lintegral_prod _ hu1'.aemeasurable,
    lintegral_prod _ hu2'.aemeasurable]
  simp only [h2]
  exact congrArg _ (lintegral_observed hgb.1 b J hG h0 hm hd hD Λ hF)

end Phi44Eps.Proofs.LatticeChain
