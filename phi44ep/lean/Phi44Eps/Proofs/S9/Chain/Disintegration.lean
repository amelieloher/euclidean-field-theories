module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Conditional laws given by a kernel

Paper `paper/phi44eps.tex`, lines 2984 and 2991. Let `Y` have the law `κ_k` given `K = k`, for a Markov kernel `κ`.
* `condExp_kernel`: the conditional expectation given `K` is the integral against `κ_K`.
* `map_prod_coarse`: "the coarser observations contain no further information". If `Z` is independent of `(Y, K)`, then `Y` has the law `κ_K` also given any `W = Ψ(K, Z)` from
  which `K` can be read.
* `conditionalCovariance`: the mean of the covariance under `κ_k` is `E[F F'] - E[E[F | K] E[F' | K]]`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Chain

variable {Ω E K G T : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace K] [MeasurableSpace G] [MeasurableSpace T] {P : Measure Ω}
  [IsProbabilityMeasure P] {κ : Kernel K E} [IsMarkovKernel κ] {Y : Ω → E} {k : Ω → K}

theorem condExp_kernel [StandardBorelSpace E] [Nonempty E] (hk : Measurable k) (hY : Measurable Y) (h : P.map (fun ω => (k ω, Y ω)) = P.map k ⊗ₘ κ) {F : E → ℝ}
    (hF : Measurable F) (hi : Integrable (fun ω => F (Y ω)) P) :
    P[fun ω => F (Y ω) | MeasurableSpace.comap k inferInstance] =ᵐ[P] fun ω => ∫ y, F y ∂κ (k ω) := by
  refine (condExp_ae_eq_integral_condDistrib hk hY.aemeasurable hF.stronglyMeasurable hi).trans ?_
  filter_upwards [ae_of_ae_map hk.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd hk.aemeasurable hY.aemeasurable h)] with ω hω
  rw [hω]

theorem map_prod_coarse {Z : Ω → G} (hk : Measurable k) (hY : Measurable Y) (hZ : Measurable Z) (h : P.map (fun ω => (k ω, Y ω)) = P.map k ⊗ₘ κ)
    (hi : IndepFun (fun ω => (Y ω, k ω)) Z P) {Ψ : K × G → T} (hΨ : Measurable Ψ) {e : T → K} (he : Measurable e) (heΨ : ∀ ω, e (Ψ (k ω, Z ω)) = k ω) :
    P.map (fun ω => (Ψ (k ω, Z ω), Y ω)) = P.map (fun ω => Ψ (k ω, Z ω)) ⊗ₘ κ.comap e he := by
  have hW : Measurable fun ω => Ψ (k ω, Z ω) := hΨ.comp (hk.prodMk hZ)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hκf : Measurable fun w => ∫⁻ y, f (w, y) ∂κ.comap e he w := hf.lintegral_kernel_prod_right'
  rw [Measure.lintegral_compProd hf, lintegral_map hf (hW.prodMk hY), lintegral_map hκf hW]
  simp only [Kernel.comap_apply, heΨ]
  -- the integral over the law of `((Y, k), Z)`, a product
  have hprod := hi.map_prod_eq_prod_map_map (hY.prodMk hk).aemeasurable hZ.aemeasurable
  have hsplit (u : (E × K) × G → ℝ≥0∞) (hu : Measurable u) : ∫⁻ ω, u ((Y ω, k ω), Z ω) ∂P = ∫⁻ z, ∫⁻ ω, u ((Y ω, k ω), z) ∂P ∂P.map Z := by
    rw [← lintegral_map hu ((hY.prodMk hk).prodMk hZ), hprod, lintegral_prod_symm' _ hu]
    refine lintegral_congr fun z => ?_
    exact lintegral_map (hu.comp measurable_prodMk_right) (hY.prodMk hk)
  have hu1 : Measurable fun q : (E × K) × G => f (Ψ (q.1.2, q.2), q.1.1) := hf.comp ((hΨ.comp (by fun_prop)).prodMk (by fun_prop))
  have hg : Measurable fun q : K × G => ∫⁻ y, f (Ψ q, y) ∂κ q.1 := by
    have h1 : Measurable fun q : (K × G) × E => f (Ψ q.1, q.2) := hf.comp ((hΨ.comp measurable_fst).prodMk measurable_snd)
    exact h1.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
  have hu2 : Measurable fun q : (E × K) × G => ∫⁻ y, f (Ψ (q.1.2, q.2), y) ∂κ q.1.2 := hg.comp (g := fun q : K × G => ∫⁻ y, f (Ψ q, y) ∂κ q.1) (by fun_prop : Measurable fun q : (E × K) × G => (q.1.2, q.2))
  rw [hsplit _ hu1, hsplit _ hu2]
  refine lintegral_congr fun z => ?_
  have h2 : Measurable fun q : K × E => f (Ψ (q.1, z), q.2) := hf.comp ((hΨ.comp (by fun_prop)).prodMk (by fun_prop))
  have h3 : Measurable fun x : K => ∫⁻ y, f (Ψ (x, z), y) ∂κ x := h2.lintegral_kernel_prod_right'
  rw [← lintegral_map h2 (hk.prodMk hY), h, Measure.lintegral_compProd h2, lintegral_map h3 hk]

/-- The conditional covariance of two functions of `Y` in `L²`. -/
theorem conditionalCovariance [StandardBorelSpace E] [Nonempty E] (hk : Measurable k) (hY : Measurable Y) (h : P.map (fun ω => (k ω, Y ω)) = P.map k ⊗ₘ κ) {F F' : E → ℝ}
    (hF : Measurable F) (hF' : Measurable F') (hL : MemLp F 2 (P.map Y)) (hL' : MemLp F' 2 (P.map Y)) :
    (∀ᵐ x ∂P.map k, MemLp F 2 (κ x) ∧ MemLp F' 2 (κ x)) ∧ Integrable (fun x => cov[F, F'; κ x]) (P.map k) ∧
      ∫ x, cov[F, F'; κ x] ∂P.map k = ∫ ω, F (Y ω) * F' (Y ω) ∂P -
        ∫ ω, (P[fun ω => F (Y ω) | MeasurableSpace.comap k inferInstance]) ω * (P[fun ω => F' (Y ω) | MeasurableSpace.comap k inferInstance]) ω ∂P := by
  have hPk : IsProbabilityMeasure (P.map k) := (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2 inferInstance
  have hY2 {F : E → ℝ} (hF : Measurable F) (hL : MemLp F 2 (P.map Y)) : MemLp (fun ω => F (Y ω)) 2 P := (memLp_map_measure_iff hF.aestronglyMeasurable hY.aemeasurable).1 hL
  have hc {u : E → ℝ} (hu : Measurable u) (hi : Integrable (fun ω => u (Y ω)) P) : Integrable (fun p : K × E => u p.2) (P.map k ⊗ₘ κ) := by
    rw [← h]
    exact (integrable_map_measure (hu.comp measurable_snd).aestronglyMeasurable (hk.prodMk hY).aemeasurable).2 hi
  have hm {F : E → ℝ} (hF : Measurable F) (hL : MemLp F 2 (P.map Y)) : ∀ᵐ x ∂P.map k, MemLp F 2 (κ x) := by
    have h1 := ((Measure.integrable_compProd_iff (hF.pow_const 2 |>.comp measurable_snd).aestronglyMeasurable).1 (hc (hF.pow_const 2) (hY2 hF hL).integrable_sq)).1
    filter_upwards [h1] with x hx
    exact (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 hx
  have hprod := hc (hF.mul hF') ((hY2 hF hL).integrable_mul (hY2 hF' hL'))
  have hae := (hm hF hL).and (hm hF' hL')
  have hcov : (fun x => cov[F, F'; κ x]) =ᵐ[P.map k] fun x => (∫ y, F y * F' y ∂κ x) - (∫ y, F y ∂κ x) * ∫ y, F' y ∂κ x := by
    filter_upwards [hae] with x hx
    rw [covariance_eq_sub hx.1 hx.2]
    rfl
  have hce {F : E → ℝ} (hF : Measurable F) (hL : MemLp F 2 (P.map Y)) := condExp_kernel hk hY h hF ((hY2 hF hL).integrable one_le_two)
  have hmeas {F : E → ℝ} (hF : Measurable F) : StronglyMeasurable fun x => ∫ y, F y ∂κ x :=
    (hF.stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right' (κ := κ)
  have hpp : (fun ω => (P[fun ω => F (Y ω) | MeasurableSpace.comap k inferInstance]) ω * (P[fun ω => F' (Y ω) | MeasurableSpace.comap k inferInstance]) ω) =ᵐ[P]
      fun ω => (∫ y, F y ∂κ (k ω)) * ∫ y, F' y ∂κ (k ω) := by
    filter_upwards [hce hF hL, hce hF' hL'] with ω h1 h2
    rw [h1, h2]
  have hm2 : AEStronglyMeasurable (fun x => (∫ y, F y ∂κ x) * ∫ y, F' y ∂κ x) (P.map k) := ((hmeas hF).mul (hmeas hF')).aestronglyMeasurable
  have hi2 : Integrable (fun x => (∫ y, F y ∂κ x) * ∫ y, F' y ∂κ x) (P.map k) := by
    rw [integrable_map_measure hm2 hk.aemeasurable]
    exact (((hY2 hF hL).condExp one_le_two).integrable_mul ((hY2 hF' hL').condExp one_le_two)).congr hpp
  have hi1 : Integrable (fun x => ∫ y, F y * F' y ∂κ x) (P.map k) := by
    rw [Measure.compProd] at hprod
    simpa using hprod.integral_compProd
  refine ⟨hae, (hi1.sub hi2).congr hcov.symm, ?_⟩
  rw [integral_congr_ae hcov, integral_sub hi1 hi2, integral_congr_ae hpp, integral_map hk.aemeasurable hm2]
  congr 1
  have h4 := Measure.integral_compProd hprod
  rw [← h] at h4
  exact h4.symm.trans (integral_map (hk.prodMk hY).aemeasurable ((hF.mul hF').comp measurable_snd).aestronglyMeasurable)

end Phi44Eps.Proofs.Chain
