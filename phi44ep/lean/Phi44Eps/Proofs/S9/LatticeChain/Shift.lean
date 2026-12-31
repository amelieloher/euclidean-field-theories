module

public import Phi44Eps.Proofs.S9.LatticeChain.BoxTilt
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Phi44Eps.Proofs.S9.LatticeChain.CameronMartin
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# The law of the field in a finite set, given all observations on `ℤ³`

Paper `paper/phi44eps.tex`, lines 2984–2991 and 2999. The field `φ` has the free law in a finite set `Λ`, and the noise `(ζ_t)` is that of the infinite lattice: `t` runs over any index set,
and contains the sites through `ι` (the noise at the length `r`). The observations are `h_t = ζ_t + ∑_{y ∈ Λ} d(t,y) φ(y)`, where `d(t,y)` is the covariance of `ζ_t` and `ζ_{ι y}`.
By the theorem of Cameron and Martin a shift of the noise by `d φ` is the density `exp(⟨φ,ζ_ι⟩ - ½⟨φ,Dφ⟩)`. So given all observations the field has the free law in `Λ` with the additional
energy `½⟨φ,Dφ⟩` and the source `h_ι` (`lintegral_observed`). This is an exact identity.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LatticeChain

variable {T Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ζ : T → Ω → ℝ}

/-- The observations of a field with spins in `Λ`. -/
@[expose] noncomputable def observed (Λ : Finset Site) (d : T → Site → ℝ) (ζ : T → Ω → ℝ) (φ : Field) (ω : Ω) (t : T) : ℝ := ζ t ω + ∑ y ∈ Λ, d t y * φ y

/-- The shift of the noise by `d φ` is a density. -/
private theorem map_observed (hG : IsGaussianProcess ζ P) (h0 : ∀ t, ∫ ω, ζ t ω ∂P = 0) (hm : ∀ t, Measurable (ζ t)) {ι : Site → T} {d : T → Site → ℝ} {D : Site → ℝ}
    (hd : ∀ t y, ∫ ω, ζ t ω * ζ (ι y) ω ∂P = d t y) (hD : ∀ x y, d (ι x) y = D (x - y)) (Λ : Finset Site) (φ : Field) :
    P.map (observed Λ d ζ φ) = (P.withDensity fun ω => ENNReal.ofReal (Real.exp (tiltExponent Λ D (fun y => ζ (ι y) ω) φ))).map fun ω t => ζ t ω := by
  have hP := hG.isProbabilityMeasure
  have hL (t : T) : MemLp (ζ t) 2 P := (hG.hasGaussianLaw_eval t).memLp_two
  let X : Ω → ℝ := fun ω => ∑ y ∈ Λ, φ y * ζ (ι y) ω
  have hX : MemLp X 2 P := memLp_finsetSum _ fun y _ => (hL _).const_mul _
  have hc (t : T) : ∫ ω, ζ t ω * X ω ∂P = ∑ y ∈ Λ, d t y * φ y := by
    simp only [X, Finset.mul_sum]
    refine (integral_finsetSum (f := fun y ω => ζ t ω * (φ y * ζ (ι y) ω)) _ fun y _ => (hL t).integrable_mul ((hL (ι y)).const_mul (φ y))).trans
      (Finset.sum_congr rfl fun y _ => ?_)
    rw [← hd t y, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun ω => by ring)
  have hv : ∫ ω, X ω ^ 2 ∂P = ∑ x ∈ Λ, ∑ y ∈ Λ, D (x - y) * φ x * φ y := by
    have h1 (ω : Ω) : X ω ^ 2 = ∑ x ∈ Λ, φ x * (ζ (ι x) ω * X ω) := by
      simp only [X, sq, Finset.sum_mul, mul_assoc]
    simp only [h1]
    refine (integral_finsetSum (f := fun x ω => φ x * (ζ (ι x) ω * X ω)) _ fun x _ => ((hL (ι x)).integrable_mul hX).const_mul (φ x)).trans
      (Finset.sum_congr rfl fun x _ => ?_)
    rw [integral_const_mul, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [hD]; ring
  have hspan : hX.toLp X ∈ valueSpan ζ P := by
    have h1 : hX.toLp X = ∑ y ∈ Λ, φ y • (hL (ι y)).toLp (ζ (ι y)) := by
      refine Lp.ext (hX.coeFn_toLp.trans ?_)
      have h2 : ∀ᵐ ω ∂P, ∀ y ∈ Λ, (φ y • (hL (ι y)).toLp (ζ (ι y)) : Lp ℝ 2 P) ω = φ y * ζ (ι y) ω := by
        refine (Finset.eventually_all Λ).2 fun y _ => ?_
        filter_upwards [Lp.coeFn_smul (φ y) ((hL (ι y)).toLp (ζ (ι y))), (hL (ι y)).coeFn_toLp] with ω h3 h4
        rw [h3, Pi.smul_apply, h4, smul_eq_mul]
      filter_upwards [h2, Lp.coeFn_finsetSum Λ fun y => φ y • (hL (ι y)).toLp (ζ (ι y))] with ω h3 h4
      rw [h4, Finset.sum_apply]
      exact Finset.sum_congr rfl fun y hy => (h3 y hy).symm
    rw [h1]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (toLp_mem_valueSpan _)
  have hE (ω : Ω) : X ω - (∫ ω', X ω' ^ 2 ∂P) / 2 = tiltExponent Λ D (fun y => ζ (ι y) ω) φ := by
    rw [hv, tiltExponent]
    exact congrArg (· - _) (Finset.sum_congr rfl fun y _ => mul_comm _ _)
  have hO : Measurable (observed Λ d ζ φ) := Measurable.of_eval fun t => (hm t).add_const _
  have hZ : Measurable fun ω t => ζ t ω := Measurable.of_eval hm
  have hfin (I : Finset T) : (P.map (observed Λ d ζ φ)).map I.restrict =
      ((P.withDensity fun ω => ENNReal.ofReal (Real.exp (tiltExponent Λ D (fun y => ζ (ι y) ω) φ))).map fun ω t => ζ t ω).map I.restrict := by
    have h1 := map_restrict_add_covariance hG h0 hm hX hspan I
    simp only [hE, hc] at h1
    rw [Measure.map_map (Finset.measurable_restrict I) hO, Measure.map_map (Finset.measurable_restrict I) hZ]
    exact h1
  have hPO : IsProbabilityMeasure (P.map (observed Λ d ζ φ)) := (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 hP
  exact IsProjectiveLimit.unique (P := fun I : Finset T => (P.map (observed Λ d ζ φ)).map I.restrict) (fun _ => rfl) fun I => (hfin I).symm

/-- **The law of the field given the observations**, for the free law in a finite set. -/
theorem lintegral_observed {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Site → ℝ) (hG : IsGaussianProcess ζ P) (h0 : ∀ t, ∫ ω, ζ t ω ∂P = 0) (hm : ∀ t, Measurable (ζ t))
    {ι : Site → T} {d : T → Site → ℝ} {D : Site → ℝ} (hd : ∀ t y, ∫ ω, ζ t ω * ζ (ι y) ω ∂P = d t y) (hD : ∀ x y, d (ι x) y = D (x - y)) (Λ : Finset Site)
    {F : Field × (T → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ φ, ∫⁻ ω, F (φ, observed Λ d ζ φ ω) ∂P ∂boxLaw g b J Λ 0 =
      ∫⁻ φ, ∫⁻ ω, ∫⁻ φ', F (φ', observed Λ d ζ φ ω) ∂boxLaw g b (J - D) Λ (fun y => observed Λ d ζ φ ω (ι y)) ∂P ∂boxLaw g b J Λ 0 := by
  have hP := hG.isProbabilityMeasure
  have hK := isMarkovKernel_boxKernel hg b (J - D) Λ
  have hB : IsFiniteMeasure (boxLaw g b J Λ 0) := inferInstance
  have hZ : Measurable fun ω t => ζ t ω := Measurable.of_eval hm
  let dens : Field × Ω → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (tiltExponent Λ D (fun y => ζ (ι y) p.2) p.1))
  have hdens : Measurable dens := by
    have h1 (y : Site) : Measurable fun p : Field × Ω => ζ (ι y) p.2 := (hm _).comp measurable_snd
    have h2 (y : Site) : Measurable fun p : Field × Ω => p.1 y := (measurable_pi_apply y).comp measurable_fst
    unfold dens tiltExponent
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.sub ?_ (Measurable.div_const ?_ _)))
    · exact Finset.measurable_fun_sum _ fun y _ => (h1 y).mul (h2 y)
    · exact Finset.measurable_fun_sum _ fun x _ => Finset.measurable_fun_sum _ fun y _ => ((h2 x).const_mul _).mul (h2 y)
  -- both sides are the integral of `Z(ζ_ι) ∫ F dμ_{ζ_ι}`
  have key {G : Field × (T → ℝ) → ℝ≥0∞} (hG' : Measurable G) : ∫⁻ φ, ∫⁻ ω, G (φ, observed Λ d ζ φ ω) ∂P ∂boxLaw g b J Λ 0 =
      ∫⁻ ω, (ferroPartition g b (kernelMatrix J Λ) 0)⁻¹ * ferroPartition g b (kernelMatrix (J - D) Λ) (fun x : Λ => ζ (ι x) ω) *
        ∫⁻ φ', G (φ', fun t => ζ t ω) ∂boxLaw g b (J - D) Λ (fun y => ζ (ι y) ω) ∂P := by
    have h1 (φ : Field) : ∫⁻ ω, G (φ, observed Λ d ζ φ ω) ∂P = ∫⁻ ω, dens (φ, ω) * G (φ, fun t => ζ t ω) ∂P := by
      have hGφ : Measurable fun z => G (φ, z) := hG'.comp measurable_prodMk_left
      rw [← lintegral_map hGφ (Measurable.of_eval fun t => (hm t).add_const _ : Measurable (observed Λ d ζ φ)), map_observed hG h0 hm hd hD Λ φ, lintegral_map hGφ hZ]
      exact lintegral_withDensity_eq_lintegral_mul _ (hdens.comp measurable_prodMk_left) (hGφ.comp hZ)
    simp only [h1]
    rw [lintegral_lintegral_swap (hdens.mul (hG'.comp (measurable_fst.prodMk (hZ.comp measurable_snd)))).aemeasurable]
    exact lintegral_congr fun ω => lintegral_tilt_boxLaw hg b J D Λ (fun y => ζ (ι y) ω) (hG'.comp measurable_prodMk_right)
  have hbar : Measurable fun p : Field × (T → ℝ) => ∫⁻ φ', F (φ', p.2) ∂boxLaw g b (J - D) Λ (fun y => p.2 (ι y)) := by
    have hι : Measurable fun (z : T → ℝ) (y : Site) => z (ι y) := Measurable.of_eval fun y => measurable_pi_apply _
    have h1 : Measurable fun q : (T → ℝ) × Field => F (q.2, q.1) := hF.comp measurable_swap
    exact (h1.lintegral_kernel_prod_right' (κ := (boxKernel g b (J - D) Λ).comap _ hι)).comp measurable_snd
  rw [key hF, key hbar]
  refine lintegral_congr fun ω => ?_
  have hp : IsProbabilityMeasure (boxLaw g b (J - D) Λ fun y => ζ (ι y) ω) := hK.isProbabilityMeasure _
  exact congrArg _ (by simp only [lintegral_const, measure_univ, mul_one])

end Phi44Eps.Proofs.LatticeChain
