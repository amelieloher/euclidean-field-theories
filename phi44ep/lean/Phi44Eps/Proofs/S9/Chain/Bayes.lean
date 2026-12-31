module

public import Phi44Eps.Defs.S9.Chain
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# The law of the field given one observation

Paper `paper/phi44eps.tex`, lines 2985–2991. Given `h_r = k` the field has the law `E_{r,k}`: the law of the pair `(h_r, φ)` is the law of `h_r` followed by the kernel
`k ↦ E_{r,k}` (`pairLaw_swap`). The density of `h_r` given `φ` is `N(h + D_{r,R} φ, D_{r,R})`, the square is completed, and `D_R + D_{r,R} = D_r`. The case `r = R` is included:
then `h_R = h`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Chain

variable {N : ℕ} [NeZero N]

/-! ### The kernel `k ↦ E_{r,k}` -/

private theorem measurable_ferroMeasure_apply {X : Type} [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) {s : Set (X → ℝ)} (hs : MeasurableSet s) :
    Measurable fun k : X → ℝ => ferroMeasure g b J k s := by
  have hc : Continuous fun p : (X → ℝ) × (X → ℝ) => ferroExponent J p.1 p.2 := by
    unfold ferroExponent
    fun_prop
  simp only [ferroMeasure, withDensity_apply _ hs]
  exact Measurable.lintegral_prod_right' (f := fun p : (X → ℝ) × (X → ℝ) => ENNReal.ofReal (Real.exp (ferroExponent J p.1 p.2)))
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hc).measurable)

/-- The kernel `k ↦ E_{r,k}` on the torus. -/
@[expose] noncomputable def fieldKernel (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) : Kernel (TorusField N) (TorusField N) where
  toFun k := torusCutLaw N ε g lam r k
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [torusCutLaw, torusLaw, ferroLaw, Measure.smul_apply, smul_eq_mul]
    exact (measurable_ferroMeasure_apply _ _ _ MeasurableSet.univ).inv.mul (measurable_ferroMeasure_apply _ _ _ hs)

theorem fieldKernel_apply (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (k : TorusField N) : fieldKernel N ε g lam r k = torusCutLaw N ε g lam r k := rfl

theorem isMarkovKernel_fieldKernel (ε : ℝ) {g : ℝ≥0∞} (hg : 0 < g) (lam r : ℝ) : IsMarkovKernel (fieldKernel N ε g lam r) :=
  ⟨fun _ => isProbabilityMeasure_ferroLaw hg _ _ _⟩

/-! ### The square is completed -/

private theorem ferroExponent_neg_eq {X : Type} [Fintype X] (S : Matrix X X ℝ) (v φ : X → ℝ) : ferroExponent (-S) v φ = v ⬝ᵥ φ - φ ⬝ᵥ (S *ᵥ φ) / 2 := by
  simp only [ferroExponent, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum]
  have h : ∑ x, ∑ y, S x y * φ x * φ y = ∑ x, ∑ y, φ x * (S x y * φ y) := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h]
  ring

/-- The law `E_{R,h}` tilted by `exp(⟨k - h, φ⟩ - ½⟨φ, D_{r,R} φ⟩)` is a multiple of `E_{r,k}`. -/
private theorem lintegral_tilt {g : ℝ≥0∞} (hg : 0 < g) (ε lam r : ℝ) (R : ℝ≥0∞) (h k : TorusField N) {f : TorusField N → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ φ, ENNReal.ofReal (Real.exp ((k - h) ⬝ᵥ φ - φ ⬝ᵥ (torusWindowMatrix N ε r R *ᵥ φ) / 2)) * f φ ∂torusCutLawTop N ε g lam R h =
      (ferroPartition g (-lam) (torusMatrix N ε lam (torusCutKernelTop N ε R)) h)⁻¹ * ferroPartition g (-lam) (torusMatrix N ε lam (torusCutKernel N ε r)) k *
        ∫⁻ φ, f φ ∂fieldKernel N ε g lam r k := by
  set J := torusMatrix N ε lam (torusCutKernelTop N ε R)
  set K := torusMatrix N ε lam (torusCutKernel N ε r)
  have hm (J : Matrix (TorusSite N) (TorusSite N) ℝ) (k : TorusField N) : Measurable fun φ => ENNReal.ofReal (Real.exp (ferroExponent J k φ)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_ferroExponent J k)).measurable
  have hKJ : K - J = -torusWindowMatrix N ε r R := by
    ext x y
    change -(_ + _ + torusCutKernel N ε r (x - y)) - -(_ + _ + torusCutKernelTop N ε R (x - y)) = -(torusCutKernel N ε r (x - y) - torusCutKernelTop N ε R (x - y))
    ring
  have he (φ : TorusField N) : ENNReal.ofReal (Real.exp ((k - h) ⬝ᵥ φ - φ ⬝ᵥ (torusWindowMatrix N ε r R *ᵥ φ) / 2)) =
      ENNReal.ofReal (Real.exp (ferroExponent (-torusWindowMatrix N ε r R) (k - h) φ)) := by rw [ferroExponent_neg_eq]
  have hfK : fieldKernel N ε g lam r k = (ferroPartition g (-lam) K k)⁻¹ • ferroMeasure g (-lam) K k := rfl
  have h1 := ferroPartition_pos (X := TorusSite N) hg (-lam) K k
  have h2 := ferroPartition_lt_top (X := TorusSite N) hg (-lam) K k
  simp only [he]
  rw [hfK, torusCutLawTop, torusLaw, ferroLaw, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, mul_assoc, ← mul_assoc _ _ (∫⁻ φ, f φ ∂_),
    ENNReal.mul_inv_cancel h1.ne' h2.ne, one_mul]
  congr 1
  have hp : Measurable fun φ => ENNReal.ofReal (Real.exp (ferroExponent (-torusWindowMatrix N ε r R) (k - h) φ)) * f φ := (hm _ _).mul hf
  rw [ferroMeasure, ferroMeasure, lintegral_withDensity_eq_lintegral_mul _ (hm J h) hp, lintegral_withDensity_eq_lintegral_mul _ (hm K k) hf]
  refine lintegral_congr fun φ => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have h3 := ferroExponent_sub K J k h φ
  rw [hKJ] at h3
  congr 3
  linarith

/-! ### The law of the pair -/

private theorem measurable_shift (S : Matrix (TorusSite N) (TorusSite N) ℝ) (h : TorusField N) :
    Measurable fun p : TorusField N × TorusField N => (p.1, h + S *ᵥ p.1 + p.2) :=
  (by fun_prop : Continuous fun p : TorusField N × TorusField N => (p.1, h + S *ᵥ p.1 + p.2)).measurable

/-- The mean of `f(h_r, φ)`, for `r < R`: first the density of `h_r`, then the law `E_{r,h_r}`. -/
private theorem lintegral_pairLaw {g : ℝ≥0∞} (hg : 0 < g) (ε lam r : ℝ) (R : ℝ≥0∞) (h : TorusField N) (hS : (torusWindowMatrix N ε r R).PosDef) :
    ∃ q : TorusField N → ℝ≥0∞, Measurable q ∧ ∀ f : TorusField N × TorusField N → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(torusObsPairLaw N ε g lam r R h).map Prod.swap = ∫⁻ k, q k * ∫⁻ φ, f (k, φ) ∂fieldKernel N ε g lam r k := by
  set S := torusWindowMatrix N ε r R with hSdef
  have hμ : IsProbabilityMeasure (torusCutLawTop N ε g lam R h) := isProbabilityMeasure_ferroLaw hg _ _ _
  have hν := ObsEnergy.isGaussian_centredGaussian S
  have hG {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {m k : Y → TorusField N} (hm : Continuous m) (hk : Continuous k) :
      Measurable fun y => ENNReal.ofReal (gaussianDensity S (m y) (k y)) := ENNReal.measurable_ofReal.comp (ObsEnergy.continuous_gaussianDensity S hm hk).measurable
  refine ⟨fun k => ENNReal.ofReal (gaussianDensity S h k) *
    ((ferroPartition g (-lam) (torusMatrix N ε lam (torusCutKernelTop N ε R)) h)⁻¹ * ferroPartition g (-lam) (torusMatrix N ε lam (torusCutKernel N ε r)) k),
    (hG continuous_const continuous_id).mul (measurable_const.mul (measurable_ferroMeasure_apply _ _ _ MeasurableSet.univ)), fun f hf => ?_⟩
  have hf' : Measurable fun p : TorusField N × TorusField N => f (h + S *ᵥ p.1 + p.2, p.1) := hf.comp (measurable_swap.comp (measurable_shift S h))
  have hfs : Measurable fun p : TorusField N × TorusField N => f p.swap := hf.comp measurable_swap
  rw [lintegral_map hf measurable_swap, torusObsPairLaw, lintegral_map hfs (measurable_shift _ h)]
  refine (lintegral_prod _ hf'.aemeasurable).trans ?_
  have h1 (φ : TorusField N) : ∫⁻ ζ, f (h + S *ᵥ φ + ζ, φ) ∂centredGaussian S = ∫⁻ k, ENNReal.ofReal (gaussianDensity S (h + S *ᵥ φ) k) * f (k, φ) := by
    have hfφ : Measurable fun ζ => f (h + S *ᵥ φ + ζ, φ) := hf.comp ((measurable_const_add _).prodMk measurable_const)
    rw [ObsEnergy.centredGaussian_eq_withDensity hS, lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun ζ : TorusField N => ENNReal.ofReal (gaussianDensity S 0 ζ) from hG continuous_const continuous_id) hfφ, ← lintegral_add_left_eq_self (fun k => ENNReal.ofReal (gaussianDensity S (h + S *ᵥ φ) k) * f (k, φ)) (h + S *ᵥ φ)]
    refine lintegral_congr fun ζ => ?_
    simp only [Pi.mul_apply, gaussianDensity, sub_zero, add_sub_cancel_left]
  change ∫⁻ φ, ∫⁻ ζ, f (h + S *ᵥ φ + ζ, φ) ∂centredGaussian S ∂_ = _
  simp only [h1]
  rw [lintegral_lintegral_swap (((hG (by fun_prop) (by fun_prop)).mul (hf.comp measurable_swap)).aemeasurable)]
  refine lintegral_congr fun k => ?_
  have h2 (φ : TorusField N) : ENNReal.ofReal (gaussianDensity S (h + S *ᵥ φ) k) * f (k, φ) =
      ENNReal.ofReal (gaussianDensity S h k) * (ENNReal.ofReal (Real.exp ((k - h) ⬝ᵥ φ - φ ⬝ᵥ (S *ᵥ φ) / 2)) * f (k, φ)) := by
    rw [ObsEnergy.gaussianDensity_shift hS, ENNReal.ofReal_mul (ObsEnergy.gaussianDensity_pos hS h k).le, mul_assoc]
  simp only [h2]
  have hfk : Measurable fun φ => f (k, φ) := hf.comp measurable_prodMk_left
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hSdef, lintegral_tilt hg ε lam r R h k hfk, ← mul_assoc]

private theorem centredGaussian_zero {X : Type} [Fintype X] [DecidableEq X] : centredGaussian (0 : Matrix X X ℝ) = Measure.dirac 0 := by
  have h : multivariateGaussian (0 : EuclideanSpace ℝ X) (0 : Matrix X X ℝ) = Measure.dirac 0 := by
    simp [multivariateGaussian]
  rw [centredGaussian, h]
  exact Measure.map_dirac' (WithLp.measurable_ofLp 2 (X → ℝ)) 0

/-- **The law of the field given one observation** (lines 2985–2991): the law of `(h_r, φ)` is the law of `h_r` followed by the kernel `k ↦ E_{r,k}`, for `0 < r ≤ R`. -/
theorem pairLaw_swap {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {g : ℝ≥0∞} (hg : 0 < g) (lam : ℝ) {r : ℝ} {R : ℝ≥0∞} (hr : r ∈ chainLengths R) (h : TorusField N) :
    (torusObsPairLaw N ε g lam r R h).map Prod.swap = torusObsLaw N ε g lam r R h ⊗ₘ fieldKernel N ε g lam r := by
  have hK := isMarkovKernel_fieldKernel (N := N) ε hg lam r
  have hμ : IsProbabilityMeasure (torusCutLawTop N ε g lam R h) := isProbabilityMeasure_ferroLaw hg _ _ _
  have hν := ObsEnergy.isGaussian_centredGaussian (torusWindowMatrix N ε r R)
  have hsf : IsFiniteMeasure (torusObsPairLaw N ε g lam r R h) := by
    unfold torusObsPairLaw
    infer_instance
  have hsf' : IsFiniteMeasure (torusObsLaw N ε g lam r R h) := by
    unfold torusObsLaw
    infer_instance
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf]
  have hin : Measurable fun k => ∫⁻ φ, f (k, φ) ∂fieldKernel N ε g lam r k := hf.lintegral_kernel_prod_right'
  rcases hr.2.lt_or_eq with hlt | heq
  · obtain ⟨q, hq, hqf⟩ := lintegral_pairLaw hg ε lam r R h (ObsEnergy.torusWindowMatrix_posDef hε (by linarith) hr.1 hlt)
    have h1 (u : TorusField N → ℝ≥0∞) (hu : Measurable u) : ∫⁻ k, u k ∂torusObsLaw N ε g lam r R h = ∫⁻ k, q k * u k := by
      have h2 := hqf (fun p => u p.1) (hu.comp measurable_fst)
      rw [lintegral_map (show Measurable fun p : TorusField N × TorusField N => u p.1 from hu.comp measurable_fst) measurable_swap] at h2
      rw [torusObsLaw, lintegral_map hu measurable_snd]
      simpa using h2
    rw [hqf f hf, h1 _ hin]
  · have hS : torusWindowMatrix N ε r R = 0 := by
      funext x y
      rw [torusWindowMatrix, ← heq, torusWindowKernel_ofReal N ε r hr.1, sub_self]
      rfl
    have hL : torusCutLawTop N ε g lam R h = fieldKernel N ε g lam r h := by
      rw [fieldKernel_apply, torusCutLawTop, torusCutLaw, ← heq, torusCutKernelTop, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.1.le]
    have hP : torusObsPairLaw N ε g lam r R h = (torusCutLawTop N ε g lam R h).map fun φ => (φ, h) := by
      rw [torusObsPairLaw, hS, centredGaussian_zero, Measure.prod_dirac, Measure.map_map (measurable_shift _ h) (by fun_prop)]
      congr 1
      funext φ
      simp
    have hfs : Measurable fun p : TorusField N × TorusField N => f p.swap := hf.comp measurable_swap
    have hc : Measurable fun φ : TorusField N => (φ, h) := by fun_prop
    rw [torusObsLaw, hP, Measure.map_map measurable_snd hc, lintegral_map hf measurable_swap, lintegral_map hfs hc, lintegral_map hin (measurable_snd.comp hc), hL]
    simp

end Phi44Eps.Proofs.Chain
