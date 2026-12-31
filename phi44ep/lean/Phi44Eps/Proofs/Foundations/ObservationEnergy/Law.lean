module

public import Phi44Eps.Statements.Foundations.FndB.Energies
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S5.Field.Monotone
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The law of an observation

Paper `paper/phi44eps.tex`, Lemma 9.7(i) and e.obs.law (line 6030). The observation is `h_r = h + D_{r,R} φ + ζ`. Given `φ` it has the density `N(h + D_{r,R}φ, D_{r,R})`. The square is
completed, and since `D_R + D_{r,R} = D_r` the integral over `φ` gives `Z_r(k)/Z_R(h)` (`integral_tilt`). So `h_r` has the density `Z_r(k)/Z_R(h) · N(h, D_{r,R})(k)`, that is `e^{-U}` for
the energy `U = observationEnergy` (`torusObsLaw_eq_gibbsMeasure`). The moments are finite, since those of `φ` and `ζ` are.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ObsEnergy

variable {N : ℕ} [NeZero N]

/-! ### The partition functions -/

/-- The integral `I(D,h) = ∫ exp(½⟨φ,Jφ⟩ + ⟨h,φ⟩)` with `J = -(A + λ + D)`. -/
private noncomputable def weight (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : TorusSite N → ℝ) (h : TorusField N) : ℝ :=
  ∫ φ, Real.exp (ferroExponent (torusMatrix N ε lam D) h φ) ∂ferroRef g (-lam) (TorusSite N)

private theorem weight_pos {g : ℝ≥0∞} (hg : 0 < g) (ε lam : ℝ) (D : TorusSite N → ℝ) (h : TorusField N) : 0 < weight N ε g lam D h :=
  integral_exp_ferroExponent_pos hg _ _ _

/-- `E_{D,h}[exp(⟨k,φ⟩ - ½⟨φ,D'φ⟩)] = I(D + D', h + k)/I(D,h)`. -/
private theorem integral_tilt {g : ℝ≥0∞} (hg : 0 < g) (ε lam : ℝ) (D D' : TorusSite N → ℝ) (h k : TorusField N) :
    ∫ φ, Real.exp (ferroExponent (-fun x y => D' (x - y)) k φ) ∂torusLaw N ε g lam D h = weight N ε g lam (D + D') (h + k) / weight N ε g lam D h := by
  rw [torusLaw, integral_ferroLaw hg]
  unfold weight
  congr 2
  funext φ
  rw [← Real.exp_add]
  congr 1
  have h1 := ferroExponent_sub (torusMatrix N ε lam (D + D')) (torusMatrix N ε lam D) (h + k) h φ
  have h2 : torusMatrix N ε lam (D + D') - torusMatrix N ε lam D = -fun x y => D' (x - y) := by
    ext x y
    change -(_ + _ + (D (x - y) + D' (x - y))) - -(_ + _ + D (x - y)) = -D' (x - y)
    ring
  rw [h2, add_sub_cancel_left] at h1
  linarith

private theorem torusZTop_eq {g : ℝ≥0∞} (hg : 0 < g) (ε lam : ℝ) (R : ℝ≥0∞) (h : TorusField N) :
    torusZTop N ε g lam R h = weight N ε g lam (torusCutKernelTop N ε R) h / weight N ε g lam 0 0 := by
  have h1 := integral_tilt hg ε lam 0 (torusCutKernelTop N ε R) 0 h
  rwa [zero_add, zero_add] at h1

private theorem torusZ_eq {g : ℝ≥0∞} (hg : 0 < g) (ε lam r : ℝ) (k : TorusField N) :
    torusZ N ε g lam r k = weight N ε g lam (torusCutKernel N ε r) k / weight N ε g lam 0 0 := by
  have h1 := integral_tilt hg ε lam 0 (torusCutKernel N ε r) 0 k
  rwa [zero_add, zero_add] at h1

theorem torusZTop_pos {g : ℝ≥0∞} (hg : 0 < g) (ε lam : ℝ) (R : ℝ≥0∞) (h : TorusField N) : 0 < torusZTop N ε g lam R h := by
  rw [torusZTop_eq hg]
  exact div_pos (weight_pos hg _ _ _ _) (weight_pos hg _ _ _ _)

theorem torusZ_pos {g : ℝ≥0∞} (hg : 0 < g) (ε lam r : ℝ) (k : TorusField N) : 0 < torusZ N ε g lam r k := by
  rw [torusZ_eq hg]
  exact div_pos (weight_pos hg _ _ _ _) (weight_pos hg _ _ _ _)

/-- `E_{R,h}[exp(⟨k - h,φ⟩ - ½⟨φ,D_{r,R}φ⟩)] = Z_r(k)/Z_R(h)`. -/
private theorem integral_window {g : ℝ≥0∞} (hg : 0 < g) (ε lam r : ℝ) (R : ℝ≥0∞) (h k : TorusField N) :
    ∫ φ, Real.exp (ferroExponent (-torusWindowMatrix N ε r R) (k - h) φ) ∂torusCutLawTop N ε g lam R h = torusZ N ε g lam r k / torusZTop N ε g lam R h := by
  have h1 := integral_tilt hg ε lam (torusCutKernelTop N ε R) (torusWindowKernel N ε r R) h (k - h)
  have h2 : torusCutKernelTop N ε R + torusWindowKernel N ε r R = torusCutKernel N ε r := by
    funext x
    simp [torusWindowKernel]
  rw [h2, add_sub_cancel] at h1
  refine h1.trans ?_
  rw [torusZ_eq hg, torusZTop_eq hg, div_div_div_cancel_right₀ (weight_pos hg _ _ _ _).ne']

/-! ### The density -/

private theorem ferroExponent_neg_eq {X : Type*} [Fintype X] (S : Matrix X X ℝ) (v φ : X → ℝ) : ferroExponent (-S) v φ = v ⬝ᵥ φ - φ ⬝ᵥ (S *ᵥ φ) / 2 := by
  simp only [ferroExponent, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum]
  have h : ∑ x, ∑ y, S x y * φ x * φ y = ∑ x, ∑ y, φ x * (S x y * φ y) := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h]
  ring

/-- The density of the observation at `k`, as a mean over the field. -/
private theorem lintegral_density {g : ℝ≥0∞} (hg : 0 < g) (ε lam r : ℝ) (R : ℝ≥0∞) (h k : TorusField N) (hS : (torusWindowMatrix N ε r R).PosDef) :
    ∫⁻ φ, ENNReal.ofReal (gaussianDensity (torusWindowMatrix N ε r R) (h + torusWindowMatrix N ε r R *ᵥ φ) k) ∂torusCutLawTop N ε g lam R h =
      ENNReal.ofReal (torusZ N ε g lam r k / torusZTop N ε g lam R h * gaussianDensity (torusWindowMatrix N ε r R) h k) := by
  have hpos := div_pos (torusZ_pos hg ε lam r k) (torusZTop_pos hg ε lam R h)
  have hw := integral_window hg ε lam r R h k
  have hi : Integrable (fun φ => Real.exp (ferroExponent (-torusWindowMatrix N ε r R) (k - h) φ)) (torusCutLawTop N ε g lam R h) := by
    by_contra hn
    rw [integral_undef hn] at hw
    exact hpos.ne hw
  simp only [gaussianDensity_shift hS, ← ferroExponent_neg_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (ae_of_all _ fun φ => (mul_pos (gaussianDensity_pos hS h k) (Real.exp_pos _)).le), integral_const_mul, hw,
    mul_comm]

private theorem measurable_shift (S : Matrix (TorusSite N) (TorusSite N) ℝ) (h : TorusField N) :
    Measurable fun p : TorusField N × TorusField N => (p.1, h + S *ᵥ p.1 + p.2) :=
  (by fun_prop : Continuous fun p : TorusField N × TorusField N => (p.1, h + S *ᵥ p.1 + p.2)).measurable

/-- The law of the observation is the image of the law of the field and the noise. -/
theorem torusObsLaw_eq_map (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (R : ℝ≥0∞) (h : TorusField N) :
    torusObsLaw N ε g lam r R h = ((torusCutLawTop N ε g lam R h).prod (centredGaussian (torusWindowMatrix N ε r R))).map
      fun p => h + torusWindowMatrix N ε r R *ᵥ p.1 + p.2 := by
  rw [torusObsLaw, torusObsPairLaw, Measure.map_map measurable_snd (measurable_shift _ h)]
  rfl

/-- **The law of the observation has the density `e^{-U}`** (e.obs.law, line 6030). -/
theorem torusObsLaw_eq_gibbsMeasure {g : ℝ≥0∞} (hg : 0 < g) (ε lam r : ℝ) (R : ℝ≥0∞) (h : TorusField N) (hS : (torusWindowMatrix N ε r R).PosDef) :
    torusObsLaw N ε g lam r R h = gibbsMeasure (Phi44Eps.observationEnergy N ε g lam r R h) := by
  set S := torusWindowMatrix N ε r R with hSdef
  have hdens (k : TorusField N) : Real.exp (-Phi44Eps.observationEnergy N ε g lam r R h k) = torusZ N ε g lam r k / torusZTop N ε g lam R h * gaussianDensity S h k := by
    rw [Phi44Eps.observationEnergy, neg_neg, Real.exp_log]
    exact mul_pos (div_pos (torusZ_pos hg ε lam r k) (torusZTop_pos hg ε lam R h)) (gaussianDensity_pos hS h k)
  have hμ : IsFiniteMeasure (torusCutLawTop N ε g lam R h) := ferroLaw_isFiniteMeasure _ _ _ _
  have hν := isGaussian_centredGaussian S
  have hmeas : Measurable fun p : TorusField N × TorusField N => h + S *ᵥ p.1 + p.2 := measurable_snd.comp (measurable_shift S h)
  have hjoint : Measurable fun p : TorusField N × TorusField N => ENNReal.ofReal (gaussianDensity S (h + S *ᵥ p.1) p.2) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianDensity S (by fun_prop) (by fun_prop)).measurable
  refine Measure.ext fun s hs => ?_
  rw [torusObsLaw_eq_map, Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs), gibbsMeasure, withDensity_apply _ hs]
  simp only [hdens]
  simp only [hSdef, ← lintegral_density hg ε lam r R h _ hS]
  rw [← hSdef, lintegral_lintegral_swap (by exact (hjoint.comp measurable_swap).aemeasurable)]
  refine lintegral_congr fun φ => ?_
  -- the noise is shifted by `h + Sφ`
  have hsh : Measurable fun ζ : TorusField N => h + S *ᵥ φ + ζ := measurable_const_add _
  have hpre : MeasurableSet ((fun ζ : TorusField N => h + S *ᵥ φ + ζ) ⁻¹' s) := hsh hs
  change centredGaussian S ((fun ζ : TorusField N => h + S *ᵥ φ + ζ) ⁻¹' s) = _
  rw [centredGaussian_eq_withDensity hS, withDensity_apply _ hpre]
  have hG : Measurable fun k : TorusField N => ENNReal.ofReal (gaussianDensity S (h + S *ᵥ φ) k) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianDensity S continuous_const continuous_id).measurable
  have hmp := (measurePreserving_add_left (volume : Measure (TorusField N)) (h + S *ᵥ φ)).setLIntegral_comp_preimage hs hG
  rw [← hmp]
  refine lintegral_congr fun ζ => ?_
  simp only [gaussianDensity, sub_zero, add_sub_cancel_left]

/-! ### The moments -/

/-- All moments of the observation are finite. -/
theorem integrable_norm_pow_torusObsLaw {g : ℝ≥0∞} (hg : 0 < g) (ε lam r : ℝ) (R : ℝ≥0∞) (h : TorusField N) (p : ℕ) :
    Integrable (fun k : TorusField N => ‖k‖ ^ p) (torusObsLaw N ε g lam r R h) := by
  set S := torusWindowMatrix N ε r R with hS
  have hμ : IsProbabilityMeasure (torusCutLawTop N ε g lam R h) := isProbabilityMeasure_ferroLaw hg _ _ _
  have hν := isGaussian_centredGaussian S
  have hmeas : Measurable fun p : TorusField N × TorusField N => h + S *ᵥ p.1 + p.2 := measurable_snd.comp (measurable_shift S h)
  have hφ : MemLp (fun φ : TorusField N => φ) p (torusCutLawTop N ε g lam R h) := by
    refine memLp_pi_iff.mpr fun x => ?_
    have hE := (hasExpMoments_ferroLaw hg (-lam) (torusMatrix N ε lam (torusCutKernelTop N ε R)) h).2
    have hset : integrableExpSet (fun φ : TorusField N => φ x) (torusCutLawTop N ε g lam R h) = Set.univ := Set.eq_univ_of_forall fun t => by
      refine (hE {x} |t|).mono' (by fun_prop : Continuous fun φ : TorusField N => Real.exp (t * φ x)).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
      rw [Real.norm_eq_abs, Real.abs_exp, Finset.sum_singleton, ← abs_mul]
      exact Real.exp_le_exp.mpr (le_abs_self _)
    exact memLp_of_mem_interior_integrableExpSet (by rw [hset, interior_univ]; trivial) p
  have h1 : MemLp (fun q : TorusField N × TorusField N => h + S *ᵥ q.1 + q.2) p ((torusCutLawTop N ε g lam R h).prod (centredGaussian S)) := by
    have hL : MemLp (fun φ : TorusField N => S *ᵥ φ) p (torusCutLawTop N ε g lam R h) := (Matrix.mulVecLin S).toContinuousLinearMap.comp_memLp' hφ
    exact ((memLp_const h).add (hL.comp_fst _)).add ((IsGaussian.memLp_id (centredGaussian S) p (by simp)).comp_snd _)
  rw [torusObsLaw_eq_map, integrable_map_measure (by fun_prop) hmeas.aemeasurable]
  exact h1.integrable_norm_pow'

end Phi44Eps.Proofs.ObsEnergy
