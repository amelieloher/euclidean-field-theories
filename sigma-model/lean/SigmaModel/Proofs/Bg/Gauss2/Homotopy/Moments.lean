module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import SigmaModel.Statements.Bg.Gauss2.GaussianHomotopy

/-!
# Gaussian moments for the angle homotopies

The Gaussian law and polynomial domination used at L3906–3910 and L3958–3967.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.Bg.Homotopy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance gaussianCoords_isGaussian (m : ι → ℝ) (P : Matrix ι ι ℝ) :
    IsGaussian (gaussianCoords m P) := by
  change IsGaussian ((multivariateGaussian (WithLp.toLp 2 m) P).map
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)))
  infer_instance

theorem gaussian_power_integrable (m : ι → ℝ) (P : Matrix ι ι ℝ) (r : ℕ) :
    Integrable (fun x => (1 + ‖x‖) ^ r) (gaussianCoords m P) := by
  have h (k : ℕ) : Integrable (fun x : ι → ℝ => ‖x‖ ^ k) (gaussianCoords m P) :=
    (IsGaussian.memLp_id _ (k : ENNReal) (by simp)).integrable_norm_pow'
  simp only [add_pow, one_pow, one_mul]
  exact integrable_finsetSum _ fun k _ => (h (r - k)).mul_const _

theorem gaussian_integrable_of_growth {G : Type*} [NormedAddCommGroup G]
    {g : (ι → ℝ) → G} (hg : Continuous g) (m : ι → ℝ) (P : Matrix ι ι ℝ)
    {C : ℝ} {k : ℕ} (hb : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ k) :
    Integrable g (gaussianCoords m P) :=
  ((gaussian_power_integrable m P k).const_mul C).mono' hg.aestronglyMeasurable
    (ae_of_all _ hb)

theorem jets_integrable {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (m : ι → ℝ) (P : Matrix ι ι ℝ) : Integrable f (gaussianCoords m P) := by
  obtain ⟨C, k, -, hb⟩ := hf.2 0
  exact gaussian_integrable_of_growth hf.1.continuous m P
    (by simpa only [norm_iteratedFDeriv_zero] using hb)

theorem gaussian_coords_translate (m : ι → ℝ) (P : Matrix ι ι ℝ) :
    (gaussianCoords 0 P).map (fun x => m + x) = gaussianCoords m P := by
  unfold gaussianCoords multivariateGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [Function.comp_def, WithLp.ofLp_add]

theorem integral_centered_coordinate (P : Matrix ι ι ℝ) (i : ι) :
    ∫ x, x i ∂gaussianCoords 0 P = 0 := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
  rw [gaussianCoords, integral_map (by fun_prop)
    (continuous_apply i).aestronglyMeasurable]
  change (∫ x, L (id x) ∂multivariateGaussian (WithLp.toLp 2 0) P) = 0
  rw [L.integral_comp_comm IsGaussian.integrable_id]
  simp

end SigmaModel.Bg.Homotopy
