module

public import Phi44.Proofs.S8b.Shoot.EntryReference
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Tactic.Linarith

/-! Uniform reference moments for the Gaussian averaging at paper
lines 2291–2295. -/

namespace Phi44.Proofs

open MeasureTheory ProbabilityTheory

private theorem shooting_standard_eighth :
    Integrable (fun s : ℝ => s ^ 8) (gaussianReal 0 1) := by
  have h : 0 ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by simp
  exact integrable_pow_of_mem_interior_integrableExpSet h 8

private theorem shooting_gaussian_eighth (v : ℝ) (hv : 0 ≤ v) :
    Integrable (fun s : ℝ => s ^ 8) (gaussianReal 0 v.toNNReal) ∧
      (∫ s, s ^ 8 ∂gaussianReal 0 v.toNNReal) = v ^ 4 * (∫ s, s ^ 8 ∂gaussianReal 0 1) := by
  let a := Real.sqrt v
  have ha : a ^ 2 = v := Real.sq_sqrt hv
  have he : (gaussianReal 0 1).map (fun s => a * s) = gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    rw [Real.coe_toNNReal _ hv]
    exact ha
  have hp (s : ℝ) : (a * s) ^ 8 = v ^ 4 * s ^ 8 := by
    rw [mul_pow, show (8 : ℕ) = 2 * 4 by decide, pow_mul a, ha]
  rw [← he]
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    change Integrable (fun s => (a * s) ^ 8) (gaussianReal 0 1)
    simpa only [hp] using shooting_standard_eighth.const_mul (v ^ 4)
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [hp, integral_const_mul]

/-- At the scheduled infrared masses the eighth moments of all the
one-site reference marginals are bounded by a common constant. -/
public theorem shooting_entry_ref_eighth :
    ∃ C ≥ 0, ∀ (b N : ℕ) [NeZero b] [NeZero N]
      (ν t : ℝ) (_ : ν ∈ Set.Icc (1 / 2) 2) (_ : t ∈ Set.Ioc 0 1)
      (_ : 1 ≤ t * (N : ℝ) ^ 2) (_ : (refCov b 0 N ν t).PosDef) (x : TorusSite N),
      Integrable (fun φ => 1 + (φ x) ^ 8) (refLaw b 0 N ν t) ∧
      (∫ φ, 1 + (φ x) ^ 8 ∂refLaw b 0 N ν t) ≤ C := by
  obtain ⟨C, hC, hc⟩ := shooting_refCov_zero_diag_bound
  let M := ∫ s, s ^ 8 ∂gaussianReal 0 1
  have hM : 0 ≤ M := integral_nonneg (fun _ => by positivity)
  refine ⟨1 + C ^ 4 * M, by positivity, ?_⟩
  intro b N _ _ ν t hν ht hsize hpos x
  let v := refCov b 0 N ν t 0 0
  obtain ⟨hv, hvC⟩ := hc b N ν hν t ht hsize 0
  obtain ⟨hi, he⟩ := shooting_gaussian_eighth v hv
  have hmap := shooting_refLaw_coordinate b N 0 hpos x
  have hφ : Measurable (fun φ : TorusField N => φ x) := by fun_prop
  have hI : Integrable (fun s : ℝ => 1 + s ^ 8) (gaussianReal 0 v.toNNReal) :=
    (integrable_const _).add hi
  refine ⟨by rw [← hmap] at hI; exact hI.comp_measurable hφ, ?_⟩
  rw [← integral_map hφ.aemeasurable (f := fun s : ℝ => 1 + s ^ 8) (by fun_prop), hmap,
    integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul, he]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hvC _) hM) _

/-- A polynomial of degree eight is controlled by the prescribed
exponential weight at the same observed field. -/
public theorem shooting_entry_poly_le_exp (u : ℝ) :
    1 + u ^ 8 ≤ (1 + (8 : ℕ).factorial) * Real.exp |u| := by
  have he := (div_le_iff₀ (show (0 : ℝ) < (8 : ℕ).factorial by positivity)).mp
    (Real.pow_div_factorial_le_exp |u| (abs_nonneg u) 8)
  rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ u ^ 8)] at he
  have h1 := Real.one_le_exp (abs_nonneg u)
  have he' := add_le_add h1 he
  linarith only [he']

end Phi44.Proofs
