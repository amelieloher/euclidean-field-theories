module

public import Phi44.Statements.S12.ResponseIdentities
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Energy of the scalar response

Testing the generator identity with the response itself gives the
one-momentum energy formula in paper line 4960.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

variable {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}

omit [Fintype ι] in
private theorem ou_response_pair_integrable {f k : (ι → ℝ) → ℂ}
    (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    Integrable (fun φ => conj (f φ) * k φ) μ := by
  refine (hf.norm.integrable_mul hk.norm).mono' ?_ (Eventually.of_forall fun φ => ?_)
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      hk.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_conj, Pi.mul_apply]

omit [Fintype ι] in
private theorem ou_response_sq_integral {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 μ) :
    (sqNorm μ f).toReal = ∫ φ, ‖f φ‖ ^ 2 ∂μ := by
  have hi := hf.norm.integrable_mul hf.norm
  simp only [← pow_two] at hi
  have h := ofReal_integral_eq_lintegral_ofReal (f := fun φ => ‖f φ‖ ^ 2) hi
    (Eventually.of_forall fun _ => sq_nonneg _)
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h
  rw [sqNorm, ← h, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

omit [Fintype ι] in
private theorem ou_response_self {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 μ) :
    l2Inner μ f f = ((sqNorm μ f).toReal : ℂ) := by
  rw [ou_response_sq_integral hf, l2Inner]
  simp_rw [Complex.conj_mul', ← Complex.ofReal_pow]
  exact integral_complex_ofReal

omit [Fintype ι] in
private theorem ou_response_flip {f k : (ι → ℝ) → ℂ} :
    l2Inner μ f k = conj (l2Inner μ k f) := by
  unfold l2Inner
  change _ = Complex.conjCLE (∫ φ, conj (k φ) * f φ ∂μ)
  rw [← Complex.conjCLE.integral_comp_comm]
  apply integral_congr_ae
  exact Eventually.of_forall fun φ => by
    change conj (f φ) * k φ = conj (conj (k φ) * f φ)
    rw [map_mul, Complex.conj_conj, mul_comm]

omit [Fintype ι] in
private theorem ou_response_inner_add_mul {f k z : (ι → ℝ) → ℂ}
    (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) (hz : MemLp z 2 μ) (a : ℂ) :
    l2Inner μ f (fun φ => k φ + a * z φ) =
      l2Inner μ f k + a * l2Inner μ f z := by
  unfold l2Inner
  simp_rw [mul_add, mul_left_comm (conj (f _)) a, integral_add
    (ou_response_pair_integrable hf hk) ((ou_response_pair_integrable hf hz).const_mul a),
    integral_const_mul]

/-- The diagonal weak generator identity in (e.identities) yields the
integrated squared response gradient, with its correction from the
nonlinear response. -/
public theorem ou_response_gradient_energy [DecidableEq ι]
    {X Z : (ι → ℝ) → ℂ} {G : (ι → ℝ) → ι → ℂ} {r : ℝ}
    (hX : MemLp X 2 μ) (hNX : 0 < (sqNorm μ X).toReal)
    (hreal : (l2Inner μ X Z).im = 0)
    (hgen : IsWeakGenerator μ Z G (fun φ =>
      -((((sqNorm μ X).toReal)⁻¹ : ℝ) * (X φ) -
        ((r ^ 2)⁻¹ : ℝ) * nonlinearResponse μ X Z φ))) :
    (∫ φ, ∑ x, ‖G φ x‖ ^ 2 ∂μ) =
      responseCoeff μ X Z - (r ^ 2)⁻¹ * (sqNorm μ (nonlinearResponse μ X Z)).toReal := by
  let α := responseCoeff μ X Z
  let W := nonlinearResponse μ X Z
  let n := (sqNorm μ X).toReal
  let s := (r ^ 2)⁻¹
  have hZ := hgen.1.1
  have hW : MemLp W 2 μ := hZ.sub (hX.const_mul (α : ℂ))
  have hsplit : Z = fun φ => W φ + (α : ℂ) * X φ :=
    funext fun φ => by rw [add_comm]; exact (nonlinearResponse_add μ X Z φ).symm
  have hXZ : l2Inner μ X Z = ((α * n : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re, α, n, responseCoeff, div_mul_cancel₀ _ hNX.ne']
    · simpa only [Complex.ofReal_im] using hreal
  have hZX : l2Inner μ Z X = ((α * n : ℝ) : ℂ) := by
    rw [ou_response_flip, hXZ, Complex.conj_ofReal]
  have hXW : l2Inner μ X W = 0 := by
    have hh := ou_response_inner_add_mul hX hW hX (α : ℂ)
    rw [← hsplit, hXZ, ou_response_self hX, Complex.ofReal_mul] at hh
    exact (add_eq_right.mp hh.symm)
  have hWZ : l2Inner μ W Z = ((sqNorm μ W).toReal : ℂ) := by
    have hWX : l2Inner μ W X = 0 := by rw [ou_response_flip, hXW, map_zero]
    conv_lhs => rw [show Z = _ from hsplit]
    rw [ou_response_inner_add_mul hW hW hX, hWX, mul_zero, add_zero, ou_response_self hW]
  have hZW : l2Inner μ Z W = ((sqNorm μ W).toReal : ℂ) := by
    rw [ou_response_flip, hWZ, Complex.conj_ofReal]
  have he := hgen.2.2 Z G hgen.1
  change _ = -l2Inner μ Z (fun φ => -(((n⁻¹ : ℝ) : ℂ) * X φ - (s : ℂ) * W φ)) at he
  have hh : (fun φ => -(((n⁻¹ : ℝ) : ℂ) * X φ - (s : ℂ) * W φ)) =
      (fun φ => (s : ℂ) * W φ + (-((n⁻¹ : ℝ) : ℂ)) * X φ) := by
    funext φ
    ring
  rw [hh, ou_response_inner_add_mul hZ (hW.const_mul _) hX] at he
  have hs : l2Inner μ Z (fun φ => (s : ℂ) * W φ) = (s : ℂ) * l2Inner μ Z W := by
    unfold l2Inner
    simp_rw [mul_left_comm (conj (Z _)) (s : ℂ), integral_const_mul]
  rw [hs, hZX, hZW] at he
  have hnorm : l2InnerField μ G G = ((∫ φ, ∑ x, ‖G φ x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    unfold l2InnerField
    simp_rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    exact integral_complex_ofReal
  rw [hnorm] at he
  have hre := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.add_re,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul] at hre
  rw [show -n⁻¹ * (α * n) = -α by field_simp [show n ≠ 0 from hNX.ne']] at hre
  linarith only [hre]

end Phi44.Proofs
