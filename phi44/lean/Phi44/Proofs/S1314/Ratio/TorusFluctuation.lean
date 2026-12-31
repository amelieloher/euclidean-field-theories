module

public import Phi44.Proofs.S1314.Ratio.Variance
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.Ratio.TestAlgebra
import Phi44.Proofs.S12.Step.GradientDifference
import Phi44.Proofs.S1314.Cubic.ChainContraction
import Phi44.Proofs.S1314.TwoGrad.WeakLinear

/-!
# The normalized spin response and its conditional fluctuation

At line 5350, the recent and earlier terms have coefficients
`1/(g_m α_R)` and `1/(g_m α_{R'})` before division by the tested length.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Ratio

/-- Subtraction of the responses after division by their coefficients
cancels the linear wave, including in the weak gradient. -/
public theorem normalized_response_weak_grad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → ℝ)} {X Z Z' : (ι → ℝ) → ℂ}
    {G G' : (ι → ℝ) → ι → ℂ} (hZ : IsWeakGrad μ Z G) (hZ' : IsWeakGrad μ Z' G')
    {α α' q : ℝ} (hα : 0 < α) (hα' : 0 < α')
    (ha : responseCoeff μ X Z = α) (ha' : responseCoeff μ X Z' = α') :
    IsWeakGrad μ
      (fun φ => ((q⁻¹ : ℝ) : ℂ) * (nonlinearResponse μ X Z φ / (α : ℂ) -
        nonlinearResponse μ X Z' φ / (α' : ℂ)))
      (fun φ x => ((q⁻¹ : ℝ) : ℂ) * (G φ x / (α : ℂ) - G' φ x / (α' : ℂ))) := by
  let c : ℂ := ((q⁻¹ : ℝ) : ℂ) / (α : ℂ)
  let c' : ℂ := -(((q⁻¹ : ℝ) : ℂ) / (α' : ℂ))
  have h := TwoGrad.weakGrad_lincomb hZ hZ' c c'
  have he (φ : ι → ℝ) : c * Z φ + c' * Z' φ =
      ((q⁻¹ : ℝ) : ℂ) * (nonlinearResponse μ X Z φ / (α : ℂ) -
        nonlinearResponse μ X Z' φ / (α' : ℂ)) := by
    have hα₀ : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    have hα₀' : (α' : ℂ) ≠ 0 := by exact_mod_cast hα'.ne'
    simp only [c, c', nonlinearResponse, ha, ha']
    field_simp
    ring
  have hg (φ : ι → ℝ) (x : ι) : c * G φ x + c' * G' φ x =
      ((q⁻¹ : ℝ) : ℂ) * (G φ x / (α : ℂ) - G' φ x / (α' : ℂ)) := by
    dsimp only [c, c']
    ring
  rwa [funext he, funext (fun φ => funext (hg φ))] at h

/-- The gap between the spin norm and the conditional norm is bounded
by the recent gradient and the norm of the earlier response. -/
public theorem normalized_fluctuation (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    let μ : Measure (TorusField (C.side 0)) := C.extLaw 0
    let ν : Measure (TorusField (C.side j)) := C.extLaw (j + 1)
    ∀ (W W' : TorusField (C.side 0) → ℂ) (GF : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ)
      (α α' q R A : ℝ), 0 < α → 1 ≤ α' → 0 < q → 0 < R → 0 ≤ A →
      MemLp W 2 μ → MemLp W' 2 μ →
      let F (φ : TorusField (C.side 0)) := ((q⁻¹ : ℝ) : ℂ) *
        (W φ / (α : ℂ) - W' φ / (α' : ℂ))
      IsWeakGrad μ F GF →
      (∀ ψ, C.condVarUp 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega) F ψ ≤
        ENNReal.ofReal (A ^ 2) * C.condSqUp 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega)
          (fun φ => ∑ x, ‖GF φ x‖ₑ ^ 2) ψ) →
      let P := C.spinsTo j hj W
      |Real.sqrt (sqNorm μ W).toReal / (α * q * R) - Real.sqrt (sqNorm ν P).toReal / (α * q * R)| ≤
        Real.sqrt 2 * (A / R * Real.sqrt (sqNormField μ GF).toReal + Real.sqrt (sqNorm μ W').toReal / (q * R)) := by
  intro C μ ν W W' GF α α' q R A hα hα' hq hR hA hW hW' F hF hT P
  have hα₀' := zero_lt_one.trans_le hα'
  let u := fun φ => ((1 / (α' * q) : ℝ) : ℂ) * W' φ
  have hu : MemLp u 2 μ := hW'.const_mul _
  have h := projection_norm_gap hD hCons hDom hg j hj F u GF hF hu A hA hT
  have he : F + u = fun φ => ((1 / (α * q) : ℝ) : ℂ) * W φ := by
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have haC : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    have haC' : (α' : ℂ) ≠ 0 := by exact_mod_cast hα₀'.ne'
    funext φ
    simp only [F, u, Pi.add_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_inv]
    field_simp
    ring
  have hP : MemLp P 2 ν := (S12Step.spinsTo_memLp hD hCons hg j hj W hW).1
  change |Real.sqrt (sqNorm μ (F + u)).toReal - Real.sqrt (sqNorm ν (C.spinsTo j hj (F + u))).toReal| ≤
    Real.sqrt 2 * (A * Real.sqrt (sqNormField μ GF).toReal + Real.sqrt (sqNorm μ u).toReal) at h
  rw [he, cubic_spinsTo_const_mul C j hj] at h
  let c₀ : ℂ := ((1 / (α * q) : ℝ) : ℂ)
  change |Real.sqrt (sqNorm μ (fun φ => c₀ * W φ)).toReal -
    Real.sqrt (sqNorm ν (fun ψ => c₀ * P ψ)).toReal| ≤ _ at h
  rw [scalar_norm_mul hW c₀, scalar_norm_mul hP c₀] at h
  dsimp only [c₀] at h
  have hU := scalar_norm_mul hW' ((1 / (α' * q) : ℝ) : ℂ)
  change Real.sqrt (sqNorm μ u).toReal = _ at hU
  rw [hU, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (α * q)),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (α' * q))] at h
  have hh : |Real.sqrt (sqNorm μ W).toReal / (α * q) - Real.sqrt (sqNorm ν P).toReal / (α * q)| / R ≤
      Real.sqrt 2 * (A * Real.sqrt (sqNormField μ GF).toReal +
        (1 / (α' * q)) * Real.sqrt (sqNorm μ W').toReal) / R := by
    apply div_le_div_of_nonneg_right _ hR.le
    convert h using 1
    congr 1
    ring
  rw [← abs_of_pos hR, ← abs_div, abs_of_pos hR, sub_div, div_div, div_div] at hh
  refine hh.trans ?_
  rw [mul_div_assoc, add_div]
  have haux : (1 / (α' * q) * Real.sqrt (sqNorm μ W').toReal) / R ≤
      Real.sqrt (sqNorm μ W').toReal / (q * R) := by
    rw [one_div, inv_mul_eq_div, div_div]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hα')
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [show A * Real.sqrt (sqNormField μ GF).toReal / R =
    A / R * Real.sqrt (sqNormField μ GF).toReal by ring]
  exact add_le_add le_rfl haux

end Phi44.Proofs.Ratio
