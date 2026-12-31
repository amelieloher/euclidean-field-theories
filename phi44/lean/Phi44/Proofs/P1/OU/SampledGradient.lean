module

public import Phi44.Proofs.P1.OU.SampledTorus
public import Phi44.Proofs.P1.OU.FoldingSquares

/-!
# Recovering the weights of the fixed-radius gradient

Testing on a field supported at one torus site extracts the weight
identity from Poisson summation. The resulting Fourier polynomial is
the periodized sample used in paper lines 4971–4973.
-/

namespace Phi44.Proofs

/-- At each torus site the Fourier polynomial is the folded, rescaled
sample coefficient multiplying the translated zero-mode corrector. -/
public theorem ou_sampled_gradient_fold (hPoisson : TorusPoissonSummation.Stmt) (h : SchwartzTestFn)
    {R b : ℝ} (hR : 0 < R) (hband : b < Real.pi * R)
    (hSupport : ∀ q, ouAngularFourier h q ≠ 0 → euclidNorm q ≤ b)
    {L : ℕ} [NeZero L] (x : TorusSite L) :
    let c := fun j : TorusSite L => (((L : ℂ) ^ 2)⁻¹ * (R : ℂ)) *
      ouAngularFourier h (R • torusMomentumBZ j)
    (R : ℂ) * ((L : ℂ) ^ 2)⁻¹ * (∑ j, c j * Complex.exp (wavePhase j x * Complex.I)) =
      ouFold (toTorusSite L) (fun z => ((R⁻¹ ^ 2 *
        h (R⁻¹ • WithLp.toLp 2 (fun k => (z k : ℝ))) : ℝ) : ℂ)) x := by
  classical
  intro c
  let ψ : TorusField L := fun y => if y = x then 1 else 0
  have hw (j : TorusSite L) : wave j ψ = waveCoeff j x := by
    unfold wave
    rw [Finset.sum_eq_single x]
    · simp [ψ]
    · intro y _ hne
      simp [ψ, hne]
    · simp
  have hψ (z : Site) :
      (ouSampleWeight h R z : ℂ) * (periodize L ψ z : ℂ) =
        if toTorusSite L z = x then (ouSampleWeight h R z : ℂ) else 0 := by
    change (ouSampleWeight h R z : ℂ) * (ψ (toTorusSite L z) : ℂ) = _
    by_cases hz : toTorusSite L z = x <;> simp [ψ, hz]
  have hP := ou_sampled_torus_test hPoisson h hR hband hSupport ψ
  simp_rw [hψ, hw] at hP
  have he (z : Site) :
      ((R⁻¹ ^ 2 * h (R⁻¹ • WithLp.toLp 2 (fun k => (z k : ℝ))) : ℝ) : ℂ) =
        (R : ℂ) * (ouSampleWeight h R z : ℂ) := by
    unfold ouSampleWeight
    norm_cast
    field_simp [hR.ne']
  simp_rw [he]
  unfold ouFold
  have hMul (z : Site) :
      (if toTorusSite L z = x then (R : ℂ) * (ouSampleWeight h R z : ℂ) else 0) =
        (R : ℂ) * (if toTorusSite L z = x then (ouSampleWeight h R z : ℂ) else 0) := by
    split_ifs <;> simp
  simp_rw [hMul]
  rw [tsum_mul_left, hP]
  simp only [c, waveCoeff, mul_assoc]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Phi44.Proofs
