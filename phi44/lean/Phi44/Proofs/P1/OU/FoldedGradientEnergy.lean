module

public import Phi44.Proofs.P1.OU.SampledGradient
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Phi44.Proofs.P1.OU.GradientParseval

/-!
# Energy of the folded zero-mode gradient

The phase orthogonality identity computes the energy of the sampled
zero-mode gradient for any square-integrable single-site factor.
-/

open Filter MeasureTheory

namespace Phi44.Proofs

/-- The expected energy of a shifted single-site factor times the
folded test equals its square norm times the sampled coefficient energy. -/
public theorem ou_sampled_folded_gradient_energy
    (hPoisson : TorusPoissonSummation.Stmt) (h : SchwartzTestFn)
    {R b : ℝ} (hR : 0 < R) (hband : b < Real.pi * R)
    (hSupport : ∀ q, ouAngularFourier h q ≠ 0 → euclidNorm q ≤ b)
    {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    (hShift : ∀ x : TorusSite L, MeasurePreserving (fun (φ : TorusField L) y => φ (y + x)) μ μ)
    (v : TorusField L → ℂ) (hv : MemLp v 2 μ) :
    let c := fun j : TorusSite L => (((L : ℂ) ^ 2)⁻¹ * (R : ℂ)) *
      ouAngularFourier h (R • torusMomentumBZ j)
    let w := fun z : Site => ((R⁻¹ ^ 2 * h (R⁻¹ • WithLp.toLp 2 (fun k => (z k : ℝ))) : ℝ) : ℂ)
    (∫ ψ, ∑ x, ‖ouFold (toTorusSite L) w x * torusShift L x v ψ‖ ^ 2 ∂μ) =
      (R ^ 2 * ∑ j, ‖c j‖ ^ 2) * lpNorm v 2 μ ^ 2 := by
  intro c w
  let k := (R : ℂ) * ((L : ℂ) ^ 2)⁻¹
  let V : TorusSite L → TorusField L → TorusSite L → ℂ :=
    fun j ψ x => Complex.exp (wavePhase j x * Complex.I) * torusShift L x (fun y => (k * c j) * v y) ψ
  have hP (x : TorusSite L) :
      k * (∑ j, c j * Complex.exp (wavePhase j x * Complex.I)) = ouFold (toTorusSite L) w x :=
    ou_sampled_gradient_fold hPoisson h hR hband hSupport x
  have hEq (ψ : TorusField L) (x : TorusSite L) :
      ouFold (toTorusSite L) w x * torusShift L x v ψ = ∑ j, V j ψ x := by
    rw [← hP x]
    simp only [V, torusShift, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hEq]
  rw [ou_phased_gradient_parseval hShift Finset.univ (fun j y => (k * c j) * v y)
    (fun j _ => hv.const_mul _) V (fun _ _ _ => Eventually.of_forall fun _ => rfl)]
  have he (j : TorusSite L) : lpNorm (fun ψ => (k * c j) * v ψ) 2 μ =
      ‖k‖ * ‖c j‖ * lpNorm v 2 μ := by
    change lpNorm ((k * c j) • v) 2 μ = _
    rw [lpNorm_const_smul, coe_nnnorm, norm_mul]
  have hCard : (Fintype.card (TorusSite L) : ℝ) = (L : ℝ) ^ 4 := by
    simp [Fintype.card_pi, Finset.prod_const]
  have hScale : (Fintype.card (TorusSite L) : ℝ) * ‖k‖ ^ 2 = R ^ 2 := by
    rw [hCard]
    simp only [k, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    field_simp [hL]
  simp_rw [he, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum, ← mul_assoc, hScale]

/-- At every torus site, the folded Schwartz weight is real. -/
public theorem ou_folded_real_weight {L : ℕ} [NeZero L] (a : Site → ℝ) (x : TorusSite L) :
    ouFold (toTorusSite L) (fun z => (a z : ℂ)) x = ((ouFold (toTorusSite L) a x : ℝ) : ℂ) := by
  unfold ouFold
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun z => by split_ifs <;> simp

end Phi44.Proofs
