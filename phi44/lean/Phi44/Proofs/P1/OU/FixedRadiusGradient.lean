module

public import Phi44.Statements.S1314.Columns
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Phi44.Proofs.P1.OU.CorrectorComparison
import Phi44.Proofs.P1.OU.GradientParseval
import Phi44.Proofs.P1.OU.ResponseWitnesses
import Phi44.Proofs.S1314.Analytic.TorusForm

/-!
# The fixed-radius slow gradient and the zero-mode corrector

The normalized gradient in line 4971 is a finite sum of phased correctors.
Replacing each by the zero-mode corrector leaves orthogonal errors and is
therefore controlled by the weighted sum of their squared norms.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
private theorem ou_corrector_ratio_diff {μ : Measure (TorusField L)}
    (u v : TorusField L → ℂ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (ρ E P : ℝ) (hρ : |ρ - 1| ≤ E) (hV : lpNorm v 2 μ ≤ 1) (hP : lpNorm (u - v) 2 μ ≤ P) :
    lpNorm (fun φ => (ρ : ℂ) * u φ - v φ) 2 μ ≤ (1 + E) * P + E := by
  have he : (fun φ => (ρ : ℂ) * u φ - v φ) =
      (ρ : ℂ) • (u - v) + (((ρ - 1 : ℝ) : ℂ) • v) := by
    funext φ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hρ' : |ρ| ≤ 1 + E := by
    have hh := abs_add_le (ρ - 1) 1
    rw [sub_add_cancel, abs_one] at hh
    linarith only [hh, hρ]
  have hE : 0 ≤ E := (abs_nonneg _).trans hρ
  rw [he]
  refine (lpNorm_add_le ((hu.sub hv).const_smul _) (by norm_num)).trans ?_
  rw [lpNorm_const_smul, lpNorm_const_smul]
  simp only [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul hρ' hP lpNorm_nonneg (by positivity))
    ((mul_le_mul hρ hV lpNorm_nonneg hE).trans_eq (mul_one E))

/-- The comparison underlying line 4971, in the integrated field norm. The
term with the zero-mode corrector keeps the original trigonometric
polynomial in the torus site. -/
public theorem ou_fixed_radius_gradient_error (hBridge : TorusSectorResponseBridge.Stmt)
    (mass g r : ℝ) (hg : 0 < g) (hr : 0 < r)
    (A : TorusSite L → ℝ) (Z : TorusSite L → TorusField L → ℂ)
    (G : TorusSite L → TorusField L → TorusSite L → ℂ)
    (u : TorusSite L → TorusField L → TorusSite L → ℂ)
    (U : TorusSite L → TorusSite L → TorusField L → TorusSite L → ℂ)
    (hZ : ∀ j, IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) r (A j) (Z j) (G j))
    (hu : ∀ j, IsHResolvent (torusGibbs L mass g) mass g r
      (fun _ x => Complex.exp (wavePhase j x * Complex.I)) (u j) (U j))
    (J : Finset (TorusSite L)) (c : TorusSite L → ℂ) (E : TorusSite L → ℝ)
    (hE : ∀ j ∈ J,
      |r ^ 2 * A j / responseCoeff (torusGibbs L mass g) (wave j) (Z j) - 1| ≤ E j) :
    let μ := torusGibbs L mass g
    let α := fun j => responseCoeff μ (wave j) (Z j)
    let v := fun φ => u 0 φ 0
    (∫ φ, ∑ x, ‖(∑ j ∈ J, c j * ((L : ℂ) ^ 2 * (G j φ x / (α j : ℂ)))) -
      (∑ j ∈ J, c j * Complex.exp (wavePhase j x * Complex.I)) * torusShift L x v φ‖ ^ 2 ∂μ) ≤
      (Fintype.card (TorusSite L) : ℝ) *
        ∑ j ∈ J, ‖c j‖ ^ 2 * ((1 + E j) * (8 * r ^ 2 * momNorm j) + E j) ^ 2 := by
  intro μ α v
  let ρ := fun j => r ^ 2 * A j / α j
  let Phase := fun (j x : TorusSite L) => Complex.exp (wavePhase j x * Complex.I)
  let d := fun j φ => (ρ j : ℂ) * u j φ 0 - v φ
  let V := fun j φ x => Phase j x * torusShift L x (fun ψ => c j * d j ψ) φ
  have h₀ (x : TorusSite L) : Phase 0 x = 1 := by simp [Phase, wavePhase]
  have hv : IsCorrector μ mass g r (u 0) (U 0) := by
    have hu₀ := hu 0
    change IsHResolvent μ mass g r (fun _ x => Phase 0 x) (u 0) (U 0) at hu₀
    simpa only [IsCorrector, h₀] using hu₀
  have hvS (x : TorusSite L) : ∀ᵐ φ ∂μ, u 0 φ x = torusShift L x v φ := by
    have he := (hBridge L mass g hg r hr 0 (A 0) (Z 0) (G 0) (hZ 0) (u 0) (U 0) (hu 0)).2.1 x
    change ∀ᵐ φ ∂μ, u 0 φ x = Phase 0 x * torusShift L x v φ at he
    simpa only [h₀, one_mul] using he
  have hvN := ou_corrector_zero_component_le_one mass g hg hr hv hvS
  have hvL : MemLp v 2 μ := ((hv.2.2.1 0).1.1)
  have huL (j : TorusSite L) : MemLp (fun φ => u j φ 0) 2 μ := (((hu j).2.2.1 0).1.1)
  have hdL (j : TorusSite L) : MemLp (d j) 2 μ := ((huL j).const_mul (ρ j : ℂ)).sub hvL
  have hd (j : TorusSite L) (hj : j ∈ J) :
      lpNorm (d j) 2 μ ≤ (1 + E j) * (8 * r ^ 2 * momNorm j) + E j :=
    ou_corrector_ratio_diff _ v (huL j) hvL (ρ j) (E j) _ (hE j hj) hvN
      (ou_response_corrector_momentum_diff_le hBridge mass g hg j hr (A j) (A 0) (Z j) (Z 0)
        (G j) (G 0) (hZ j) (hZ 0) (hu j) hv)
  have he (j x : TorusSite L) : ∀ᵐ φ ∂μ,
      (L : ℂ) ^ 2 * (G j φ x / (α j : ℂ)) =
        (ρ j : ℂ) * Phase j x * torusShift L x (fun ψ => u j ψ 0) φ := by
    have hh := ou_normalized_response_gradient hBridge mass g hg r hr j (A j) (Z j)
      (G j) (hZ j) (u j) (U j) (hu j) x
    simpa only [ρ, Phase, α, μ, Complex.ofReal_div] using hh
  have hAE : ∀ᵐ φ ∂μ, ∀ x, ∀ j, (L : ℂ) ^ 2 * (G j φ x / (α j : ℂ)) =
        (ρ j : ℂ) * Phase j x * torusShift L x (fun ψ => u j ψ 0) φ := by
    rw [eventually_all]
    intro x
    rw [eventually_all]
    exact fun j => he j x
  have hNorm_eq : ∀ᵐ φ ∂μ, (∑ x, ‖(∑ j ∈ J, c j * ((L : ℂ) ^ 2 * (G j φ x / (α j : ℂ)))) -
        (∑ j ∈ J, c j * Phase j x) * torusShift L x v φ‖ ^ 2) =
      ∑ x, ‖∑ j ∈ J, V j φ x‖ ^ 2 := by
    filter_upwards [hAE] with φ hφ
    apply Finset.sum_congr rfl
    intro x _
    congr 2
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hφ x j]
    dsimp only [V, d, torusShift]
    ring
  rw [integral_congr_ae hNorm_eq, ou_phased_gradient_parseval
    (measurePreserving_torusGibbs_shift mass g) J (fun j φ => c j * d j φ)
    (fun j _ => (hdL j).const_mul _) V (fun _ _ _ => Eventually.of_forall fun _ => rfl)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
  change lpNorm (c j • d j) 2 μ ^ 2 ≤ _
  rw [lpNorm_const_smul, coe_nnnorm, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (hd j hj) 2) (sq_nonneg _)

end Phi44.Proofs
