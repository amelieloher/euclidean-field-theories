module

public import Phi44.Proofs.S12.Metric.MeanProducts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Centering the one-step mean of the transported form

The terms linear in the fine form fluctuation cancel after averaging.
The terms linear in the link error are isolated as the mean link,
and the remaining products are those estimated at paper line 3980.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {Ω X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [Fintype X]

private theorem metric_mean_fixed_sandwich (A : Matrix Y X ℝ) (B : Ω → Matrix X X ℝ)
    (C : Matrix X Y ℝ) (hB : ∀ x u, Integrable (fun ω => B ω x u) μ) (y z : Y) :
    Integrable (fun ω => (A * B ω * C) y z) μ ∧
      ∫ ω, (A * B ω * C) y z ∂μ = (A * Matrix.of (fun x u => ∫ ω, B ω x u ∂μ) * C) y z := by
  simp only [Matrix.mul_apply, sum_mul, Matrix.of_apply]
  have hi (x u) := ((hB x u).const_mul (A y x)).mul_const (C u z)
  have hj (u) := integrable_finsetSum univ (fun x _ => hi x u)
  refine ⟨integrable_finsetSum _ (fun u _ => hj u), ?_⟩
  rw [integral_finsetSum _ (fun u _ => hj u)]
  simp_rw [integral_finsetSum _ (fun x _ => hi x _), integral_mul_const, integral_const_mul]

private theorem metric_mean_left_linear (A : Matrix Y X ℝ) (E : Ω → Matrix X Y ℝ)
    (hE : ∀ x y, Integrable (fun ω => E ω x y) μ) (y z : Y) :
    Integrable (fun ω => (A * E ω) y z) μ ∧
      ∫ ω, (A * E ω) y z ∂μ = (A * Matrix.of (fun x u => ∫ ω, E ω x u ∂μ)) y z := by
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hi (x) := (hE x z).const_mul (A y x)
  refine ⟨integrable_finsetSum _ (fun x _ => hi x), ?_⟩
  rw [integral_finsetSum _ (fun x _ => hi x)]
  simp_rw [integral_const_mul]

private theorem metric_mean_right_linear (E : Ω → Matrix X Y ℝ) (A : Matrix X Y ℝ)
    (hE : ∀ x y, Integrable (fun ω => E ω x y) μ) (y z : Y) :
    Integrable (fun ω => ((E ω)ᵀ * A) y z) μ ∧
      ∫ ω, ((E ω)ᵀ * A) y z ∂μ = ((Matrix.of (fun x u => ∫ ω, E ω x u ∂μ))ᵀ * A) y z := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  have hi (x) := (hE x y).mul_const (A x z)
  refine ⟨integrable_finsetSum _ (fun x _ => hi x), ?_⟩
  rw [integral_finsetSum _ (fun x _ => hi x)]
  simp_rw [integral_mul_const]

/-- Equations (3903)–(3906), grouping the last two products together.
The use of linearity comes with integrability of each term. -/
public theorem metric_mean_expansion [IsProbabilityMeasure μ]
    (J : Matrix X Y ℝ) (Qbar : Matrix X X ℝ) (E : Ω → Matrix X Y ℝ)
    (Q₀ : Ω → Matrix X X ℝ)
    (hE : ∀ x y, MemLp (fun ω => E ω x y) 2 μ)
    (hQ : ∀ x u, MemLp (fun ω => Q₀ ω x u) 2 μ ∧ ∫ ω, Q₀ ω x u ∂μ = 0)
    (y z : Y) :
    let F := fun ω => ((J + E ω)ᵀ * (Qbar + Q₀ ω) * (J + E ω)) y z
    let R := fun ω => ((E ω)ᵀ * Qbar * E ω + Jᵀ * Q₀ ω * E ω +
      (E ω)ᵀ * Q₀ ω * (J + E ω)) y z
    let Ebar := Matrix.of fun x y => ∫ ω, E ω x y ∂μ
    Integrable R μ →
    Integrable F μ ∧
      (∫ ω, F ω ∂μ) - (Jᵀ * Qbar * J) y z =
        (Jᵀ * Qbar * Ebar + Ebarᵀ * Qbar * J) y z + ∫ ω, R ω ∂μ := by
  intro F R Ebar hR
  let L := fun ω => (Jᵀ * Qbar * E ω) y z
  let K := fun ω => ((E ω)ᵀ * Qbar * J) y z
  let S := fun ω => (Jᵀ * Q₀ ω * J) y z
  let d := (Jᵀ * Qbar * J) y z
  have he (ω : Ω) : F ω = d + L ω + K ω + S ω + R ω := by
    have hh : (J + E ω)ᵀ * (Qbar + Q₀ ω) * (J + E ω) =
        Jᵀ * Qbar * J + Jᵀ * Qbar * E ω + (E ω)ᵀ * Qbar * J + Jᵀ * Q₀ ω * J +
        ((E ω)ᵀ * Qbar * E ω + Jᵀ * Q₀ ω * E ω + (E ω)ᵀ * Q₀ ω * (J + E ω)) := by
      simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      abel
    exact congrArg (fun M : Matrix Y Y ℝ => M y z) hh
  have hEi (x y) : Integrable (fun ω => E ω x y) μ :=
    memLp_one_iff_integrable.mp ((hE x y).mono_exponent (by norm_num))
  have hQi (x u) : Integrable (fun ω => Q₀ ω x u) μ :=
    memLp_one_iff_integrable.mp ((hQ x u).1.mono_exponent (by norm_num))
  have hL : Integrable L μ ∧ ∫ ω, L ω ∂μ = (Jᵀ * Qbar * Ebar) y z :=
    metric_mean_left_linear (Jᵀ * Qbar) E hEi y z
  have hK : Integrable K μ ∧ ∫ ω, K ω ∂μ = (Ebarᵀ * Qbar * J) y z := by
    simpa only [K, Matrix.mul_assoc] using metric_mean_right_linear E (Qbar * J) hEi y z
  have hS : Integrable S μ ∧ ∫ ω, S ω ∂μ = 0 := by
    have h := metric_mean_fixed_sandwich Jᵀ Q₀ J hQi y z
    have hzero : (Matrix.of fun x u => ∫ ω, Q₀ ω x u ∂μ) = (0 : Matrix X X ℝ) := by
      ext x u
      exact (hQ x u).2
    simpa only [hzero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply] using h
  have hd : Integrable (fun _ : Ω => d) μ := integrable_const _
  have hf : F = (fun _ => d) + L + K + S + R := funext he
  rw [hf]
  refine ⟨(((hd.add hL.1).add hK.1).add hS.1).add hR, ?_⟩
  have ha := integral_add (((hd.add hL.1).add hK.1).add hS.1) hR
  have hb := integral_add ((hd.add hL.1).add hK.1) hS.1
  have hc := integral_add (hd.add hL.1) hK.1
  have hh := integral_add hd hL.1
  simp only [Pi.add_apply] at ha hb hc hh
  simp only [Pi.add_apply]
  rw [ha, hb, hc, hh, integral_const, probReal_univ, one_smul,
    hL.2, hK.2, hS.2, Matrix.add_apply]
  change d + _ + _ + _ + _ - d = _
  ring

end Phi44.Proofs
