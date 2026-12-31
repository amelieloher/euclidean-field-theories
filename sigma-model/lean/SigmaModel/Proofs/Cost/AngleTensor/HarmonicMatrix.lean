module

public import SigmaModel.Statements.Cost.Angles
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Trace
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Degree-two harmonic matrices

The conversion of the normalized second harmonic to the centred second moment
in the proof of CostAngleTensor (L5020–L5032).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open Matrix

namespace SigmaModel.CostAngleTensor

noncomputable section

/-- The matrix of the ordered components of a rank-two tensor. -/
def tensorMatrix {n : ℕ} : Tensor n 2 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun T := Matrix.of fun i j => T ![i, j]
  map_add' T U := by ext i j; rfl
  map_smul' a T := by ext i j; rfl

private def identityTensor (n : ℕ) : Tensor n 2 :=
  WithLp.toLp 2 (fun i => if i 0 = i 1 then 1 else 0)

private theorem power_apply {n : ℕ} (v : Amb n) (i : Fin 2 → Fin n) :
    tensorPow 2 v i = v (i 0) * v (i 1) := by
  simp [tensorPow, Fin.prod_univ_two]

private theorem dot_self {n : ℕ} (v : Amb n) : ∑ j, v j * v j = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [pow_two]

private theorem centred_mem {n : ℕ} (v : Sph n) (hn : 0 < n) :
    tensorPow 2 (v : Amb n) - (n : ℝ)⁻¹ • identityTensor n ∈ symTraceless n 2 := by
  have hv : ∑ j, (v : Amb n) j * (v : Amb n) j = 1 := by
    rw [dot_self]; simp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  constructor
  · intro σ i
    have hσ : σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0 := by
      have hd : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      have h (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases h (σ 0) with h0 | h0 <;> rcases h (σ 1) with h1 | h1 <;> simp_all
    rcases hσ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · change (tensorPow 2 (v : Amb n) - (n : ℝ)⁻¹ • identityTensor n) (i ∘ σ) = _
      simp [identityTensor, power_apply, Function.comp_apply, h0, h1]
    · change (tensorPow 2 (v : Amb n) - (n : ℝ)⁻¹ • identityTensor n) (i ∘ σ) = _
      simp [identityTensor, power_apply, Function.comp_apply, h0, h1, mul_comm, eq_comm]
  · intro a b hab i
    fin_cases a <;> fin_cases b <;> simp_all [identityTensor, power_apply,
      Finset.sum_sub_distrib]

private theorem identity_orthogonal {n : ℕ} (T : Tensor n 2)
    (hT : T ∈ symTraceless n 2) : inner ℝ (identityTensor n) T = 0 := by
  rw [PiLp.inner_apply]
  simp only [identityTensor, RCLike.inner_apply, RCLike.conj_to_real,
    WithLp.ofLp_toLp]
  simpa [mul_ite, mul_comm] using
    Bg.Harmonics.sum_eq_zero_of_trace T hT (a := (0 : Fin 2)) (b := 1)
      (by decide) (fun _ => 1) (fun _ _ _ => rfl)

private theorem projection_eq {n : ℕ} (hn : 0 < n) (v : Sph n) :
    (symTraceless n 2).starProjection (tensorPow 2 (v : Amb n)) =
      tensorPow 2 (v : Amb n) - (n : ℝ)⁻¹ • identityTensor n := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (centred_mem v hn)
  intro T hT
  rw [sub_sub_cancel, real_inner_smul_left, identity_orthogonal T hT, mul_zero]

/-- The normalization factor is positive and depends only on the target dimension. -/
theorem harmonic_matrix (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Sph n,
      tensorMatrix (harmonic 2 (v : Amb n)) =
        c • (vecMulVec (v : Amb n) (v : Amb n) - (n : ℝ)⁻¹ • 1) := by
  obtain ⟨P, c, hp⟩ := Bg.Harmonics.proof n 2 hn
  refine ⟨c, hp.1, fun v => ?_⟩
  rw [← (Bg.HarmonicDefs.proof n 2 P c hp).2 v, Bg.spinHarmonic,
    (Bg.HarmonicDefs.proof n 2 P c hp).1, show Bg.spinPower 2 (v : Amb n) =
      tensorPow 2 (v : Amb n) from rfl, projection_eq (by omega)]
  simp only [map_smul, map_sub]
  congr 1
  ext i j
  change tensorPow 2 (v : Amb n) ![i, j] - (n : ℝ)⁻¹ * identityTensor n ![i, j] = _
  simp [power_apply, vecMulVec_apply, identityTensor, Matrix.one_apply]

end

end SigmaModel.CostAngleTensor
