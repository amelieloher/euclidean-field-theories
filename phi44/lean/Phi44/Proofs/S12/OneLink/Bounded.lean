module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7b.Mix.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Bounded higher derivatives of the conditional potential

`conditionalPotential b V φ' = V + ½ ⟨φ, T*T φ⟩ - ⟨T*φ', φ⟩ + ½|φ'|²` has bounded derivatives of order at least two if `V` has
(paper lines 1233–1237).
-/

open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {b N' : ℕ} [NeZero b] [NeZero N']

public theorem hasBoundedHigherDerivs_add {X : Type*} [Fintype X] {f g : (X → ℝ) → ℝ}
    (hf : HasBoundedHigherDerivs f) (hg : HasBoundedHigherDerivs g) :
    HasBoundedHigherDerivs (fun φ => f φ + g φ) := by
  refine ⟨hf.contDiff.add hg.contDiff, fun n hn => ?_⟩
  obtain ⟨C₁, h₁⟩ := hf.bounded n hn
  obtain ⟨C₂, h₂⟩ := hg.bounded n hn
  refine ⟨C₁ + C₂, fun φ => ?_⟩
  have h : iteratedFDeriv ℝ n (f + g) φ = iteratedFDeriv ℝ n f φ + iteratedFDeriv ℝ n g φ :=
    iteratedFDeriv_add_apply ((hf.contDiff.of_le (by simp)).contDiffAt) ((hg.contDiff.of_le (by simp)).contDiffAt)
  change ‖iteratedFDeriv ℝ n (f + g) φ‖ ≤ C₁ + C₂
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (h₁ φ) (h₂ φ))

theorem oneLink_zero_regular {N : ℕ} [NeZero N] : IsRegularEnergy (fun _ : TorusField N => (0 : ℝ)) := by
  refine ⟨contDiff_const, fun _ => rfl, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun k hk => ?_⟩
  exact ⟨0, fun φ => by
    rw [iteratedFDeriv_const_of_ne (by omega)]
    simp⟩

/-- A linear function has bounded higher derivatives. -/
public theorem oneLink_linear_bounded {N : ℕ} [NeZero N] (f : TorusField N) :
    HasBoundedHigherDerivs (fun φ => -(f ⬝ᵥ φ)) := by
  have h := (mix_shifted_derivatives (oneLink_zero_regular (N := N)) 0 f).1
  convert h using 2
  simp

/-- `V` with bounded higher derivatives gives a conditional potential with bounded higher derivatives. -/
public theorem oneLink_cond_bounded {V : TorusField (b * N') → ℝ} (hV : HasBoundedHigherDerivs V)
    (φ' : TorusField N') : HasBoundedHigherDerivs (conditionalPotential b V φ') := by
  have hconst (c : ℝ) : HasBoundedHigherDerivs (fun _ : TorusField (b * N') => c) :=
    ⟨contDiff_const, fun k hk => ⟨0, fun φ => by
      rw [iteratedFDeriv_const_of_ne (by omega)]; simp⟩⟩
  have hquad := (mix_quadratic_derivatives (A := (blockAvg b N')ᵀ * blockAvg b N')
    (by simp [Matrix.IsSymm, Matrix.transpose_mul])).1
  have hlin := oneLink_linear_bounded ((blockAvg b N')ᵀ *ᵥ φ')
  have h := hasBoundedHigherDerivs_add (hasBoundedHigherDerivs_add (hasBoundedHigherDerivs_add hV hquad) hlin)
    (hconst (1 / 2 * ∑ y, φ' y ^ 2))
  convert h using 1
  funext φ
  simp only [conditionalPotential]
  have e1 : ∑ y, ((blockAvg b N' *ᵥ φ) y - φ' y) ^ 2 =
      φ ⬝ᵥ (((blockAvg b N')ᵀ * blockAvg b N') *ᵥ φ) - 2 * (((blockAvg b N')ᵀ *ᵥ φ') ⬝ᵥ φ) + ∑ y, φ' y ^ 2 := by
    have a1 : ∑ y, (blockAvg b N' *ᵥ φ) y ^ 2 = φ ⬝ᵥ (((blockAvg b N')ᵀ * blockAvg b N') *ᵥ φ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      simp [dotProduct, sq]
    have a2 : ∑ y, (blockAvg b N' *ᵥ φ) y * φ' y = ((blockAvg b N')ᵀ *ᵥ φ') ⬝ᵥ φ := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct]
    calc ∑ y, ((blockAvg b N' *ᵥ φ) y - φ' y) ^ 2
        = ∑ y, (blockAvg b N' *ᵥ φ) y ^ 2 - 2 * ∑ y, (blockAvg b N' *ᵥ φ) y * φ' y + ∑ y, φ' y ^ 2 := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by rw [a1, a2]
  rw [e1]
  ring

end Phi44.Proofs
