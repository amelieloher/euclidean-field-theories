module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Products of Schwartz functions on separate variables
-/

open Filter Function Finset
open scoped SchwartzMap ContDiff

namespace Phi44.Proofs.Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_iteratedFDeriv_comp_le_of_opNorm_le_one
    {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) (g : 𝓢(W, U)) (x : V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (g ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n g (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (g.smooth ⊤) x (by simp)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hL)))

private theorem product_decay (g : 𝓢(ℝ, ℝ)) (f : 𝓢(E, F)) (k n : ℕ) :
    ∃ C : ℝ, ∀ z : ℝ × E, ‖z‖ ^ k *
      ‖iteratedFDeriv ℝ n (fun y : ℝ × E => g y.1 • f y.2) z‖ ≤ C := by
  let L : (ℝ × E) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ E
  let R : (ℝ × E) →L[ℝ] E := ContinuousLinearMap.snd ℝ ℝ E
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x => by
    rw [one_mul]
    exact norm_fst_le x
  have hR : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound R zero_le_one fun x => by
    rw [one_mul]
    exact norm_snd_le x
  refine ⟨∑ i ∈ range (n + 1), (n.choose i : ℝ) *
    (SchwartzMap.seminorm ℝ k i g * SchwartzMap.seminorm ℝ 0 (n - i) f +
      SchwartzMap.seminorm ℝ 0 i g * SchwartzMap.seminorm ℝ k (n - i) f), ?_⟩
  intro z
  have h₁ := (g.smooth ⊤).comp L.contDiff
  have h₂ := (f.smooth ⊤).comp R.contDiff
  have h := norm_iteratedFDeriv_smul_le h₁ h₂ z (n := n) (by simp)
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hleft := norm_iteratedFDeriv_comp_le_of_opNorm_le_one L hL g z i
  have hright := norm_iteratedFDeriv_comp_le_of_opNorm_le_one R hR f z (n - i)
  have he : ‖z‖ ^ k ≤ ‖z.1‖ ^ k + ‖z.2‖ ^ k := by
    rw [Prod.norm_def, max_def]
    split
    · exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
    · exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
  calc
    _ ≤ (‖z.1‖ ^ k + ‖z.2‖ ^ k) *
        ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i g z.1‖ *
          ‖iteratedFDeriv ℝ (n - i) f z.2‖) := by
      exact mul_le_mul he
        (mul_le_mul (mul_le_mul_of_nonneg_left hleft (Nat.cast_nonneg _)) hright (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)
    _ = (n.choose i : ℝ) *
        ((‖z.1‖ ^ k * ‖iteratedFDeriv ℝ i g z.1‖) * ‖iteratedFDeriv ℝ (n - i) f z.2‖ +
          ‖iteratedFDeriv ℝ i g z.1‖ * (‖z.2‖ ^ k * ‖iteratedFDeriv ℝ (n - i) f z.2‖)) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul (g.le_seminorm ℝ k i z.1) (f.norm_iteratedFDeriv_le_seminorm ℝ _ _) (norm_nonneg _)
          (apply_nonneg _ _))
        (mul_le_mul (g.norm_iteratedFDeriv_le_seminorm ℝ _ _) (f.le_seminorm ℝ k _ z.2) (by positivity)
          (apply_nonneg _ _))) (Nat.cast_nonneg _)

/-- The tensor product of a real Schwartz function and a vector-valued Schwartz function. -/
@[expose] public noncomputable def schwartzTensor (g : 𝓢(ℝ, ℝ)) (f : 𝓢(E, F)) : 𝓢(ℝ × E, F) where
  toFun z := g z.1 • f z.2
  smooth' := by
    exact ((g.smooth ⊤).comp contDiff_fst).smul ((f.smooth ⊤).comp contDiff_snd)
  decay' k n := by exact product_decay g f k n

@[simp] public theorem schwartzTensor_apply (g : 𝓢(ℝ, ℝ)) (f : 𝓢(E, F)) (z : ℝ × E) :
    schwartzTensor g f z = g z.1 • f z.2 := rfl

end Phi44.Proofs.Linear
