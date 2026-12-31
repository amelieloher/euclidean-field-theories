module

public import SigmaModel.Proofs.Obs.Jets.JetCalculus
public import SigmaModel.Statements.Bg.Gauss.JetNorm

/-!
# Arbitrary rotation parameters in the smoothness clause (L1538, L1625)

A finite family of smooth factors can be tested in arbitrarily small parameter
coordinates. The positive-order derivatives tend to zero under this rescaling.
-/

public section

namespace SigmaModel.ResidualWalks

open Filter Bg ObsJets ContinuousLinearMap
open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem norm_rescaled_derivative (k : ℕ) (f : E → V) (a : ℝ)
    (hf : ContDiffAt ℝ k f 0) :
    ‖iteratedFDeriv ℝ k (fun v => f (a • v)) 0‖ ≤
      |a| ^ k * ‖iteratedFDeriv ℝ k f 0‖ := by
  let L := a • ContinuousLinearMap.id ℝ E
  have hL (v : E) : L v = a • v := rfl
  have h := iterated_linear_precomp L (x := 0) (j := k) (f := f)
    (by rw [map_zero]; exact hf)
  change ‖iteratedFDeriv ℝ k (f ∘ L) 0‖ ≤ _
  rw [h, map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    ‖L‖ ≤ ‖a‖ * ‖ContinuousLinearMap.id ℝ E‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ |a| := by rw [Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) norm_id_le

theorem jetNorm_rescale_eventually (r : ℕ) (f : E → V) (B : ℝ)
    (hf : ContDiffAt ℝ r f 0) (hB : ‖f 0‖ < B) :
    ∀ᶠ a : ℝ in 𝓝 0, jetNorm r (fun v => f (a • v)) 0 ≤ B := by
  let p (a : ℝ) := ∑ k ∈ Finset.range (r + 1),
    ((k.factorial : ℝ)⁻¹) * (|a| ^ k * ‖iteratedFDeriv ℝ k f 0‖)
  have hp : Continuous p := by unfold p; fun_prop
  have hp₀ : p 0 = ‖f 0‖ := by
    unfold p
    rw [Finset.sum_eq_single 0]
    · simp [norm_iteratedFDeriv_zero]
    · intro k _ hk
      simp [zero_pow hk]
    · simp
  have hlim := hp.continuousAt.eventually_lt (g := fun _ => B) continuousAt_const
    (by rw [hp₀]; exact hB)
  filter_upwards [hlim] with a ha
  refine (show jetNorm r (fun v => f (a • v)) 0 ≤ p a from ?_).trans ha.le
  unfold jetNorm jetNormOver p
  apply Finset.sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hk' : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact norm_rescaled_derivative k f a (hf.of_le (by exact_mod_cast hk'))

theorem smooth_rescale (r : ℕ) (f : E → V) (a : ℝ) (hf : ContDiffAt ℝ r f 0) :
    ContDiffAt ℝ r (fun v => f (a • v)) 0 := by
  have hf' : ContDiffAt ℝ r f (a • (0 : E)) := by simpa using hf
  exact hf'.comp 0 (contDiffAt_id.const_smul a)

theorem smooth_unscale (r : ℕ) (f : E → V) (a : ℝ) (ha : a ≠ 0)
    (hf : ContDiffAt ℝ r (fun v => f (a • v)) 0) :
    ContDiffAt ℝ r f 0 := by
  have h := smooth_rescale r (fun v => f (a • v)) a⁻¹ hf
  convert h using 1
  funext v
  rw [smul_smul, mul_inv_cancel₀ ha, one_smul]

end SigmaModel.ResidualWalks
