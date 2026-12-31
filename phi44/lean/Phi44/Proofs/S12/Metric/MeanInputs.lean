module

public import Phi44.Proofs.S12.Metric.JointMoments
public import Phi44.Proofs.S12.Metric.EnvelopeMoments

/-!
# Entrywise moment bounds for the mean recursion

This packages the Cauchy–Schwarz inputs to 3908 and 3914. The
conditional link error retains its exponential localization in the
joint second norm. A fine-field entry bounded by a growth envelope
retains a summable two-site profile in the same norm.
-/

open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero N]
variable {μ : Measure (TorusField N)} {κ : Kernel (TorusField N) (TorusField (b * N))}

private theorem metric_envelope_continuous {k : ℕ} {a r : ℝ} (ys : Fin k → TorusSite N) :
    Continuous (fun φ : TorusField N => envGrowth r 1 ys (fun y => a * φ y)) := by
  simp only [envGrowth, Pi.one_apply, one_mul]
  exact continuous_finsetSum _ fun p _ => continuous_const.mul
    (continuous_finsetSum _ fun q _ =>
      continuous_exp.comp (continuous_const.add (continuous_const.mul (continuous_apply q)).abs))

/-- The conditional eighth norm bound from Lemma 12.1 gives a joint
second norm with the same fine-to-coarse rate. -/
public theorem metric_joint_link_error [SFinite μ] [IsMarkovKernel κ]
    {c A K : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (F : TorusField N × TorusField (b * N) → ℝ) (hF : Measurable F)
    (x : TorusSite (b * N)) (y : TorusSite N)
    (hsite : ∀ u : TorusSite N, MemLp (fun φ : TorusField N => exp |φ u / 4|) 2 μ ∧
      lpNorm (fun φ : TorusField N => exp |φ u / 4|) 2 μ ≤ K)
    (h : ∀ φ', eLpNorm (fun φ => F (φ', φ)) 8 (κ φ') ≤ ENNReal.ofReal
      (A * exp (-c * torusDist x (scaleSite b y) / b) *
        envGrowth c 1 ![y] (fun u => φ' u / 4))) :
    MemLp F 2 (μ ⊗ₘ κ) ∧ lpNorm F 2 (μ ⊗ₘ κ) ≤
      (A * (K * coerciveExpMass c ^ 2)) * exp (-c * torusDist x (scaleSite b y) / b) := by
  let G := fun φ : TorusField N => envGrowth c 1 ![y] (fun u => φ u / 4)
  let d := A * exp (-c * torusDist x (scaleSite b y) / b)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hG : Continuous G := by
    simpa only [G, div_eq_mul_inv, mul_comm _ (4 : ℝ)⁻¹] using
      (metric_envelope_continuous (a := (4 : ℝ)⁻¹) (r := c) ![y])
  have hg (φ : TorusField N) : 0 ≤ G φ := by
    simp only [G, envGrowth, Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
  have hG₂ := metric_envGrowth_memLp (μ := μ) (p := 2) (by norm_num) hc hK ![y]
    (fun φ u => φ u / 4) hsite
  have hL := metric_joint_memLp_two hF (continuous_const.mul hG).measurable
    (hG₂.1.const_smul d) (G := fun φ => d * G φ) (ae_of_all μ fun φ => by
      rw [Real.enorm_eq_ofReal (mul_nonneg hd (hg φ))]
      exact h φ)
  refine ⟨hL.1, hL.2.trans ?_⟩
  have henv : env c 1 ![y] ≤ coerciveExpMass c := by
    simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_one, Matrix.cons_val_zero]
    simp_rw [coercive_dist_comm _ y]
    exact coercive_sum_exp c hc y
  change lpNorm (d • G) 2 μ ≤ _
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hd]
  refine (mul_le_mul_of_nonneg_left (hG₂.2.trans (mul_le_mul_of_nonneg_right henv
    (mul_nonneg (coerciveExpMass_pos hc).le hK))) hd).trans_eq ?_
  unfold d
  ring

/-- This covers the fine form fluctuation in line 3980 and the fine
Hessian error in line 3986, with the marginal moments under the joint
law supplied through the site hypothesis. -/
public theorem metric_joint_fine_entry {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {r A K : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (x y : TorusSite N) (z : Ω → TorusField N)
    (F : Ω → ℝ) (hF : AEStronglyMeasurable F ν)
    (hsite : ∀ u, MemLp (fun ω => exp |z ω u|) 2 ν ∧
      lpNorm (fun ω => exp |z ω u|) 2 ν ≤ K)
    (h : ∀ ω, |F ω| ≤ A * envGrowth r 1 ![x, y] (z ω)) :
    MemLp F 2 ν ∧ lpNorm F 2 ν ≤
      (A * (coerciveExpMass (r / 2) * (coerciveExpMass r * K))) *
        exp (-(r / 2) * torusDist x y) := by
  have hg := metric_envGrowth_memLp (μ := ν) (p := 2) (by norm_num) hr hK ![x, y] z hsite
  have hd : ∀ ω, ‖F ω‖ ≤ (A • (fun ω => envGrowth r 1 ![x, y] (z ω))) ω := fun ω => by
    simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul] using h ω
  have hmem := hg.1.const_smul A
  refine ⟨hmem.of_le hF (ae_of_all _ fun ω => (hd ω).trans (le_abs_self _)),
    (lpNorm_mono_real hmem hd).trans ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hA]
  have hh := hg.2.trans (mul_le_mul_of_nonneg_right (metric_env_pair_decay hr x y)
    (mul_nonneg (coerciveExpMass_pos hr).le hK))
  exact (mul_le_mul_of_nonneg_left hh hA).trans_eq (by ring)

end Phi44.Proofs
