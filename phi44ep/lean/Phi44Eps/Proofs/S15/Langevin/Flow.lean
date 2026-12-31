module

public import Phi44Eps.Statements.Foundations.FndB.LatticeDynamics
public import Phi44Eps.Proofs.Foundations.LatticeLangevin.Lattice
import Phi44Eps.Proofs.Foundations.LatticeLangevin.Path

/-!
# The comparison of two solutions on `ℤ³` with different data and masses

Paper `paper/phi44eps.tex`, (e.vol.cone), line 5678, and Step 2 of the proof of Proposition 15.6, line 5704, for single paths of the noise. A solution with the mass `m'` and the noise
`w'` solves the equation with the mass `m` and the noise `w' + (m - m') 2^{-1/2} ∫₀ᵗ u'`. So the bound of `LatticeLangevin.stability` for two solutions with one mass contains the case of
two masses.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace Phi44Eps.Proofs.TorusLimit

open LatticeLangevin

variable {ε m m' g K : ℝ}

/-- A solution with data in the weighted classes is in the class of `LatticeLangevin.IsSolution`. -/
private theorem isSolution_of_weighted (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : 0 ≤ g) {w : Site → ℝ≥0 → ℝ} {u : ℝ≥0 → Field} (hu₀ : IsWeightedField ε (u 0))
    (hw : IsWeightedDriver ε w) (hu : IsLangevinPath (latticeInteraction ε) m g w u) :
    IsSolution (dynamicsWeight ε) (siteMatrix ε m) (fun x => latticeInteraction ε x x) g w u := by
  obtain ⟨K, hM⟩ := exists_isWeightedKernel hε m
  obtain ⟨v, hv0, hv⟩ := exists_solution hM (latticeInteraction_diag_nonneg ε) hg (isData_of_weighted hu₀ hw)
  rwa [langevinPath_unique hε hg hu (isLangevinPath_of_isSolution hM hv) hv0.symm]

private theorem env_mass (hM : IsWeightedKernel (dynamicsWeight ε) (siteMatrix ε m) K) {B φ : Site → ℝ} (hB : IsMajorant (dynamicsWeight ε) B)
    (hφ : ∀ x, |φ x| ≤ B x) (x : Site) : env (siteMatrix ε m') φ x = env (siteMatrix ε m) φ x + (m - m') * φ x := by
  have h1 := (summable_env hM hB hφ x).hasSum.add (hasSum_ite_eq x ((m' - m) * φ x))
  have h2 : (fun y => siteMatrix ε m x y * φ y + if y = x then (m' - m) * φ x else 0) = fun y => siteMatrix ε m' x y * φ y := by
    funext y
    by_cases hy : y = x
    · subst hy
      simp only [siteMatrix, ite_true]
      ring
    · simp only [siteMatrix, hy, ite_false, add_zero]
  rw [h2] at h1
  rw [env, env, h1.tsum_eq]
  ring

/-- A solution with the mass `m'` solves the equation with the mass `m` and another noise. -/
private theorem isSolution_mass (hM : IsWeightedKernel (dynamicsWeight ε) (siteMatrix ε m) K) {a : Site → ℝ} {w : Site → ℝ≥0 → ℝ} {u : ℝ≥0 → Field}
    (hu : IsSolution (dynamicsWeight ε) (siteMatrix ε m') a g w u) :
    IsSolution (dynamicsWeight ε) (siteMatrix ε m) a g (fun x t => w x t + (m - m') / √2 * ∫ s in (0 : ℝ)..t, u s.toNNReal x) u := by
  refine ⟨hu.classPath, fun x => ⟨hu.classPath.continuous x, fun t => ?_⟩⟩
  have hr := continuous_real_toNNReal
  have hc : Continuous fun s : ℝ => u s.toNNReal x := (hu.classPath.continuous x).comp hr
  have he := (continuous_env hM hu.classPath x).comp hr
  have h1 : Continuous fun s : ℝ => env (siteMatrix ε m) (u s.toNNReal) x - a x * u s.toNNReal x - g * u s.toNNReal x ^ 3 :=
    (he.sub (hc.const_mul _)).sub ((hc.pow 3).const_mul _)
  have h2 : ∀ s : ℝ, env (siteMatrix ε m') (u s.toNNReal) x - a x * u s.toNNReal x - g * u s.toNNReal x ^ 3 =
      (env (siteMatrix ε m) (u s.toNNReal) x - a x * u s.toNNReal x - g * u s.toNNReal x ^ 3) + (m - m') * u s.toNNReal x := fun s => by
    obtain ⟨B, hB, hle⟩ := hu.classPath.bound s.toNNReal
    rw [env_mass hM hB (hle _ le_rfl) x]
    ring
  have h3 := (hu.oneSite x).integral_eq t
  simp only [h2] at h3
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) ((hc.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at h3
  rw [h3, mul_add, ← mul_assoc, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.2 two_pos)]
  ring

/-- **The comparison of two solutions.** At every site the difference up to the time `T` is bounded by the weighted sum of the differences of the initial fields, of the noises and of the
masses. The constant depends on `ε` and `m` only. -/
theorem exists_compare (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (m : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (g m' : ℝ) (w w' : Site → ℝ≥0 → ℝ) (u u' : ℝ≥0 → Field), 0 ≤ g →
    IsWeightedField ε (u 0) → IsWeightedDriver ε w → IsLangevinPath (latticeInteraction ε) m g w u →
    IsWeightedField ε (u' 0) → IsWeightedDriver ε w' → IsLangevinPath (latticeInteraction ε) m' g w' u' →
    ∀ (T : ℝ≥0) (V e : Site → ℝ), (∀ x, ∀ t ≤ T, |w x t - w' x t| ≤ V x) →
      (∀ x, |u 0 x - u' 0 x| + 4 * V x + 2 * (|m - m'| * ∫ s in (0 : ℝ)..T, |u' s.toNNReal x|) ≤ e x) → (Summable fun x => dynamicsWeight ε x * e x) →
      ∀ t ≤ T, ∀ x, dynamicsWeight ε x * |u t x - u' t x| ≤ 2 * (∑' x, dynamicsWeight ε x * e x) * Real.exp ((2 * K + 1) * T) := by
  obtain ⟨K, hM⟩ := exists_isWeightedKernel hε m
  refine ⟨K, hM.nonneg, fun g m' w w' u u' hg hu₀ hw hu hu₀' hw' hu' T V e hV he hs t ht x => ?_⟩
  have h1 := isSolution_of_weighted hε hg hu₀ hw hu
  have h2 := isSolution_mass hM (isSolution_of_weighted hε hg hu₀' hw' hu')
  have hV0 : ∀ x, 0 ≤ V x := fun x => (abs_nonneg _).trans (hV x 0 zero_le)
  have hI0 : ∀ x, 0 ≤ ∫ s in (0 : ℝ)..T, |u' s.toNNReal x| := fun x => intervalIntegral.integral_nonneg T.2 fun _ _ => abs_nonneg _
  have he0 : ∀ x, 0 ≤ e x := fun x => by
    have h3 := mul_nonneg (abs_nonneg (m - m')) (hI0 x)
    linarith only [he x, abs_nonneg (u 0 x - u' 0 x), hV0 x, h3]
  have hsq : √2 ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by norm_num)
  have hs0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hd : DataBound T (u 0) (u' 0) w (fun x t => w' x t + (m - m') / √2 * ∫ s in (0 : ℝ)..t, u' s.toNNReal x) e := by
    refine fun x => ⟨2 * V x + |m - m'| * ∫ s in (0 : ℝ)..T, |u' s.toNNReal x|, fun t ht => ?_, by linarith only [he x]⟩
    have hc : Continuous fun s : ℝ => |u' s.toNNReal x| := ((hu'.continuous x).comp continuous_real_toNNReal).abs
    have h3 : |∫ s in (0 : ℝ)..t, u' s.toNNReal x| ≤ ∫ s in (0 : ℝ)..T, |u' s.toNNReal x| := by
      refine (intervalIntegral.abs_integral_le_integral_abs t.2).trans ?_
      exact intervalIntegral.integral_mono_interval le_rfl t.2 ht (.of_forall fun _ => abs_nonneg _) (hc.intervalIntegrable _ _)
    have h4 : √2 * |(m - m') / √2 * ∫ s in (0 : ℝ)..t, u' s.toNNReal x| = |m - m'| * |∫ s in (0 : ℝ)..t, u' s.toNNReal x| := by
      rw [abs_mul, abs_div, abs_of_pos hs0, ← mul_assoc, mul_div_cancel₀ _ hs0.ne']
    calc √2 * |w x t - (w' x t + (m - m') / √2 * ∫ s in (0 : ℝ)..t, u' s.toNNReal x)|
        ≤ √2 * (|w x t - w' x t| + |(m - m') / √2 * ∫ s in (0 : ℝ)..t, u' s.toNNReal x|) := by
          rw [← sub_sub]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) hs0.le
      _ = √2 * |w x t - w' x t| + |m - m'| * |∫ s in (0 : ℝ)..t, u' s.toNNReal x| := by rw [mul_add, h4]
      _ ≤ _ := add_le_add (mul_le_mul hsq (hV x t ht) (abs_nonneg _) zero_le_two) (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
  refine (stability hM (latticeInteraction_diag_nonneg ε) hg h1 h2 hd ⟨he0, hs⟩ t ht x).trans ?_
  have hS : 0 ≤ ∑' x, dynamicsWeight ε x * e x := tsum_nonneg fun x => mul_nonneg (hM.pos x).le (he0 x)
  have hK := hM.nonneg
  gcongr

end Phi44Eps.Proofs.TorusLimit
