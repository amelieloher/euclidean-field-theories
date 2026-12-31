module

public import Phi44.Proofs.P1.DynExist.Extension
public import Phi44.Proofs.P1.DynExist.Chaining
public import Phi44.Proofs.P1.DynExist.DriftMoment

/-!
# The pathwise bound on the supremum of a torus solution

`sup_{s ≤ T} φ(s,x)² ≤ 3(φ(0,x)² + (∫₀ᵀ |drift|)²) + 3 chainSup(defect)²`.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

theorem ennreal_sq_add3_le (a b c : ℝ≥0∞) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  by_cases hc : c = ⊤
  · simp [hc]
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  exact sq_add3_le _ _ _

variable {Ω : Type*}

theorem continuous_drift_ext {L : ℕ} (m g : ℝ) (φ : ℝ → Ω → TorusField L) {ω : Ω}
    (hc : ∀ x : TorusSite L, ContinuousOn (fun t => φ t ω x) (Set.Ici 0)) (x : Site) :
    Continuous fun s => langevinDrift m g (ext L φ s ω) x := by
  have hy := continuous_ext φ hc
  unfold langevinDrift latticeLaplacian
  fun_prop

theorem sup_le_majorant {L : ℕ} [NeZero L] (m g : ℝ) (φ : ℝ → Ω → TorusField L) {ω : Ω}
    (hc : ∀ z : TorusSite L, ContinuousOn (fun t => φ t ω z) (Set.Ici 0)) {T : ℝ} (hT : 0 < T) (x : Site) {s : ℝ}
    (hs : s ∈ Set.Icc 0 T) :
    ENNReal.ofReal (ext L φ s ω x ^ 2) ≤
      3 * (ENNReal.ofReal (ext L φ 0 ω x ^ 2) +
        ENNReal.ofReal ((∫ u in (0 : ℝ)..T, |langevinDrift m g (ext L φ u ω) x|) ^ 2)) +
      3 * chainSup (fun r => defect L m g φ r ω x) T ^ 2 := by
  have hd := continuous_drift_ext m g φ hc x
  have hdb : defect L m g φ 0 ω x = 0 := by simp [defect]
  have hcs : ENNReal.ofReal |defect L m g φ s ω x| ≤ chainSup (fun r => defect L m g φ r ω x) T :=
    abs_le_chainSup hdb hT (continuous_defect m g φ hc x).continuousOn hs
  have hI : |∫ u in (0 : ℝ)..s, langevinDrift m g (ext L φ u ω) x| ≤
      ∫ u in (0 : ℝ)..T, |langevinDrift m g (ext L φ u ω) x| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hs.1).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall fun u => abs_nonneg _) (hd.abs.intervalIntegrable _ _)
  have hdec : ext L φ s ω x = ext L φ 0 ω x + (∫ u in (0 : ℝ)..s, langevinDrift m g (ext L φ u ω) x) +
      defect L m g φ s ω x := by unfold defect; ring
  have habs : |ext L φ s ω x| ≤ |ext L φ 0 ω x| + (∫ u in (0 : ℝ)..T, |langevinDrift m g (ext L φ u ω) x|) +
      |defect L m g φ s ω x| := by
    rw [hdec]
    calc _ ≤ |ext L φ 0 ω x + ∫ u in (0 : ℝ)..s, langevinDrift m g (ext L φ u ω) x| + |defect L m g φ s ω x| :=
          abs_add_le _ _
      _ ≤ _ := by
          have := abs_add_le (ext L φ 0 ω x) (∫ u in (0 : ℝ)..s, langevinDrift m g (ext L φ u ω) x)
          linarith
  have hI0 : 0 ≤ ∫ u in (0 : ℝ)..T, |langevinDrift m g (ext L φ u ω) x| :=
    intervalIntegral.integral_nonneg hT.le fun _ _ => abs_nonneg _
  calc ENNReal.ofReal (ext L φ s ω x ^ 2) = ENNReal.ofReal |ext L φ s ω x| ^ 2 := by
        rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ (ENNReal.ofReal |ext L φ 0 ω x| + ENNReal.ofReal (∫ u in (0 : ℝ)..T, |langevinDrift m g (ext L φ u ω) x|) +
          chainSup (fun r => defect L m g φ r ω x) T) ^ 2 := by
        refine pow_le_pow_left' ?_ 2
        calc ENNReal.ofReal |ext L φ s ω x| ≤ ENNReal.ofReal (|ext L φ 0 ω x| +
              (∫ u in (0 : ℝ)..T, |langevinDrift m g (ext L φ u ω) x|) + |defect L m g φ s ω x|) :=
              ENNReal.ofReal_le_ofReal habs
          _ = ENNReal.ofReal |ext L φ 0 ω x| + ENNReal.ofReal (∫ u in (0 : ℝ)..T, |langevinDrift m g (ext L φ u ω) x|) +
              ENNReal.ofReal |defect L m g φ s ω x| := by
              rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add (abs_nonneg _) hI0]
          _ ≤ _ := by gcongr
    _ ≤ 3 * (ENNReal.ofReal |ext L φ 0 ω x| ^ 2 +
          ENNReal.ofReal (∫ u in (0 : ℝ)..T, |langevinDrift m g (ext L φ u ω) x|) ^ 2 +
          chainSup (fun r => defect L m g φ r ω x) T ^ 2) := ennreal_sq_add3_le _ _ _
    _ = _ := by
        rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow hI0, sq_abs]
        ring

end Phi44.Proofs.DynExist
