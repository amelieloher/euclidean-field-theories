module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Probability.Moments.Variance
import Phi44.Proofs.S7b.Ord24.CubicVariance
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Sign of the translated cubic's quartic variance term

A fixed covariance Gaussian family is a translation family. The sign
used at paper line 1491 follows by taking the fourth derivative of the
variance along that translation.
-/

open Filter MeasureTheory ProbabilityTheory Finset

namespace Phi44.Proofs.Ord24

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The nonnegative quartic variance coefficient of a translated cubic.
The integrability hypotheses refer to the finitely many trilinear
expressions obtained by taking either the direction or the field in
each slot. -/
public theorem translatedCubicVariance (μ : Measure E) [IsProbabilityMeasure μ]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ) (v : E)
    (hT : ∀ I : Finset (Fin 3), MemLp (fun z => T (I.piecewise (fun _ => v) (fun _ => z))) 2 μ) :
    let F := fun z => T (fun _ => z) / 6
    0 ≤ iteratedDeriv 4 (fun t : ℝ => variance F (μ.map (fun z => t • v + z))) 0 := by
  let F := fun z => T (fun _ => z) / 6
  let W := (univ : Finset (Fin 3))
  let D (I : Finset (Fin 3)) (z : E) := T (I.piecewise (fun _ => v) (fun _ => z)) / 6
  let A (i : Fin 3) (z : E) := ∑ I ∈ W.powersetCard i, D I z
  let d := F v
  have hA (i : Fin 3) : MemLp (A i) 2 μ := by
    refine memLp_finsetSum _ (fun I _ => ?_)
    simpa only [D, div_eq_mul_inv, mul_comm] using (hT I).const_mul ((6 : ℝ)⁻¹)
  have hF : Continuous F := (T.cont.comp (continuous_pi fun _ => continuous_id)).div_const _
  have he (t : ℝ) (z : E) : F (t • v + z) = (∑ i : Fin 3, t ^ (i : ℕ) * A i z) + d * t ^ 3 := by
    have hs (I : Finset (Fin 3)) :
        T (I.piecewise (fun _ => t • v) (fun _ => z)) / 6 = t ^ I.card * D I z := by
      have hh : I.piecewise (fun _ : Fin 3 => t • v) (fun _ => z) =
          fun i => (if i ∈ I then t else 1) • I.piecewise (fun _ => v) (fun _ => z) i := by
        funext i
        by_cases hi : i ∈ I <;> simp [Finset.piecewise, hi]
      rw [hh, T.map_smul_univ, smul_eq_mul]
      dsimp only [D]
      have hp : (∏ i : Fin 3, if i ∈ I then t else (1 : ℝ)) = t ^ I.card := by
        classical
        rw [← Finset.prod_filter]
        have hI : univ.filter (fun i => i ∈ I) = I := by ext i; simp
        rw [hI, Finset.prod_const]
      rw [hp]
      ring
    calc
      _ = ∑ I : Finset (Fin 3), t ^ I.card * D I z := by
        unfold F
        rw [show (fun _ : Fin 3 => t • v + z) = (fun _ => t • v) + (fun _ => z) from rfl]
        change T.toMultilinearMap (_ + _) / 6 = _
        rw [MultilinearMap.map_add_univ, sum_div]
        exact sum_congr rfl fun I _ => hs I
      _ = ∑ k ∈ range 4, ∑ I ∈ W.powersetCard k, t ^ I.card * D I z := by
        have hPow : W.powerset = (univ : Finset (Finset (Fin 3))) := powerset_univ
        have hCard : W.card + 1 = 4 := by simp [W]
        rw [← hPow, sum_powerset, hCard]
      _ = ∑ k ∈ range 4, t ^ k * ∑ I ∈ W.powersetCard k, D I z := by
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun I hI => by rw [(mem_powersetCard.mp hI).2]
      _ = _ := by
        rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range
          (fun k : ℕ => t ^ k * ∑ I ∈ W.powersetCard k, D I z)]
        have hW : W.powersetCard 3 = {W} := by
          change (univ : Finset (Fin 3)).powersetCard 3 = {univ}
          decide
        rw [hW, sum_singleton]
        have heW : D W z = d := by simp [D, W, d, F]
        rw [heW, mul_comm (t ^ 3) d]
  have hvar (t : ℝ) : variance F (μ.map (fun z => t • v + z)) =
      variance (fun z => (∑ i : Fin 3, t ^ (i : ℕ) * A i z) + d * t ^ 3) μ := by
    have ht : Measurable (fun z : E => t • v + z) := (continuous_const.add continuous_id).measurable
    rw [variance_map hF.measurable.aemeasurable ht.aemeasurable]
    exact congrArg (fun G => variance G μ) (funext (he t))
  change 0 ≤ iteratedDeriv 4 (fun t : ℝ => variance F (μ.map (fun z => t • v + z))) 0
  simp_rw [hvar]
  rw [cubicVarianceFourth μ A hA d]
  positivity [variance_nonneg (A 2) μ]

end Phi44.Proofs.Ord24
