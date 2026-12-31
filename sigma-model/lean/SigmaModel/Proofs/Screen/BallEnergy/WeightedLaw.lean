module

public import SigmaModel.Defs.Screen.Box
public import SigmaModel.Statements.Bg.Laws.CondTower
import Mathlib.Probability.Kernel.WithDensity
import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
import SigmaModel.Proofs.Bg.Laws.Kernel.Markov

/-!
# Fibre laws for ScreenBallEnergy (L5729–L5735 and L5802–L5808)

The weighted conditional laws form a kernel and have uniformly bounded mass at fixed data.
The normalization constant is absorbed into the potential to apply the local tail estimate.
-/

public section

namespace SigmaModel.ScreenBallEnergy

open MeasureTheory ProbabilityTheory FormCalc Bg
open scoped ENNReal ENat

variable {n t w : ℕ}

/-- At fixed data the masses of the weighted laws are bounded uniformly in the exterior. -/
theorem weightedLaw_mass_bound (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    (J : Config (Site t w) n → ℝ) (hJ : Continuous J) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ η, screenWeightedLaw β X η J Set.univ ≤ ENNReal.ofReal M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hJ.continuousOn
  refine ⟨max 0 M, le_max_left .., fun η => ?_⟩
  have := isProbabilityMeasure_condLaw hn β X η
  have h : screenWeightedLaw β X η J ≤ ENNReal.ofReal (max 0 M) • condLaw β X η := by
    rw [← withDensity_const]
    exact withDensity_mono (.of_forall fun q => ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans ((hM (glue X q η) (Set.mem_univ _)).trans (le_max_right ..))))
  simpa using h Set.univ

/-- The weighted conditional laws form an finite kernel on the exterior configurations. -/
theorem weightedLaw_kernel (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    (J : Config (Site t w) n → ℝ) (hJ : Continuous J) :
    ∃ κ : Kernel (Config (Site t w) n) (Config X n), IsFiniteKernel κ ∧
      ∀ η, κ η = screenWeightedLaw β X η J := by
  obtain ⟨κ, hκ, hκ_apply⟩ := CondLawKernel.proof n t w hn β X
  have h_ext : Measurable (exterior X : Config (Site t w) n → _) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  let κ' := κ.comap (exterior X) h_ext
  let density (η : Config (Site t w) n) (q : Config X n) :=
    ENNReal.ofReal (J (glue X q η))
  have h_density : Measurable (Function.uncurry density) :=
    (hJ.comp (LawKernel.continuous_glue_joint X)).measurable.ennreal_ofReal
  have h_eq (η) : (κ'.withDensity density) η = screenWeightedLaw β X η J := by
    rw [Kernel.withDensity_apply _ h_density, Kernel.comap_apply, hκ_apply]
    rfl
  obtain ⟨M, _, hM⟩ := weightedLaw_mass_bound hn β X J hJ
  refine ⟨κ'.withDensity density, ⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, fun η => ?_⟩, h_eq⟩
  rw [h_eq]
  exact hM η

/-- The score data for the zero profile with the normalized conditional density. -/
theorem weightedLaw_score (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    {X P : Finset (Site t w)} (η : Config (Site t w) n) (J : Config (Site t w) n → ℝ)
    (s : X → ℝ) (hs : ∀ x, 0 < s x) (f : (X → Amb n) → ℝ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (h_local : ∀ u v, (∀ x : X, (x : Site t w) ∈ P → u x = v x) → f u = f v)
    (h_rot : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
      LinearMap.det (g.toLinearEquiv : Amb n →ₗ[ℝ] Amb n) = 1 →
      ∀ u, f (fun x => g (u x)) = f u)
    (h_weight : ∀ q : Config X n, J (glue X q η) = Real.exp (-f (ambient q))) :
    ∃ F,
      IsScoreData β (bondCount ((↑) : X → Site t w)) (exteriorField X η) F
        {x | (x : Site t w) ∈ P} (fun _ => 0) s ∧
      screenWeightedLaw β X η J =
        scoreLaw β (bondCount ((↑) : X → Site t w)) (exteriorField X η) F := by
  obtain ⟨d, hd⟩ := (LawInstances.proof n t w hn β).1 X η
  let F (u : X → Amb n) := d + f u
  refine ⟨F, ⟨hβ, ?_, ?_, contDiff_const.add hf, ?_, ?_, by simp, by simp, hs⟩, ?_⟩
  · intro x y
    unfold bondCount
    exact Finset.sum_congr rfl fun i _ => add_comm _ _
  · intro x y
    unfold bondCount
    exact Finset.sum_nonneg fun i _ => add_nonneg (by split <;> norm_num)
      (by split <;> norm_num)
  · exact fun u v huv => congrArg (d + ·) (h_local u v huv)
  · exact fun g hg u => congrArg (d + ·) (h_rot g hg u)
  · simp_rw [screenWeightedLaw, h_weight]
    rw [hd f hf.continuous]
    unfold scoreLaw
    congr 1
    funext u
    exact add_assoc ..

end SigmaModel.ScreenBallEnergy
