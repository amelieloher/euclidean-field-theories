module

public import SigmaModel.Proofs.Screen.Hole.Fixing
public import SigmaModel.Proofs.Screen.Hole.Score
import Mathlib.Tactic.Positivity

/-! Average the score bound over the exterior at fixed positive speeds, L5886. -/

public section

open MeasureTheory

namespace SigmaModel.ScreenHole

open Bg FormCalc ScreenHoleLabelEnergy ScreenPairScore

variable {n t w : ℕ}

/-- Average the observed label energies and express the score bound using their ball masses. -/
theorem averaged_score_le (hn : 3 ≤ n) {β h : ℝ} (hβ : 0 < β)
    (X P : Finset (Site t w)) (W : Config (Site t w) n → ℝ) (K : (X → Amb n) → ℝ)
    (hW : WeightData β X P W K) (f s : Site t w → ℝ)
    (hboundary : ∀ x, (∃ x' ∉ X, siteDist x x' ≤ 1) → f x = 0)
    (hconst : ∀ x ∈ P, ∀ y ∈ P, f x = f y) (hs : ∀ x, 0 < s x)
    (hflat : ∀ x z, s x ≠ h → siteDist x z ≤ 1 → f x = f z)
    (A : Fin n × Fin n) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ] :
    let V η := screenRotation (screenWeightedLaw β X η W) β (fun x : X => s x)
      Finset.univ (planeGen A.1 A.2)
    let e (x : X) := ∫ η, if s x = h then s x ^ 2 *
      labelCost (fun y : X => s y / √β) (V η) x else 0 ∂μ
    (∀ x, 0 ≤ e x) ∧
    (∀ y R, ∑ x ∈ Finset.univ.filter (fun x : X => x.val ∈ screenBall X y R), e x =
      ∫ η, screenLabelEnergy β (fun x : X => s x) (V η) (observed X y R h s) ∂μ) ∧
    (∫ η, screenScalarInverse β X η W (screenBoxScore β X (planeGen A.1 A.2) f) s ∂μ) ≤
      ∑ x : X, e x * dirichletSite X f x := by
  classical
  intro V e
  let z (x : X) (η : Config (Site t w) n) :=
    if s x = h then s x ^ 2 * labelCost (fun y : X => s y / √β) (V η) x else 0
  have he (x : X) : e x = ∫ η, z x η ∂μ := rfl
  have hz₀ (x : X) (η : Config (Site t w) n) : 0 ≤ z x η := by
    unfold z
    split
    · exact mul_nonneg (sq_nonneg _) (label_nonneg _ _ _)
    · rfl
  obtain ⟨_,_,hi⟩ := fibre_integrable FibreLabelsMeasurable.proof (by omega : 0 < n)
    X W hW.continuous.measurable (fun q => (hW.bounds q).2) hβ.le (fun x : X => s x)
    Finset.univ Finset.univ (planeGen A.1 A.2) (plane_skew A) μ
  have hz (x : X) : Integrable (z x) μ := by
    by_cases hx : s x = h
    · simpa only [z, ite_eq_left hx] using (hi x).const_mul (s x ^ 2)
    · simp [z, hx]
  refine ⟨fun x => integral_nonneg (hz₀ x), ?_, ?_⟩
  · intro y R
    simp_rw [he]
    rw [← integral_finsetSum _ (fun x _ => hz x)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro η
    dsimp only [z, screenLabelEnergy, observed]
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  · let G := screenBoxScore β X (planeGen A.1 A.2) f
    let U := fun η => screenScalarInverse β X η W G s
    have hG : Continuous G := box_score_continuous _ _ _ _
    obtain ⟨M,_,hM⟩ := scalar_inverse_bound (by omega : 0 < n) β X hW.continuous
      hG (fun q => (hW.bounds q).1) s
    have hU : Integrable U μ := by
      refine Integrable.of_bound (scalar_inverse_measurable (by omega : 0 < n)
        β X hW.continuous hG s).aestronglyMeasurable M (.of_forall fun η => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hM η).1]
      exact (hM η).2
    have hzD (x : X) : Integrable (fun η => z x η * dirichletSite X f x) μ :=
      (hz x).mul_const _
    simp_rw [he, ← integral_mul_const]
    rw [← integral_finsetSum _ fun x _ => hzD x]
    apply integral_mono hU (integrable_finsetSum _ fun x _ => hzD x)
    intro η
    refine (scalar_le_energy hn hβ X P W K hW f s hboundary hconst hs A η).trans ?_
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : s x = h
    · change (s x ^ 2 * labelCost (fun y : X => s y / √β) (V η) x) *
        dirichletSite X f x ≤ z x η * dirichletSite X f x
      rw [show z x η = s x ^ 2 * labelCost (fun y : X => s y / √β) (V η) x by
        simp only [z, ite_eq_left hx]]
    · have hzero : dirichletSite X f x = 0 :=
        dirichletSite_zero X f x fun y hy => hflat x y hx hy
      simp [hzero]

end SigmaModel.ScreenHole
