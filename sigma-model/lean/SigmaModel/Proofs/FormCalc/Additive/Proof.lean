module

public import SigmaModel.Proofs.FormCalc.Additive.Fibre

/-!
# ResponseAdditive (L5633–L5649)

Integrate the separated fibre estimate over the separating spins, and take the
minimum by the smooth cylinder core of the gradient graph.
-/

public section

open MeasureTheory SigmaModel.Bg
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.Additive

private theorem torus_trial_le {I : Type} [Fintype I] {n t w : ℕ} [NeZero t] [NeZero w]
    (D : Regions I n t w) (hn : 0 < n) (β : ℝ) (F : LocalFun (Site t w) n)
    {z : ℝ} (hz : 0 < z) :
    ∑ i, (∫ η, responseMin (condLaw β (D.Q i) η)
      (fun q => (D.Y i).val (glue (D.Q i) q η)) z ∂torusLaw β t w n) ≤
      (∫ q, ∑ x, ‖F.grad q x‖ ^ 2 ∂torusLaw β t w n) +
        z * ∫ q, ‖D.X.val q - F.val q‖ ^ 2 ∂torusLaw β t w n := by
  let μ := torusLaw β t w n
  obtain ⟨hprob, hG⟩ := TorusDisintegration.proof n hn β t w
  let := hprob
  let M (i : I) (η : Config (Site t w) n) :=
    responseMin (condLaw β (D.Q i) η) (fun q => (D.Y i).val (glue (D.Q i) q η)) z
  let E (q : Config (Site t w) n) := ∑ x, ‖F.grad q x‖ ^ 2
  let J (q : Config (Site t w) n) := ‖D.X.val q - F.val q‖ ^ 2
  have hM (i : I) : Integrable (M i) μ :=
    conditional_response_integrable hn β (D.Q i) (D.Y i) hz μ
  have hE : Continuous E :=
    continuous_finsetSum _ fun x _ => (PointDual.continuous_grad F x).norm.pow 2
  have hJ : Continuous J :=
    ((PointDual.continuous_val D.X).sub (PointDual.continuous_val F)).norm.pow 2
  obtain ⟨_, hEi, hEeq⟩ := CondLawFubini.proof n t w hn β μ D.union (hG D.union)
    ℝ E (hE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  obtain ⟨_, hJi, hJeq⟩ := CondLawFubini.proof n t w hn β μ D.union (hG D.union)
    ℝ J (hJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hpt (η : Config (Site t w) n) :
      ∑ i, M i η ≤ (∫ q, E (glue D.union q η) ∂condLaw β D.union η) +
        z * ∫ q, J (glue D.union q η) ∂condLaw β D.union η := by
    let B : Fibre D := ⟨hn, β, η⟩
    have h : ∑ i, M i η ≤ (∫ q, E q ∂B.law) + z * ∫ q, J q ∂B.law := by
      simpa only [M, E, J, Fibre.regionLaw, B] using fibre_response_le B F hz
    unfold Fibre.law condUpdate at h
    rw [integral_map (continuous_glue D.union η).measurable.aemeasurable
      hE.aestronglyMeasurable,
      integral_map (continuous_glue D.union η).measurable.aemeasurable
      hJ.aestronglyMeasurable] at h
    exact h
  change ∑ i, ∫ η, M i η ∂μ ≤ (∫ q, E q ∂μ) + z * ∫ q, J q ∂μ
  rw [← integral_finsetSum _ (fun i _ => hM i)]
  have hi := integral_mono (integrable_finsetSum _ (fun i _ => hM i))
    (hEi.add (hJi.const_mul z)) hpt
  change (∫ η, ∑ i, M i η ∂μ) ≤
    ∫ η, (∫ q, E (glue D.union q η) ∂condLaw β D.union η) +
      z * ∫ q, J (glue D.union q η) ∂condLaw β D.union η ∂μ at hi
  rw [integral_add hEi (hJi.const_mul z), integral_const_mul, hEeq, hJeq] at hi
  exact hi

end SigmaModel.FormCalc.Additive

namespace SigmaModel

open FormCalc.Additive

theorem FormCalc.ResponseAdditive.proof : FormCalc.ResponseAdditive.Stmt := by
  intro n t w _ _ hn β I _ Q hd hs X Y hXY hY z hz
  let D : Regions I n t w := ⟨Q, hd, hs, X, Y, hXY, hY⟩
  let μ := torusLaw β t w n
  let := (TorusDisintegration.proof n hn β t w).1
  refine ⟨fun i => conditional_response_integrable hn β (Q i) (Y i) hz μ, ?_⟩
  exact le_response_of_smooth μ X (fun F => torus_trial_le D hn β F hz)

end SigmaModel
