module

public import SigmaModel.Statements.Mob.Residual
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Exterior bounds for MobCostWeakPeriod
L5368–L5377, L5383. Convert the trace majorant to an exterior envelope and
combine the two direction moment estimates.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobWeakPeriod

theorem traceEnvelope {n R s : ℕ} [NeZero R] (hn : 3 ≤ n) (hs : 0 < s)
    {β B h p δ : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (a : Site R R) (ht : TraceBound (n := n) β B a s h p δ) :
    MobTraceEnvelope (n := n) β B a s h p δ := by
  obtain ⟨G, hGm, hG, hGa⟩ := ht
  obtain ⟨hm, _, he⟩ :=
    (FormCalc.TraceRatioBounds.proof n R R (by omega) β hβ a s hs).1 h hh
  let F (η : Config (Site R R) n) :=
    max 0 (FormCalc.traceRatio (n := n) β h a s η / (B / β) - 1)
  have hF : Measurable F := measurable_const.max ((hm.div_const _).sub_const _)
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro η η' hη
    dsimp only [F]
    rw [he η η' (hη.mono fun x hx => hx.1)]
  · refine (eLpNorm_mono_ae (f := F) (g := G) hF.aestronglyMeasurable ?_).trans hG
    filter_upwards [hGa] with η hη
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _),
      Real.norm_eq_abs, abs_of_nonneg hη.1]
    apply max_le hη.1
    simpa only [FormCalc.traceRatio, div_div] using hη.2
  · exact Filter.Eventually.of_forall fun η => ⟨le_max_left _ _, by
      simpa only [F, FormCalc.traceRatio, div_div] using
        (le_max_right 0 (FormCalc.traceRatio (n := n) β h a s η / (B / β) - 1))⟩

/-- Joining the two direction errors in L5368–L5371. -/
theorem directionMoment {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u v w : Ω → E)
    (h₁ : eLpNorm (fun q => u q - v q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal a)
    (h₂ : eLpNorm (fun q => v q - w q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun q => u q - w q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (a + b) := by
  have he : (fun q => u q - w q) = (fun q => u q - v q) + (fun q => v q - w q) := by
    funext q
    simp
  rw [he, ENNReal.ofReal_add ha hb]
  exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add h₁ h₂)

theorem matrixBound {n R L : ℕ} [NeZero R] [NeZero L]
    {β : ℝ} {B : ℕ → ℝ} {j : ℕ} {a : Site R R}
    {h p δ : ℝ}
    (hb : MobExteriorBound (n := n) β (square a (L ^ j)) p δ fun η E =>
        ∀ w : ℝ, 0 ≤ w → w ≤ β / h ^ 2 → ∀ A : Matrix (Fin n) (Fin n) ℝ,
          A.transpose = -A →
          |squareCost β η a (L ^ j) w A / (B j / β) -
            ‖Matrix.toEuclideanLin A (mobRightDir a (L ^ j) η)‖ ^ 2| ≤ E * soNormSq A)
    : MatrixBound (n := n) β (B j) a (L ^ j) h p δ := by
  obtain ⟨E, hEm, _, hEn, hEa⟩ := hb
  exact ⟨E, hEm, hEn, hEa.mono fun _ h => h.2⟩

/-- The normalized trace has the moment bound furnished by its positive excess. -/
theorem traceRatioMoment {n R s : ℕ} [NeZero R] (hn : 3 ≤ n) (hs : 0 < s)
    {β B h p δ : ℝ} (hβ : 0 < β) (hB : 0 < B) (hh : 0 < h)
    (hp : 1 ≤ p) (hδ : 0 ≤ δ) (a : Site R R)
    (ht : TraceBound (n := n) β B a s h p δ) :
    eLpNorm (FormCalc.traceRatio (n := n) β h a s) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal ((B / β) * (1 + δ)) := by
  obtain ⟨G, hGm, hG, hGa⟩ := ht
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let t := B / β
  have ht0 : 0 < t := div_pos hB hβ
  obtain ⟨hm, hb, _⟩ :=
    (FormCalc.TraceRatioBounds.proof n R R (by omega) β hβ a s hs).1 h hh
  have hdom : ∀ᵐ η ∂μ, ‖FormCalc.traceRatio (n := n) β h a s η‖ ≤
      ‖t * (1 + G η)‖ := by
    filter_upwards [hGa] with η hη
    have he := hη.2
    rw [← div_div] at he
    change FormCalc.traceRatio β h a s η / t - 1 ≤ G η at he
    rw [Real.norm_of_nonneg (hb η).1,
      Real.norm_of_nonneg (mul_nonneg ht0.le (by linarith [hη.1]))]
    exact (div_le_iff₀ ht0).mp (by linarith) |>.trans_eq (mul_comm _ _)
  have hm1 : eLpNorm (fun η : Config (Site R R) n => 1 + G η)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (1 + δ) := by
    change eLpNorm ((fun _ => (1 : ℝ)) + G) _ _ ≤ _
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
    rw [eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, enorm_one,
      ENNReal.ofReal_add zero_le_one hδ, ENNReal.ofReal_one]
    exact add_le_add_right hG _
  refine (eLpNorm_mono_ae hm.aestronglyMeasurable hdom).trans ?_
  change eLpNorm (t • (fun η => 1 + G η)) _ _ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal ht0.le, ENNReal.ofReal_mul ht0.le]
  gcongr

end SigmaModel.MobWeakPeriod
