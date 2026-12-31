module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Foundations.Products
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Upper
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Lp
import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Strong.Velocity

/-!
# Step 1 of the proof of Lemma 6.2 of the SHF paper: the bound in `L^p`

Source: `paper-shf/sections/06-fluctuations.tex:99-114` ((e.ball.upper)).

`upper_lp`: for `0 < v ≤ 1`, `T ≥ 2`, `a > 0` and `1 ≤ p`,
`‖(D_T(a√T) - γT)_+‖_p ≤ |log(8e^{a²/2}/a²)| + C(p) A(T+2)` with
`C(p) = C₇.₃(2p) + 5C₇.₃(2p)²` (`C₇.₃` the constant of paper 2, Corollary 7.3, `α = 1`): the
supremum `S` of paper 2 at the start `-1` (`supStart`), the pathwise bound
`D_T(a√T) ≤ log(4C(a)) + γ(T+2) + S + 5S²/A(T+2)` (`disk_upper_pathwise`), `γ ≤ 0`
(`Strong.negativeVelocity`) and `eLpNorm_le_quad`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

public section

/-- `log` of a positive mass bounded by `ofReal K`. -/
theorem log_toReal_le {M : ℝ≥0∞} {K : ℝ} (hM : 0 < M) (hK : M ≤ ENNReal.ofReal K) :
    Real.log M.toReal ≤ Real.log K := by
  have hMt : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK
  have hpos : 0 < M.toReal := ENNReal.toReal_pos hM.ne' hMt
  refine Real.log_le_log hpos ?_
  have hK0 : 0 < K := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hK
    exact absurd (le_antisymm hK bot_le) hM.ne'
  exact (ENNReal.toReal_le_toReal hMt ENNReal.ofReal_ne_top).2 hK |>.trans_eq
    (ENNReal.toReal_ofReal hK0.le)

/-- **Step 1 of the proof of Lemma 6.2, in `L^p`.** -/
theorem upper_lp (η : Mollifier) (p : ℝ) : ∃ C : ℝ, 0 < C ∧ (1 ≤ p →
    ∀ a : ℝ, 0 < a → ∀ v : ℝ, 0 < v → v ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P → ∀ T : ℝ, 2 ≤ T →
      eLpNorm (fun ω => max (diskLog (kernelFlow η (refCutoff v) v ξ) T (a * Real.sqrt T) ω -
          velocity η (refCutoff v) v P ξ * T) 0) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (|Real.log (2 * Real.exp (a ^ 2 / 2) / a ^ 2 * 4)| +
          C * twoEndedGrowthSize η (refCutoff v) v P ξ (T + 2))) := by
  obtain ⟨CB, hCB, hB⟩ := exists_supStart η (2 * p)
  refine ⟨CB + 5 * CB ^ 2, by positivity, fun hp a ha v hv hv1 Ω _ P _ ξ hξ T hT => ?_⟩
  obtain ⟨Cn, cn, hCn, hcn, hneg⟩ := Strong.NegativeVelocity.proof η 1 one_pos
  have hγ : velocity η (refCutoff v) v P ξ ≤ 0 :=
    ((hneg Ω P ξ hξ.toIsWhiteNoise v hv hv1).2.2).trans (by linarith)
  set ε := refCutoff v with hεdef
  have hε : 0 < ε := Real.exp_pos _
  set γ := velocity η ε v P ξ with hγdef
  set A := twoEndedGrowthSize η ε v P ξ (T + 2) with hAdef
  have hA1 : 1 ≤ A := Transfer.one_le_twoEndedGrowthSize η ε v P ξ (T + 2)
  set r := growthRadius η ε v P ξ (T + 2) with hrdef
  have hr2 : r ^ 2 = (T + 2) * A := Real.sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  obtain ⟨hXm, hXp⟩ := hB (by linarith) v hv hv1 Ω P ξ hξ.toIsWhiteNoise (-1) (T + 2)
    (by linarith)
  set X := supStart η v P ξ (-1) (T + 2) with hXdef
  have hXae : ∀ᵐ ω ∂P, X ω < ⊤ :=
    ae_lt_top_of_eLpNorm hXm.aestronglyMeasurable.aemeasurable (by linarith)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hXp)
  set S : Ω → ℝ := fun ω => (X ω).toReal with hSdef
  have hSm : AEStronglyMeasurable S P :=
    (ENNReal.measurable_toReal.comp_aemeasurable hXm.aestronglyMeasurable.aemeasurable)
      |>.aestronglyMeasurable
  have hSp : eLpNorm S (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal (CB * A) :=
    (eLpNorm_toReal_le hXm.aestronglyMeasurable.aemeasurable _).trans hXp
  have hconv := Foundations.twoEndedConvex η ε v ⊤ hε hv.le le_top Ω P ξ hξ.toIsWhiteNoise
    (-1) (T + 1) (by linarith)
  have hT0 : (0 : ℝ) < T := by linarith
  have hq : 0 < a * Real.sqrt T := mul_pos ha (Real.sqrt_pos.2 hT0)
  set c₀ := |Real.log (2 * Real.exp (a ^ 2 / 2) / a ^ 2 * 4)| with hc₀
  have hfm : AEStronglyMeasurable (fun ω => max (diskLog (kernelFlow η ε v ξ) T
      (a * Real.sqrt T) ω - γ * T) 0) P := by
    refine (Measurable.aestronglyMeasurable ?_)
    exact (((Real.measurable_log.comp (ENNReal.measurable_toReal.comp
      (measurable_disk η hξ.toIsWhiteNoise hε hv.le hT0 _))).sub_const _).max measurable_const)
  have hpt : ∀ᵐ ω ∂P, |max (diskLog (kernelFlow η ε v ξ) T (a * Real.sqrt T) ω - γ * T) 0| ≤
      c₀ + |S ω| + 5 / A * S ω ^ 2 := by
    filter_upwards [hXae, hconv.1] with ω hXω hMω
    have hS0 : 0 ≤ S ω := ENNReal.toReal_nonneg
    have hlin : ∀ x y, twoEndedHeight η ε v ξ (-1) (T + 1) x y ω ≤
        γ * (T + 2) + S ω * (1 + ‖x‖ / r + ‖y‖ / r) := by
      intro x y
      have h := abs_le_of_iSup (g := fun x y => twoEndedHeight η ε v ξ (-1) (T + 1) x y ω)
        (c := γ * (T + 2)) hr hXω.ne (by
          refine le_of_eq ?_
          simp only [X, supStart]
          rw [show (-1 : ℝ) + (T + 2) = T + 1 by ring]) x y
      linarith [(abs_le.1 h).2]
    have hup := disk_upper_pathwise η hξ.toIsWhiteNoise hε hv.le ha hT hS0 hr
      (by linarith : (0 : ℝ) < A) hr2 (fun x y => hMω x y) hlin
    have hlog := log_toReal_le (disk_pos η hξ.toIsWhiteNoise hε hv.le hT0 hq ω) hup
    have hK : Real.log (2 * Real.exp (a ^ 2 / 2) / a ^ 2 *
        (4 * Real.exp (γ * (T + 2) + S ω + 5 * S ω ^ 2 / A))) =
        Real.log (2 * Real.exp (a ^ 2 / 2) / a ^ 2 * 4) +
          (γ * (T + 2) + S ω + 5 * S ω ^ 2 / A) := by
      rw [← mul_assoc, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    rw [hK] at hlog
    have hD : diskLog (kernelFlow η ε v ξ) T (a * Real.sqrt T) ω - γ * T ≤
        c₀ + S ω + 5 / A * S ω ^ 2 := by
      have e1 : Real.log (2 * Real.exp (a ^ 2 / 2) / a ^ 2 * 4) ≤ c₀ := le_abs_self _
      have e2 : γ * (T + 2) ≤ γ * T := by nlinarith
      have e3 : 5 * S ω ^ 2 / A = 5 / A * S ω ^ 2 := by ring
      unfold diskLog
      linarith
    have hnn : 0 ≤ c₀ + |S ω| + 5 / A * S ω ^ 2 := by positivity
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg hS0]
    rw [abs_of_nonneg hS0] at hnn
    exact max_le hD hnn
  have hq' := eLpNorm_le_quad hfm hSm (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 5 / A)
    (by positivity : 0 ≤ CB * A) hp hSp hpt
  refine hq'.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hA0 : A ≠ 0 := by positivity
  have h5 : 5 / A * (CB * A) ^ 2 = 5 * CB ^ 2 * A := by field_simp
  rw [h5]
  ring

end

end KPZ.SHF.DiskMassProof
