module

public import KPZ.Statements.Sec08.Association
import KPZ.Proofs.Sec09a.LocalTest.LogCorrection
import KPZ.Proofs.Foundations.Monotone.Composition
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Conditional transfer from a share of the mass to the logarithm

The conditional association argument of Step 5 of the proof of Lemma 9.10.
The correction separates the linear covariance from a quadratic error. The latter is
computed from the total mass times its assigned share.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.LocalTest

private theorem logCorrection_condMono {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P)
    {S : Set (ℝ × Plane)} {H : {m : MeasurableSpace Ω // m ≤ mΩ}}
    (hind : Indep H.1 (noiseSigma ξ S) P) {U V : Ω → ℝ}
    (hU : IsCondNondecreasingInNoise ξ S H P U) (hV : IsCondNondecreasingInNoise ξ S H P V)
    (hpos : ∀ᵐ ω ∂P, 0 ≤ U ω ∧ 0 ≤ V ω ∧ 0 < U ω + V ω)
    {Q : ℝ} (hQ : 0 < Q) :
    IsCondNondecreasingInNoise ξ S H P (fun ω => logCorrection Q (U ω) (V ω)) := by
  let D : Set (Fin 2 → ℝ) := {a | 0 ≤ a 0 ∧ 0 ≤ a 1 ∧ 0 < a 0 + a 1}
  have hD : MeasurableSet D := by
    refine (measurableSet_le measurable_const (measurable_pi_apply 0)).inter ?_
    exact (measurableSet_le measurable_const (measurable_pi_apply 1)).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply 0).add (measurable_pi_apply 1)))
  have hu : IsUpperSet D := by
    intro a b hab ha
    exact ⟨ha.1.trans (hab 0), ha.2.1.trans (hab 1),
      ha.2.2.trans_le (add_le_add (hab 0) (hab 1))⟩
  let F : Fin 2 → Ω → ℝ := ![U, V]
  have hF (i : Fin 2) : IsCondNondecreasingInNoise ξ S H P (F i) := by
    fin_cases i
    · exact hU
    · exact hV
  have hDae : ∀ᵐ ω ∂P, (fun i => F i ω) ∈ D := hpos
  let Ψ := fun p : Ω × (Fin 2 → ℝ) => logCorrection Q (p.2 0) (p.2 1)
  have hΨ₀ : Measurable (fun a : Fin 2 → ℝ => logCorrection Q (a 0) (a 1)) := by
    unfold logCorrection
    fun_prop
  have hΨ : Measurable[H.1.prod inferInstance] Ψ := hΨ₀.comp measurable_snd
  have hΨm (ω : Ω) : MonotoneOn (fun a => Ψ (ω, a)) D := by
    intro a ha b hb hab
    exact logCorrection_le hQ ha.1 ha.2.2 (hab 0) (hab 1)
  exact condNondecreasingInNoiseComp l Ω P ξ hξ S H hind 2 F hF D hD hu hDae Ψ hΨ hΨm

/-- Integrated conditional covariance transfer for a single part of the partition. -/
public theorem conditional_log_transfer (hAssoc : Association.partCond.Stmt)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞} (hl : 0 < l)
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {S : Set (ℝ × Plane)}
    {H : {m : MeasurableSpace Ω // m ≤ mΩ}} (hind : Indep H.1 (noiseSigma ξ S) P)
    {U V g : Ω → ℝ}
    (hU : IsCondNondecreasingInNoise ξ S H P U) (hV : IsCondNondecreasingInNoise ξ S H P V)
    (hg : IsCondNondecreasingInNoise ξ S H P g)
    (hpos : ∀ᵐ ω ∂P, 0 ≤ U ω ∧ 0 ≤ V ω ∧ 0 < U ω + V ω)
    (hUm : AEStronglyMeasurable U P)
    (hZ : MemLp (fun ω => U ω + V ω) 2 P)
    (hlog : Integrable (fun ω => Real.log (U ω + V ω)) P)
    {A m : ℝ} (hgm : AEStronglyMeasurable g P) (hg₀ : ∀ᵐ ω ∂P, 0 ≤ g ω ∧ g ω ≤ A)
    (hm₀ : 0 ≤ m) (hm : condExp H.1 P g =ᵐ[P] fun _ => m)
    {Q : ℝ} (hQ : 0 < Q) {D : Set Ω} (hD : MeasurableSet[H.1] D) :
    (∫ ω in D, (g ω - m) * U ω ∂P) / Q -
        A * (∫ ω in D, (U ω + V ω) * U ω ∂P) / Q ^ 2 ≤
      ∫ ω in D, (g ω - m) * Real.log (U ω + V ω) ∂P := by
  let Z := fun ω => U ω + V ω
  let L := fun ω => Real.log (Z ω)
  let W := fun ω => Z ω * U ω
  let F := fun ω => logCorrection Q (U ω) (V ω)
  let e := fun ω => g ω - m
  have hUb : Integrable U P := (hZ.integrable (by norm_num)).mono' hUm (by
    filter_upwards [hpos] with ω ⟨hu, hv, _⟩
    rw [Real.norm_of_nonneg hu]
    linarith)
  have hW : Integrable W P := hZ.integrable_sq.mono'
    (hZ.aestronglyMeasurable.mul hUm) (by
      filter_upwards [hpos] with ω ⟨hu, hv, hz⟩
      change ‖Z ω * U ω‖ ≤ Z ω ^ 2
      have hh : U ω ≤ Z ω := by dsimp [Z]; linarith
      rw [Real.norm_of_nonneg (mul_nonneg hz.le hu), pow_two]
      exact mul_le_mul_of_nonneg_left hh hz.le)
  have hF : Integrable F P := (hlog.sub (hUb.div_const Q)).add (hW.div_const (Q ^ 2))
  have hgabs : ∀ᵐ ω ∂P, ‖g ω‖ ≤ A := by
    filter_upwards [hg₀] with ω ⟨h, h'⟩
    rwa [Real.norm_of_nonneg h]
  have hgI : Integrable g P := Integrable.of_bound hgm A hgabs
  have he_abs : ∀ᵐ ω ∂P, ‖e ω‖ ≤ A + |m| := by
    filter_upwards [hgabs] with ω hω
    exact (norm_sub_le _ _).trans (add_le_add_left hω _)
  have heM : AEStronglyMeasurable e P := hgm.sub aestronglyMeasurable_const
  have hFmono := logCorrection_condMono hξ hind hU hV hpos hQ
  have h := hAssoc l hl Ω P ξ hξ S H hind F g hFmono hg (.inr ⟨hF, A, hgabs⟩) D hD
  have hge : 0 ≤ ∫ ω in D, e ω * F ω ∂P := by
    have hc : (∫ ω in D, condExp H.1 P F ω * condExp H.1 P g ω ∂P) =
        (∫ ω in D, F ω ∂P) * m := by
      calc
        _ = ∫ ω in D, condExp H.1 P F ω * m ∂P := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae hm] with ω hω
          rw [hω]
        _ = _ := by rw [integral_mul_const, setIntegral_condExp H.2 hF hD]
    rw [hc] at h
    have hFg : Integrable (fun ω => g ω * F ω) P := hF.bdd_mul hgm hgabs
    have heq : (fun ω => e ω * F ω) = (fun ω => g ω * F ω - F ω * m) := by
      funext ω
      dsimp [e]
      ring
    rw [heq, integral_sub hFg.restrict (hF.mul_const m).restrict, integral_mul_const]
    apply sub_nonneg.mpr
    simpa only [mul_comm] using h
  have hEL : Integrable (fun ω => e ω * L ω) P := hlog.bdd_mul heM he_abs
  have hEU : Integrable (fun ω => e ω * U ω) P := hUb.bdd_mul heM he_abs
  have hEW : Integrable (fun ω => e ω * W ω) P := hW.bdd_mul heM he_abs
  have hsplit : (∫ ω in D, e ω * F ω ∂P) =
      (∫ ω in D, e ω * L ω ∂P) - (∫ ω in D, e ω * U ω ∂P) / Q +
        (∫ ω in D, e ω * W ω ∂P) / Q ^ 2 := by
    have heq : (fun ω => e ω * F ω) =
        (fun ω => e ω * L ω - (e ω * U ω) / Q + (e ω * W ω) / Q ^ 2) := by
      funext ω
      dsimp [F, L, W, Z, logCorrection]
      ring
    have h₁ : Integrable (fun ω => e ω * L ω - e ω * U ω / Q) (P.restrict D) :=
      (hEL.sub (hEU.div_const Q)).restrict
    have h₂ : Integrable (fun ω => e ω * W ω / Q ^ 2) (P.restrict D) := (hEW.div_const _).restrict
    have h₃ : Integrable (fun ω => e ω * U ω / Q) (P.restrict D) := (hEU.div_const _).restrict
    rw [heq, integral_add h₁ h₂, integral_sub hEL.restrict h₃, integral_div, integral_div]
  have hW' : (∫ ω in D, e ω * W ω ∂P) ≤ A * (∫ ω in D, W ω ∂P) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hEW.restrict (hW.const_mul A).restrict
    apply ae_restrict_of_ae
    filter_upwards [hg₀, hpos] with ω hgω hposω
    exact mul_le_mul_of_nonneg_right (by dsimp [e]; linarith [hgω.2])
      (mul_nonneg hposω.2.2.le hposω.1)
  have hW'' := div_le_div_of_nonneg_right hW' (sq_nonneg Q)
  rw [hsplit] at hge
  change _ - A * (∫ ω in D, W ω ∂P) / Q ^ 2 ≤ ∫ ω in D, e ω * L ω ∂P
  linarith

end KPZ.LocalTest
