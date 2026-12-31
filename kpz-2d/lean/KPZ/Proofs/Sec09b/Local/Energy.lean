module

public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Proofs.Sec09b.Local.Clip
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Squared-error estimates and slab centring, Step 4 of the proof of Lemma 9.22. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem integral_sq_eq {X : Ω → ℝ} (hX : MemLp X 2 P) :
    (∫ ω, X ω ^ 2 ∂P) = ((eLpNorm X 2 P).toReal) ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hX.integrable_sq.aestronglyMeasurable]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hX.aestronglyMeasurable
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [← ENNReal.toReal_pow, h]
  congr 1
  apply lintegral_congr
  intro ω
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- Passing from the tilted log mass to the local approximation costs its
squared error and the (L^2) removal estimate. -/
public theorem slab_center_bound {ξ : NoiseSpace ⊤ → Ω → ℝ} {a b C : ℝ} (hC : 0 ≤ C)
    {F V G : Ω → ℝ} (hF : MemLp F 2 P) (hV : MemLp V 2 P) (hG : MemLp G 2 P)
    (hrem : eLpNorm (slabEffect P ξ a b F - slabEffect P ξ a b V) 2 P ≤ ENNReal.ofReal C) :
    (∫ ω, (slabEffect P ξ a b F ω - slabEffect P ξ a b G ω) ^ 2 ∂P) ≤
      2 * C ^ 2 + 8 * ∫ ω, (V ω - G ω) ^ 2 ∂P := by
  let m : MeasurableSpace Ω := offSlabSigma ξ a b
  let _ : MeasurableSpace Ω := mΩ
  let S := slabEffect P ξ a b
  have hS {X : Ω → ℝ} (hX : MemLp X 2 P) : MemLp (S X) 2 P := by
    dsimp only [S, slabEffect, integrateSlab]
    exact hX.sub (hX.condExp (m := m) (by norm_num))
  have hD : MemLp (V - G) 2 P := hV.sub hG
  have hnorm : eLpNorm (S V - S G) 2 P ≤
      eLpNorm (V - G) 2 P + eLpNorm (V - G) 2 P := by
    have hlin : S V - S G =ᵐ[P] (V - G) - P[V - G | m] := by
      filter_upwards [condExp_sub (hV.integrable (by norm_num)) (hG.integrable (by norm_num)) m]
        with ω hω
      dsimp only [S, slabEffect, integrateSlab, Pi.sub_apply]
      change V ω - P[V | m] ω - (G ω - P[G | m] ω) = V ω - G ω - P[V - G | m] ω
      rw [hω]
      simp only [Pi.sub_apply]
      ring
    rw [eLpNorm_congr_ae hlin]
    refine (eLpNorm_sub_le (by norm_num)).trans ?_
    exact add_le_add_right (eLpNorm_condExp_le_eLpNorm (V - G) (m := m) (by norm_num)) _
  have hE : MemLp (S V - S G) 2 P := (hS hV).sub (hS hG)
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hD.eLpNorm_ne_top, hD.eLpNorm_ne_top⟩) hnorm
  rw [ENNReal.toReal_add hD.eLpNorm_ne_top hD.eLpNorm_ne_top] at he
  have hFrem : MemLp (S F - S V) 2 P := (hS hF).sub (hS hV)
  have hrem' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrem
  rw [ENNReal.toReal_ofReal hC] at hrem'
  change (∫ ω, ((S F - S G) ω) ^ 2 ∂P) ≤ 2 * C ^ 2 + 8 * ∫ ω, ((V - G) ω) ^ 2 ∂P
  calc
    _ ≤ ∫ ω, 2 * ((S F - S V) ω) ^ 2 + 2 * ((S V - S G) ω) ^ 2 ∂P := by
      refine integral_mono ((hS hF).sub (hS hG)).integrable_sq
        ((hFrem.integrable_sq.const_mul 2).add (hE.integrable_sq.const_mul 2)) fun ω => ?_
      simp only [Pi.sub_apply]
      nlinarith only [sq_nonneg (S F ω - S V ω - (S V ω - S G ω))]
    _ ≤ _ := by
      rw [integral_add (hFrem.integrable_sq.const_mul 2) (hE.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul, integral_sq_eq hFrem, integral_sq_eq hE,
        integral_sq_eq hD]
      have hrem2 := sq_le_sq' (show -C ≤ (eLpNorm (S F - S V) 2 P).toReal by
        linarith only [hC, ENNReal.toReal_nonneg (a := eLpNorm (S F - S V) 2 P)]) hrem'
      have hnorm2 := sq_le_sq' (show -((eLpNorm (V - G) 2 P).toReal +
        (eLpNorm (V - G) 2 P).toReal) ≤ (eLpNorm (S V - S G) 2 P).toReal by
          have h₁ : 0 ≤ (eLpNorm (V - G) 2 P).toReal := ENNReal.toReal_nonneg
          have h₂ : 0 ≤ (eLpNorm (S V - S G) 2 P).toReal := ENNReal.toReal_nonneg
          linarith only [h₁, h₂]) he
      nlinarith only [hrem2, hnorm2]

/-- Integrate the clipped-error bound with a fourth moment and the loss
event from the posterior estimate. -/
public theorem clipped_integral_bound {L T : Ω → ℝ≥0∞}
    (hLm : Measurable L) (hTm : Measurable T) {V G : Ω → ℝ} (hGm : Measurable G)
    {B γ : ℝ} (hB : 0 < B) (hV : MemLp V 2 P) (hV4 : MemLp V 4 P)
    (hEq : ∀ᵐ ω ∂P, T ω ≠ 0 ∧ T ω ≠ ⊤ ∧ L ω ≤ T ω ∧
      V ω = Real.log (T ω).toReal - γ ∧ G ω = clippedLog B γ (L ω)) :
    MemLp G 2 P ∧
      (∫ ω, (V ω - G ω) ^ 2 ∂P) ≤
        1 + 4 * (∫ ω, V ω ^ 4 ∂P) / B ^ 2 + 4 * B ^ 2 * P.real {ω | L ω / T ω < 1 / 2} := by
  have hG : MemLp G 2 P := by
    refine (hV.abs.add (memLp_const B)).mono hGm.aestronglyMeasurable ?_
    filter_upwards [hEq] with ω hω
    simp only [Pi.add_apply, Real.norm_eq_abs, hω.2.2.2.2]
    have hl := clipped_abs (γ := γ) hB.le hω.2.2.1 hω.2.1
    rw [← hω.2.2.2.1] at hl
    change |clippedLog B γ (L ω)| ≤ |(|V ω| + B)|
    rwa [abs_of_nonneg (add_nonneg (abs_nonneg _) hB.le)]
  refine ⟨hG, ?_⟩
  let E := {ω | L ω / T ω < 1 / 2}
  have hE : MeasurableSet E := measurableSet_lt (hLm.div hTm) measurable_const
  have hV4int : Integrable (fun ω => V ω ^ 4) P := by
    have hh := hV4.integrable_norm_pow' (p := 4)
    refine hh.congr (.of_forall fun ω => ?_)
    change ‖V ω‖ ^ 4 = V ω ^ 4
    rw [Real.norm_eq_abs, show |V ω| ^ 4 = (|V ω| ^ 2) ^ 2 by ring, sq_abs]
    ring
  have hI : Integrable (fun ω => 1 + (4 / B ^ 2) * V ω ^ 4) P :=
    (integrable_const _).add (hV4int.const_mul _)
  have hJ : Integrable (E.indicator (fun _ => 4 * B ^ 2)) P :=
    (integrable_const _).indicator hE
  have he : ∀ᵐ ω ∂P, (V ω - G ω) ^ 2 ≤
      1 + (4 / B ^ 2) * V ω ^ 4 + E.indicator (fun _ => 4 * B ^ 2) ω := by
    classical
    filter_upwards [hEq] with ω hω
    have hh := clipped_sq_error (γ := γ) hB hω.2.2.1 hω.1 hω.2.1
    dsimp only at hh
    rw [← hω.2.2.2.1, ← hω.2.2.2.2] at hh
    simpa only [E, indicator, mem_ofPred_eq, div_mul_eq_mul_div, mul_comm (V ω ^ 4)] using hh
  have h := integral_mono_ae (hV.sub hG).integrable_sq (hI.add hJ) he
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_add hI hJ, integral_add (integrable_const _) (hV4int.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_indicator hE, setIntegral_const, smul_eq_mul] at h
  simpa only [div_mul_eq_mul_div, mul_comm (4 * B ^ 2),
    mul_comm (∫ ω, V ω ^ 4 ∂P)] using h

end KPZ.IntervalLocal
