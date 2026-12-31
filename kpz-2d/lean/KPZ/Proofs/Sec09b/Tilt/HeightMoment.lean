module

public import KPZ.Statements.Sec09a.Lower
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec08.Rough.Moments
import KPZ.Proofs.Sanity

/-!
# Negative height moments at fixed endpoints

Shear and time translation reduce the estimate in the proof of Lemma 9.20
to a fluctuation moment at zero endpoints and the bound on the deficit.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TiltProof

private theorem fixed_height_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v a b : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hab : a + 2 ≤ b) (x y : Plane) :
    P.map (twoEndedHeight η d v ξ a b x y) =
      P.map (twoEndedHeight η d v ξ 0 (b - a) 0 0) := by
  let s := b - a
  let α : Plane := s⁻¹ • (y - x)
  have hs : 2 ≤ s := by dsimp [s]; linarith
  have he : s • α = y - x := by
    dsimp only [α]
    rw [smul_smul, mul_inv_cancel₀ (by linarith : s ≠ 0), one_smul]
  have h := (Foundations.twoEndedInvariance η d v ⊤ hd hv le_top Ω P ξ hξ x α a 1
    (fun _ => 0) (fun _ => s) (fun _ => 0) (fun _ => 0)
    (fun _ => by simpa only [zero_add] using hs)).1
  have hs' : s + a = b := by dsimp [s]; ring
  have hlaw : P.map (fun ω (_ : Fin 1) => twoEndedHeight η d v ξ a b x y ω) =
      P.map (fun ω (_ : Fin 1) => twoEndedHeight η d v ξ 0 s 0 0 ω) := by
    simpa only [hs', zero_add, zero_smul, add_zero, he, add_sub_cancel] using h
  have hF := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab).2.1 x y
  have hG := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 s
    (by simpa only [zero_add] using hs)).2.1 0 0
  have key := congrArg (Measure.map (fun f : Fin 1 → ℝ => f 0)) hlaw
  rw [Measure.map_map (measurable_pi_apply 0) (measurable_pi_iff.2 (fun _ => hF)),
    Measure.map_map (measurable_pi_apply 0) (measurable_pi_iff.2 (fun _ => hG))] at key
  exact key

public theorem negative_height_moment (h : MeanAndHighValues.Stmt) (η : Mollifier) (C₀ : ℝ)
    (hC₀ : 1 ≤ C₀) :
    ∃ B : ℝ → ℝ, (∀ p, 0 ≤ B p) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow C₀ d v →
    ∀ a b : ℝ, a + 2 ≤ b → ∀ x y : Plane, ∀ p : ℝ, 1 ≤ p →
      let s := b - a
      let F := twoEndedHeight η d v ξ a b x y
      let γ := velocity η d v P ξ
      let A := twoEndedGrowthSize η d v P ξ s
      (∫⁻ ω, ENNReal.ofReal (max (-(F ω - γ * s)) 0 ^ p) ∂P) ≤
        ENNReal.ofReal (B p * A ^ p) := by
  obtain ⟨Cm, _, hCm, hm⟩ := h η C₀ hC₀
  obtain ⟨Ce, c, hCe, hc, he⟩ := concavityTails_partHeight
  let B (p : ℝ) := (max p 1 / c) ^ p * (Real.exp (c * Cm) * Ce)
  refine ⟨B, fun p => mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity), ?_⟩
  intro Ω _ P _ ξ hξ d v hw a b hab x y p hp s F γ A
  have hs : 2 ≤ s := by dsimp [s]; linarith
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hA : 0 < A := zero_lt_one.trans_le (one_le_twoEndedGrowthSize ..)
  let G := twoEndedHeight η d v ξ 0 s 0 0
  let φ (u : ℝ) := ENNReal.ofReal (max (-(u - γ * s)) 0 ^ p)
  have hG := (Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise 0 s (by simpa only [zero_add] using hs)).2.1 0 0
  have hF := (Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise a b hab).2.1 x y
  have hφ : Measurable φ := ENNReal.measurable_ofReal.comp
    ((((measurable_id.sub_const _).neg).max measurable_const).pow_const _)
  have hFG : (∫⁻ ω, φ (F ω) ∂P) = ∫⁻ ω, φ (G ω) ∂P := by
    rw [← lintegral_map hφ hF,
      fixed_height_law hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le hab, lintegral_map hφ hG]
  change (∫⁻ ω, φ (F ω) ∂P) ≤ _
  rw [hFG]
  let m := ∫ ω, G ω ∂P
  have hdef : |γ * s - m| ≤ Cm * A := (hm Ω P ξ hξ d v hw s hs).1
  have hexp : (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |G ω - m| / A)) ∂P) ≤
      ENNReal.ofReal Ce := by
    simpa only [sub_zero] using
      (he η d v ⊤ hw.d_pos hw.v_pos le_top Ω P ξ hξ 0 s
        (by simpa only [zero_add] using hs) 0 0).2.1
  let K := (A * p / c) ^ p * Real.exp (c * Cm)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpt (ω : Ω) : φ (G ω) ≤ ENNReal.ofReal K *
      ENNReal.ofReal (Real.exp (c * |G ω - m| / A)) := by
    rw [← ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    let x := max (-(G ω - γ * s)) 0
    have hx : 0 ≤ x := le_max_right _ _
    have hx' : x ≤ |G ω - m| + Cm * A := by
      refine max_le ?_ (by positivity)
      linarith [neg_abs_le (G ω - m), le_abs_self (γ * s - m)]
    have hy : 0 ≤ c * x / A := by positivity
    have hscale : x = (A / c) * (c * x / A) := by field_simp
    calc
      x ^ p = (A / c) ^ p * (c * x / A) ^ p := by
        conv_lhs => rw [hscale]
        rw [Real.mul_rpow (by positivity) hy]
      _ ≤ (A / c) ^ p * (p ^ p * Real.exp (c * x / A)) :=
        mul_le_mul_of_nonneg_left (Rough.rpow_le_rpow_mul_exp hy hp₀) (by positivity)
      _ = (A * p / c) ^ p * Real.exp (c * x / A) := by
        rw [show A * p / c = (A / c) * p by ring, Real.mul_rpow (by positivity) hp₀.le, mul_assoc]
      _ ≤ K * Real.exp (c * |G ω - m| / A) := by
        unfold K
        rw [mul_assoc, ← Real.exp_add]
        gcongr
        calc
          c * x / A ≤ c * (|G ω - m| + Cm * A) / A := by gcongr
          _ = c * Cm + c * |G ω - m| / A := by
            field_simp
            ring
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal K *
        ENNReal.ofReal (Real.exp (c * |G ω - m| / A)) ∂P := lintegral_mono hpt
    _ ≤ ENNReal.ofReal (K * Ce) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK]
      exact mul_le_mul_right hexp _
    _ = _ := by
      dsimp only [K, B]
      rw [max_eq_left hp]
      rw [show A * p / c = A * (p / c) by ring, Real.mul_rpow hA.le (by positivity)]
      congr 1
      ring

end KPZ.TiltProof
