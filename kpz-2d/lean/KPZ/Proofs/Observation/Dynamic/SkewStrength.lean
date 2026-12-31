module

import KPZ.Proofs.Common.ObservationTime
public import KPZ.Proofs.Sec07.Skew.FourierSkew
import KPZ.Proofs.Sec07.Skew.ProductExpansion
import KPZ.Proofs.Sec07.Skew.Readouts
import KPZ.Proofs.Sec07.Skew.StationaryPairing
public import KPZ.Proofs.Sec07.Skew.NumericalNormalization
public import KPZ.Defs.Observation.Dynamic
import KPZ.Proofs.Observation.Dynamic.SkewPairing
import KPZ.Proofs.Foundations.LinearField.TimeLaw
import KPZ.Proofs.Foundations.LinearField.Measurable
import KPZ.Proofs.Sec05.Free.Heat

/-!
# The skew entry at small strength, at a general law

Copied from `KPZ/Proofs/Sec07/Skew/WeakStrength.lean` (original paper, law β_τ; Step 1 of the proof of
Lemma 7.4), with β_τ replaced by a law ν on [0, ∞). The per-time expansion
`skew_single_expansion` (private there) is copied unchanged; only the final average over the
law of times changes.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Observation.DynamicProof

open Foundations.LinearField Skew

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

private theorem integral_of_pair_law {U V : Ω → Height} (hU : Measurable U) (hV : Measurable V)
    (h : P.map (fun ω => (U ω,V ω)) = P.map (fun ω => (V ω,U ω)))
    {F : Height × Height → ℝ} (hF : Measurable F) :
    (∫ ω, F (U ω,V ω) ∂P) = ∫ ω, F (V ω,U ω) ∂P := by
  rw [← integral_map (hU.prodMk hV).aemeasurable hF.aestronglyMeasurable,
    h, integral_map (hV.prodMk hU).aemeasurable hF.aestronglyMeasurable]

private theorem integral_cubicCorrection_split (a b c : Fin 3 → Ω → ℝ)
    (ha : ∀ i, MemLp (a i) 3 P) (hb : ∀ i, MemLp (b i) 3 P) (hc : ∀ i, MemLp (c i) 3 P) :
    (∫ ω, cubicCorrection (fun i => a i ω) (fun i => b i ω + c i ω) ∂P) =
      (∫ ω, cubicCorrection (fun i => a i ω) (fun i => b i ω) ∂P) +
      (∫ ω, cubicCorrection (fun i => a i ω) (fun i => c i ω) ∂P) := by
  rw [← integral_add (cubicCorrection_integrable a b ha hb) (cubicCorrection_integrable a c ha hc)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by unfold cubicCorrection; ring

private theorem abs_sub_cubic_errors {x y a b c r s v K : ℝ}
    (hx : |x - r*a - v*(b+c)| ≤ K) (hy : |y - r*a - v*(s+c)| ≤ K) :
    |x - y - v*(b-s)| ≤ 2*K := by
  calc
    _ = |(x-r*a-v*(b+c)) - (y-r*a-v*(s+c))| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (by ring))

private theorem skew_single_expansion (η : Mollifier) (ψ : MatrixBump)
    {d : ℝ} {l : ℝ≥0∞} (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (i : Fin 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ H : ℝ → Ω → Height, IsStationarySolution η d v ξ P H →
      ∀ t : ℝ,
      let f := radialTestNumerator ψ
      let g := directionalTestNumerator η ψ d i
      let X := linearPairing η d ξ
      let Q := correctionPairing η d ξ
      let V := fun z => directionalHeightTest η ψ d l i z ^ 2
      let W := radialHeightTest ψ l
      |(∫ ω, V (H 0 ω) * W (H t ω) - V (H t ω) * W (H 0 ω) ∂P) -
        v^2 * ((∫ ω, Q f t ω * (X g 0 ω * X g 0 ω) ∂P) -
          (∫ ω, Q f 0 ω * (X g t ω * X g t ω) ∂P) +
          2 * ((∫ ω, Q g 0 ω * (X f t ω * X g 0 ω) ∂P) -
            (∫ ω, Q g t ω * (X f 0 ω * X g t ω) ∂P)))| ≤ B * (Real.sqrt v)^5 := by
  let f := radialTestNumerator ψ
  let g := directionalTestNumerator η ψ d i
  let h : Fin 3 → Plane → ℝ := ![periodize l f, periodize l g, periodize l g]
  have hdata (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (h i) ∧ IsPeriodic l (h i) ∧ cellMean l (h i) = 0 := by
    fin_cases i
    · exact radial_test_data ψ hl hlt
    · exact directional_test_data η ψ hd hl hlt _
    · exact directional_test_data η ψ hd hl hlt _
  obtain ⟨B, hB, hE⟩ := tested_product_expansion η hd hl hlt h
    (fun j => (hdata j).1) (fun j => (hdata j).2.1) (fun j => (hdata j).2.2)
  have hm (j : Fin 3) := tested_coefficients_moments η hd hl hlt (hdata j).1.continuous
  choose C hC hCm using hm
  refine ⟨2*B, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ v hv hv₁ H hH t f' g' X Q V W
  let L := stationaryHeatHeight η d 1 ξ
  let a (r : Fin 3 → ℝ) (j : Fin 3) (ω : Ω) := heightLinearTest l (h j) (L (r j) ω)
  let q (r : Fin 3 → ℝ) (j : Fin 3) (ω : Ω) := ∫ x in cell l, h j x * heatCorrection η d ξ (r j) ω x
  let b (r : Fin 3 → ℝ) (j : Fin 3) (ω : Ω) := heightLocalQuadratic l (h j) (L (r j) ω)
  have hLa (r : Fin 3 → ℝ) (j : Fin 3) : MemLp (a r j) 3 P :=
    (hCm j Ω P ξ hξ (r j)).1.trans_lt ENNReal.ofReal_lt_top
  have hLq (r : Fin 3 → ℝ) (j : Fin 3) : MemLp (q r j) 3 P :=
    (hCm j Ω P ξ hξ (r j)).2.2.1.trans_lt ENNReal.ofReal_lt_top
  have hLb (r : Fin 3 → ℝ) (j : Fin 3) : MemLp (b r j) 3 P :=
    (hCm j Ω P ξ hξ (r j)).2.2.2.trans_lt ENNReal.ofReal_lt_top
  let r : Fin 3 → ℝ := ![t,0,0]
  let r' : Fin 3 → ℝ := ![0,t,t]
  let O (r : Fin 3 → ℝ) := ∫ ω, cubicLead (fun j => normalizedHeightTest l (h j) (H (r j) ω)) ∂P
  let A (r : Fin 3 → ℝ) := ∫ ω, cubicLead (fun j => a r j ω) ∂P
  let J (r : Fin 3 → ℝ) := ∫ ω, cubicCorrection (fun j => a r j ω) (fun j => q r j ω) ∂P
  let K (r : Fin 3 → ℝ) := ∫ ω, cubicCorrection (fun j => a r j ω) (fun j => b r j ω) ∂P
  have hExp (r : Fin 3 → ℝ) : |O r - (Real.sqrt v)^3 * A r - v^2 * (J r + K r)| ≤
      B * (Real.sqrt v)^5 := by
    have hm := hE Ω P ξ hξ v hv hv₁ H hH r
    change |O r - (Real.sqrt v)^3 * A r -
      v^2 * (∫ ω, cubicCorrection (fun j => a r j ω) (fun j => q r j ω + b r j ω) ∂P)| ≤ _ at hm
    rw [integral_cubicCorrection_split _ _ _ (hLa r) (hLq r) (hLb r)] at hm
    exact hm
  have hLM (u : ℝ) : Measurable (L u) := by
    change Measurable (Function.uncurry (stationaryHeatHeight η d 1 ξ) ∘ (fun ω : Ω => (u,ω)))
    exact (measurable_stationaryHeatHeight hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt (N := 1) one_pos).comp
      (measurable_const.prodMk measurable_id)
  have hswap : P.map (fun ω => (L 0 ω, L t ω)) = P.map (fun ω => (L t ω, L 0 ω)) :=
    height_pair_swap hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt one_pos 0 t
  have hw : Continuous (periodize l (heatKernel 1)) :=
    (freeHeat_periodized_spatial (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
      one_pos).1.continuous
  let F (z : Height × Height) := ![z.2,z.1,z.1]
  have hF (j : Fin 3) : Measurable (fun z => F z j) := by
    fin_cases j
    · exact measurable_snd
    · exact measurable_fst
    · exact measurable_fst
  have hAm : Measurable (fun z => cubicLead (fun j => heightLinearTest l (h j) (F z j))) := by
    unfold cubicLead
    exact (((heightLinearTest_measurable l (hdata 0).1.continuous).comp (hF 0)).mul
      ((heightLinearTest_measurable l (hdata 1).1.continuous).comp (hF 1))).mul
      ((heightLinearTest_measurable l (hdata 2).1.continuous).comp (hF 2))
  have hKm : Measurable (fun z => cubicCorrection
      (fun j => heightLinearTest l (h j) (F z j)) (fun j => heightLocalQuadratic l (h j) (F z j))) := by
    have h₁ (j : Fin 3) := (heightLinearTest_measurable l (hdata j).1.continuous).comp (hF j)
    have h₂ (j : Fin 3) := (heightLocalQuadratic_measurable l (hdata j).1.continuous hw).comp (hF j)
    unfold cubicCorrection
    exact ((((h₂ 0).mul (h₁ 1)).mul (h₁ 2)).add (((h₁ 0).mul (h₂ 1)).mul (h₁ 2))).add
      (((h₁ 0).mul (h₁ 1)).mul (h₂ 2))
  have hAeq : A r = A r' := by
    simpa [A, a, r, r', F, cubicLead] using integral_of_pair_law (hLM 0) (hLM t) hswap hAm
  have hKeq : K r = K r' := by
    simpa [K, a, b, r, r', F, cubicCorrection] using integral_of_pair_law (hLM 0) (hLM t) hswap hKm
  have hRev := hExp r'
  rw [← hAeq, ← hKeq] at hRev
  have herr := abs_sub_cubic_errors (hExp r) hRev
  have hObs (r : Fin 3 → ℝ) (j : Fin 3) :
      MemLp (fun ω => normalizedHeightTest l (h j) (H (r j) ω)) 3 P := by
    obtain ⟨_, _, hh⟩ := testExpansion_rescaled_error η hd hl hlt (hdata j).1 (hdata j).2.1 (hdata j).2.2
    have hE := hh Ω P ξ hξ v hv hv₁ H hH (r j)
    let s := Real.sqrt v
    have hs : s ≠ 0 := (Real.sqrt_pos.2 hv).ne'
    let E := fun ω => (normalizedHeightTest l (h j) (H (r j) ω) - s * a r j ω -
      s^2 * (q r j ω + b r j ω)) / s^3
    have hEM : MemLp E 3 P := hE.trans_lt ENNReal.ofReal_lt_top
    refine (((hLa r j).const_mul s).add (((hLq r j).add (hLb r j)).const_mul (s^2)) |>.add
      (hEM.const_mul (s^3))).ae_eq ?_
    exact Filter.Eventually.of_forall fun ω => by
      change s * a r j ω + s^2 * (q r j ω + b r j ω) + s^3 * E ω = _
      unfold E
      field_simp [hs]
      ring
  have hO : (∫ ω, V (H 0 ω) * W (H t ω) - V (H t ω) * W (H 0 ω) ∂P) = O r - O r' := by
    unfold O
    rw [← integral_sub (cubicLead_integrable _ (hObs r)) (cubicLead_integrable _ (hObs r'))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => by
      simp [V, W, r, r', h, f, g, cubicLead, radialHeightTest, directionalHeightTest]
      ring
  have hJ (r : Fin 3 → ℝ) : J r =
      (∫ ω, q r 0 ω * a r 1 ω * a r 2 ω ∂P) +
      (∫ ω, a r 0 ω * q r 1 ω * a r 2 ω ∂P) +
      (∫ ω, a r 0 ω * a r 1 ω * q r 2 ω ∂P) := by
    have h₀ := cubicLead_integrable ![q r 0, a r 1, a r 2] (fun i => by
      fin_cases i
      · exact hLq _ _
      · exact hLa _ _
      · exact hLa _ _)
    have h₁ := cubicLead_integrable ![a r 0, q r 1, a r 2] (fun i => by
      fin_cases i
      · exact hLa _ _
      · exact hLq _ _
      · exact hLa _ _)
    have h₂ := cubicLead_integrable ![a r 0, a r 1, q r 2] (fun i => by
      fin_cases i
      · exact hLa _ _
      · exact hLa _ _
      · exact hLq _ _)
    change Integrable (fun ω => q r 0 ω * a r 1 ω * a r 2 ω) P at h₀
    change Integrable (fun ω => a r 0 ω * q r 1 ω * a r 2 ω) P at h₁
    change Integrable (fun ω => a r 0 ω * a r 1 ω * q r 2 ω) P at h₂
    unfold J cubicCorrection
    have h01 : Integrable (fun ω => q r 0 ω * a r 1 ω * a r 2 ω +
        a r 0 ω * q r 1 ω * a r 2 ω) P := h₀.add h₁
    rw [integral_add h01 h₂, integral_add h₀ h₁]
  have hJorder (s t : ℝ) :
      J ![s,t,t] = (∫ ω, Q f' s ω * (X g' t ω * X g' t ω) ∂P) +
        2 * ∫ ω, Q g' t ω * (X f' s ω * X g' t ω) ∂P := by
    rw [hJ]
    have h₀ : (∫ ω, q ![s,t,t] 0 ω * a ![s,t,t] 1 ω * a ![s,t,t] 2 ω ∂P) =
        ∫ ω, Q f' s ω * (X g' t ω * X g' t ω) ∂P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        simp [q, a, h, X, Q, heightLinearTest, correctionPairing, linearPairing, f', g']
        ring
    have h₁ : (∫ ω, a ![s,t,t] 0 ω * q ![s,t,t] 1 ω * a ![s,t,t] 2 ω ∂P) =
        ∫ ω, Q g' t ω * (X f' s ω * X g' t ω) ∂P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        simp [q, a, h, X, Q, heightLinearTest, correctionPairing, linearPairing, f', g']
        ring
    have h₂ : (∫ ω, a ![s,t,t] 0 ω * a ![s,t,t] 1 ω * q ![s,t,t] 2 ω ∂P) =
        ∫ ω, Q g' t ω * (X f' s ω * X g' t ω) ∂P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        simp [q, a, h, X, Q, heightLinearTest, correctionPairing, linearPairing, f', g']
        ring
    rw [h₀, h₁, h₂]
    ring
  change _ ≤ (2 * B) * (Real.sqrt v)^5
  have hJ₀ : J r = _ := hJorder t 0
  have hJ₁ : J r' = _ := hJorder 0 t
  rw [hJ₀, hJ₁] at herr
  rw [hO]
  rw [← mul_assoc] at herr
  convert herr using 3
  ring

/-- The order-(v²) approximation of the skew entry at a law ν on [0, ∞): the skew entry divided
by v² is within B√v of the ν-average of the single-time Fourier expression. -/
public theorem directionalSkew_rescaled_error_at (η : Mollifier) (ψ : MatrixBump)
    {d : ℝ} {l : ℝ≥0∞} (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      ∀ H : ℝ → Ω → Height, IsStationarySolution η d v ξ P H →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ᵐ t ∂ν, 0 ≤ t) →
      Integrable (spectralSkewAt η ψ d l) ν →
        |directionalSkew ν η ψ d v μ P ξ / v^2 - ∫ t, spectralSkewAt η ψ d l t ∂ν| ≤
          B * Real.sqrt v := by
  have hsingle (i : Fin 2) := skew_single_expansion η ψ hd hl hlt i
  choose B hB hE using hsingle
  let C := ∑ i : Fin 2, B i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hB i
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ v hv hv₁ μ hμ H hH ν _ hν hTI
  let V := fun i z => directionalHeightTest η ψ d l i z ^ 2
  let W := radialHeightTest ψ l
  let S := fun t => ∑ i : Fin 2,
    ∫ ω, V i (H 0 ω) * W (H t ω) - V i (H t ω) * W (H 0 ω) ∂P
  let T := spectralSkewAt η ψ d l
  obtain ⟨hSI, hS⟩ := skew_readout_at η ψ hd hv.le hl hlt hξ hμ hH hν
  let s := Real.sqrt v
  have hθ (t : ℝ) (ht : 0 ≤ t) : |S t - v^2 * T t| ≤ C * s^5 := by
    have hh i := hE i Ω P ξ hξ v hv hv₁ H hH t
    change |S t - v^2 * spectralSkewAt η ψ d l t| ≤ _
    rw [← skewCorrectionAt_eq_spectral η ψ hd hl hlt hξ ht]
    unfold S skewCorrectionAt
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold C
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hh i)
  have he : |(∫ t, (S t - v^2 * T t) ∂ν)| ≤ C * s^5 := by
    have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun t => S t - v^2 * T t)
      (hν.mono fun t ht => hθ t ht)
    simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using h
  rw [integral_sub hSI (hTI.const_mul _), integral_const_mul, ← hS] at he
  have hs₅ : s^5 = v^2 * s := by
    rw [show (5 : ℕ) = 2*2+1 by decide, pow_add, pow_mul, Real.sq_sqrt hv.le, pow_one]
  rw [hs₅] at he
  have hdiv : directionalSkew ν η ψ d v μ P ξ / v^2 - ∫ t, T t ∂ν =
      (directionalSkew ν η ψ d v μ P ξ - v^2 * ∫ t, T t ∂ν) / v^2 := by
    field_simp [hv.ne']
  rw [hdiv, abs_div, abs_of_pos (sq_pos_of_pos hv)]
  refine (div_le_div_of_nonneg_right he (sq_nonneg _)).trans_eq ?_
  change (C * (v^2 * s)) / v^2 = C * s
  field_simp [hv.ne']

end KPZ.Observation.DynamicProof
