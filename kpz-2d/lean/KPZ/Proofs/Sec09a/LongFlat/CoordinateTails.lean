module

public import KPZ.Statements.Sec08.Tails
public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sec09a.LongFlat.BridgeMatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sampled coordinate tails for the local tests

Normalize the free-bridge coordinates from Step 1 of
the proof of Lemma 9.13 and apply the affine bound of Lemma 8.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.LongFlat

private theorem normalizedBridgeCoordinate {T r s a b : ℝ} (i : Fin 2)
    (hmean : (∫ X, (a * X r i + b * X s i) ∂bridge 0 T 0 0) = 0)
    {V : ℝ} (hV : 0 < V)
    (hsq : (∫ X, (a * X r i + b * X s i) ^ 2 ∂bridge 0 T 0 0) = V) :
    let times : Fin 2 → ℝ := ![r, s]
    let coeff : Fin 2 → Plane :=
      ![EuclideanSpace.single i (a / Real.sqrt V), EuclideanSpace.single i (b / Real.sqrt V)]
    (∀ X : Path,
      (∑ k, ⟪coeff k, X (times k)⟫_ℝ) = (a * X r i + b * X s i) / Real.sqrt V) ∧
    (∫ X, (0 + ∑ k, ⟪coeff k, X (times k)⟫_ℝ) ∂bridge 0 T 0 0) = 0 ∧
    (∫ X, (0 + ∑ k, ⟪coeff k, X (times k)⟫_ℝ) ^ 2 ∂bridge 0 T 0 0) = 1 := by
  dsimp only
  have heq (X : Path) :
      (∑ k : Fin 2, ⟪(![EuclideanSpace.single i (a / Real.sqrt V),
        EuclideanSpace.single i (b / Real.sqrt V)] : Fin 2 → Plane) k,
        X ((![(r : ℝ), s] : Fin 2 → ℝ) k)⟫_ℝ) = (a * X r i + b * X s i) / Real.sqrt V := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      EuclideanSpace.inner_single_left, conj_trivial]
    ring
  refine ⟨heq, ?_, ?_⟩
  · simp_rw [zero_add, heq, integral_div, hmean, zero_div]
  · simp_rw [zero_add, heq, div_pow, integral_div, hsq]
    rw [Real.sq_sqrt hV.le, div_self hV.ne']

private theorem tailOfBridgeCoordinate
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Mollifier} {d v T C c : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hAff : ∀ (n : ℕ) (r : Fin n → ℝ) (a : Fin n → Plane) (c₀ : ℝ),
      (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ∂bridge 0 T 0 0) = 0 →
      (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ^ 2 ∂bridge 0 T 0 0) = 1 →
      ∀ z : ℝ, 0 ≤ z → heightSampledLaw η d v P ξ T
        {p | z * Real.sqrt (twoEndedGrowthSize η d v P ξ T) <
          |c₀ + ∑ k, ⟪a k, p.2 (r k)⟫_ℝ|} ≤ ENNReal.ofReal (C * Real.exp (-c * z ^ 2)))
    {r s : ℝ} (i : Fin 2) (a b : ℝ)
    (hmean : (∫ X, (a * X r i + b * X s i) ∂bridge 0 T 0 0) = 0)
    {V B : ℝ} (hV : 0 < V) (hVB : V ≤ B)
    (hsq : (∫ X, (a * X r i + b * X s i) ^ 2 ∂bridge 0 T 0 0) = V)
    {z : ℝ} (hz : 0 ≤ z) :
    heightSampledLaw η d v P ξ T
      {p | z * Real.sqrt (twoEndedGrowthSize η d v P ξ T) * Real.sqrt B <
        |a * p.2 r i + b * p.2 s i|} ≤ ENNReal.ofReal (C * Real.exp (-c * z ^ 2)) := by
  let times : Fin 2 → ℝ := ![r, s]
  let coeff : Fin 2 → Plane :=
    ![EuclideanSpace.single i (a / Real.sqrt V), EuclideanSpace.single i (b / Real.sqrt V)]
  obtain ⟨heq, hm, hv⟩ := normalizedBridgeCoordinate i hmean hV hsq
  refine (measure_mono ?_).trans (hAff 2 times coeff 0 hm hv z hz)
  intro p hp
  change z * Real.sqrt (twoEndedGrowthSize η d v P ξ T) * Real.sqrt B <
    |a * p.2 r i + b * p.2 s i| at hp
  change z * Real.sqrt (twoEndedGrowthSize η d v P ξ T) <
    |0 + ∑ k, ⟪coeff k, p.2 (times k)⟫_ℝ|
  rw [zero_add, heq p.2, abs_div, abs_of_nonneg (Real.sqrt_nonneg V)]
  apply (lt_div_iff₀ (Real.sqrt_pos.2 hV)).2
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVB)
    (mul_nonneg hz (Real.sqrt_nonneg _))).trans_lt hp

/-- Coordinatewise tails for the position and velocity in the match event. -/
theorem localTestCoordinateTails (h : SampledPathTails.Stmt) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (η : Mollifier) (d v : ℝ), 0 < d → 0 < v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ T j : ℝ, 1 ≤ j → 2 * j ≤ T → ∀ i : Fin 2, ∀ z : ℝ, 0 ≤ z →
    let Pstar := heightSampledLaw η d v P ξ T
    let A := twoEndedGrowthSize η d v P ξ T
    Pstar {p | z * Real.sqrt A * Real.sqrt (2 * j) <
        |(3 / 4 : ℝ) * p.2 (j + 1 / 4) i + (1 / 4 : ℝ) * p.2 (j + 3 / 4) i|} ≤
      ENNReal.ofReal (C * Real.exp (-c * z ^ 2)) ∧
    Pstar {p | z * Real.sqrt A * Real.sqrt 2 <
        |(-2 : ℝ) * p.2 (j + 1 / 4) i + 2 * p.2 (j + 3 / 4) i|} ≤
      ENNReal.ofReal (C * Real.exp (-c * z ^ 2)) := by
  obtain ⟨C, c, hC, hc, h⟩ := h
  refine ⟨C, c, hC, hc, ?_⟩
  intro η d v hd hv Ω _ P _ ξ hξ T j hj hT i z hz
  have hAff (n : ℕ) (r : Fin n → ℝ) (a : Fin n → Plane) (c₀ : ℝ)
      (hm : (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ∂bridge 0 T 0 0) = 0)
      (hs : (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ^ 2 ∂bridge 0 T 0 0) = 1)
      (z : ℝ) (hz : 0 ≤ z) :
      heightSampledLaw η d v P ξ T {p |
        z * Real.sqrt (twoEndedGrowthSize η d v P ξ T) < |c₀ + ∑ k, ⟪a k, p.2 (r k)⟫_ℝ|} ≤
        ENNReal.ofReal (C * Real.exp (-c * z ^ 2)) := by
    simpa only [zero_add, sub_zero, heightSampledLaw] using
      (h η d v ⊤ hd hv le_top Ω P ξ hξ 0 T (by linarith) 0 0).1 n r a c₀ hm hs z hz
  obtain ⟨hmP, hVpos, hVle⟩ := matchPositionMoments hj hT i
  obtain ⟨hmV, hWpos, hWle⟩ := matchVelocityMoments hj hT i
  constructor
  · exact tailOfBridgeCoordinate (P := P) (η := η) (ξ := ξ) (T := T) (C := C) (c := c)
      (r := j + 1 / 4) (s := j + 3 / 4) hAff i (3 / 4) (1 / 4) hmP hVpos hVle rfl hz
  · exact tailOfBridgeCoordinate (P := P) (η := η) (ξ := ξ) (T := T) (C := C) (c := c)
      (r := j + 1 / 4) (s := j + 3 / 4) hAff i (-2) 2 hmV hWpos hWle rfl hz

end KPZ.LongFlat
