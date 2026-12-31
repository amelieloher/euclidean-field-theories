module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 9.21: the moments of the effect of one interval

Source: the proof of Lemma 9.21: "By Lemma 9.20, `‖∂_j𝔉_t‖_p ≤ C(p) + 2‖V_j‖_p`.
Averaging the `p`-th powers gives the first bound."

The conditional expectation contracts `L^p` (Mathlib `eLpNorm_condExp_le_eLpNorm`), so `∂ = 1 - 𝔼`
has norm at most two. If `‖∂F - ∂V‖_p ≤ K`, then `‖∂F‖_p ≤ K + 2‖V‖_p`, and
`E|∂F|^p ≤ 2^p (|K|^p + 2^p E|V|^p)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Centring

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- The `p`-th moment is the `p`-th power of the `L^p` norm. -/
theorem integral_abs_rpow_eq {g : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p) (hg : MemLp g (ENNReal.ofReal p) P) :
    ∫ ω, |g ω| ^ p ∂P = (eLpNorm g (ENNReal.ofReal p) P).toReal ^ p := by
  have hp0 : 0 < p := by linarith
  have h := lpNorm_eq_integral_norm_rpow_toReal (μ := P) (f := g) (p := ENNReal.ofReal p)
    (by simpa using hp0) ENNReal.ofReal_ne_top hg.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp0.le] at h
  have hn : 0 ≤ ∫ ω, ‖g ω‖ ^ p ∂P := integral_nonneg fun ω => by positivity
  rw [← toReal_eLpNorm] at h
  rw [h, Real.rpow_inv_rpow hn hp0.ne']
  simp only [Real.norm_eq_abs]

private theorem add_rpow_le {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have hp0 : 0 < p := by linarith
  have h1 : x + y ≤ 2 * max x y := by
    have := le_max_left x y; have := le_max_right x y; linarith
  calc (x + y) ^ p ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (by positivity) h1 hp0.le
    _ = 2 ^ p * max x y ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left hx)
    _ ≤ 2 ^ p * (x ^ p + y ^ p) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total x y with h | h
      · rw [max_eq_right h]; have := Real.rpow_nonneg hx p; linarith
      · rw [max_eq_left h]; have := Real.rpow_nonneg hy p; linarith

/-- **The moment of `∂F` from that of `∂F - ∂V` and that of `V`.** For `𝓗 ≤ m0`, `F, V ∈ L^p`
and `‖(F - E[F | 𝓗]) - (V - E[V | 𝓗])‖_p ≤ K`:
`F - E[F | 𝓗] ∈ L^p` and `E|F - E[F | 𝓗]|^p ≤ 2^p (|K|^p + 2^p E|V|^p)`. -/
theorem effect_moment_le [IsProbabilityMeasure P] {𝓗 : MeasurableSpace Ω} {p : ℝ} (hp : 1 ≤ p)
    {F V : Ω → ℝ} {K : ℝ} (hF : MemLp F (ENNReal.ofReal p) P)
    (hV : MemLp V (ENNReal.ofReal p) P)
    (hK : eLpNorm ((F - P[F | 𝓗]) - (V - P[V | 𝓗])) (ENNReal.ofReal p) P ≤ ENNReal.ofReal K) :
    MemLp (F - P[F | 𝓗]) (ENNReal.ofReal p) P ∧
      ∫ ω, |(F - P[F | 𝓗]) ω| ^ p ∂P ≤ 2 ^ p * (|K| ^ p + 2 ^ p * ∫ ω, |V ω| ^ p ∂P) := by
  have hq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hDF : MemLp (F - P[F | 𝓗]) (ENNReal.ofReal p) P := hF.sub (hF.condExp hq)
  have hDV : MemLp (V - P[V | 𝓗]) (ENNReal.ofReal p) P := hV.sub (hV.condExp hq)
  refine ⟨hDF, ?_⟩
  have hDV' : eLpNorm (V - P[V | 𝓗]) (ENNReal.ofReal p) P ≤
      2 * eLpNorm V (ENNReal.ofReal p) P :=
    calc eLpNorm (V - P[V | 𝓗]) (ENNReal.ofReal p) P
        ≤ eLpNorm V (ENNReal.ofReal p) P + eLpNorm (P[V | 𝓗]) (ENNReal.ofReal p) P :=
          eLpNorm_sub_le hq
      _ ≤ eLpNorm V (ENNReal.ofReal p) P + eLpNorm V (ENNReal.ofReal p) P :=
          add_le_add le_rfl (eLpNorm_condExp_le_eLpNorm V hq)
      _ = 2 * eLpNorm V (ENNReal.ofReal p) P := by rw [two_mul]
  have hsplit : (F - P[F | 𝓗]) = ((F - P[F | 𝓗]) - (V - P[V | 𝓗])) + (V - P[V | 𝓗]) := by
    ext ω; simp
  have hb0 : 0 ≤ (eLpNorm V (ENNReal.ofReal p) P).toReal := ENNReal.toReal_nonneg
  have hVfin : eLpNorm V (ENNReal.ofReal p) P ≠ ⊤ := hV.eLpNorm_ne_top
  have hnorm : eLpNorm (F - P[F | 𝓗]) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (|K| + 2 * (eLpNorm V (ENNReal.ofReal p) P).toReal) := by
    calc eLpNorm (F - P[F | 𝓗]) (ENNReal.ofReal p) P
        = eLpNorm (((F - P[F | 𝓗]) - (V - P[V | 𝓗])) + (V - P[V | 𝓗])) (ENNReal.ofReal p) P := by
          rw [← hsplit]
      _ ≤ eLpNorm ((F - P[F | 𝓗]) - (V - P[V | 𝓗])) (ENNReal.ofReal p) P +
          eLpNorm (V - P[V | 𝓗]) (ENNReal.ofReal p) P :=
          eLpNorm_add_le hq
      _ ≤ ENNReal.ofReal |K| + 2 * eLpNorm V (ENNReal.ofReal p) P :=
          add_le_add (hK.trans (ENNReal.ofReal_le_ofReal (le_abs_self K))) hDV'
      _ = ENNReal.ofReal (|K| + 2 * (eLpNorm V (ENNReal.ofReal p) P).toReal) := by
          rw [ENNReal.ofReal_add (abs_nonneg K) (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal hVfin]
          simp
  have hreal : (eLpNorm (F - P[F | 𝓗]) (ENNReal.ofReal p) P).toReal ≤
      |K| + 2 * (eLpNorm V (ENNReal.ofReal p) P).toReal :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hnorm
  rw [integral_abs_rpow_eq hp hDF]
  calc (eLpNorm (F - P[F | 𝓗]) (ENNReal.ofReal p) P).toReal ^ p
      ≤ (|K| + 2 * (eLpNorm V (ENNReal.ofReal p) P).toReal) ^ p :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (by linarith)
    _ ≤ 2 ^ p * (|K| ^ p + (2 * (eLpNorm V (ENNReal.ofReal p) P).toReal) ^ p) :=
        add_rpow_le (abs_nonneg K) (by positivity) hp
    _ = 2 ^ p * (|K| ^ p + 2 ^ p * ∫ ω, |V ω| ^ p ∂P) := by
        rw [Real.mul_rpow (by norm_num) hb0, integral_abs_rpow_eq hp hV]

end KPZ.Centring
