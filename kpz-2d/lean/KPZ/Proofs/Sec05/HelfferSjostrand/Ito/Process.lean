module

public import KPZ.Statements.Foundations.ItoMean
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Drift
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Moments
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Moment bounds for the increments used in (2.4)
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations.ItoMean

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {m : ℕ} {T : ℝ}
local notation "V" => Fin m → ℝ
variable {X D : ℝ → Ω → Fin m → ℝ} {S : Fin m → Fin m → ℝ}

/-- For each positive natural `p`, the moment hypotheses give a common finite bound on the
`L^p` norms of `X_t` and `D_t` for `t ∈ [0, T]`. -/
public theorem uniform_lp (p : ℕ) (hp : p ≠ 0)
    (hX : ∀ t ∈ Icc 0 T, Measurable (X t))
    (hD : Measurable (Function.uncurry D))
    (hm : ∃ C : ℝ, ∀ t ∈ Icc 0 T, (∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal C ∧
      (∫⁻ ω, ‖D t ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal C) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ t ∈ Icc 0 T,
      eLpNorm (X t) p P ≤ B ∧ eLpNorm (D t) p P ≤ B := by
  obtain ⟨C, hC⟩ := hm
  let B := max 1 (ENNReal.ofReal C)
  have hB : B < ∞ := max_lt_iff.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩
  have hh : ENNReal.ofReal C ≤ B ^ p :=
    le_trans (le_max_right _ _) (le_self_pow₀ (le_max_left _ _) hp)
  refine ⟨B, hB, fun t ht => ⟨?_, ?_⟩⟩
  · exact moment_to_lp (hX t ht).aestronglyMeasurable hp ((hC t ht).1.trans hh)
  · exact moment_to_lp (hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      hp ((hC t ht).2.trans hh)

/-- The time integral agrees almost surely with the coordinate time integrals. -/
public theorem drift_coordinates {s t : ℝ}
    (hi : ∀ᵐ ω ∂P, IntervalIntegrable (fun q => D q ω) volume s t) (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ∀ i, (∫ q in s..t, D q ω) i = ∫ q in s..t, D q ω i := by
  filter_upwards [hi] with ω hω i
  simp only [intervalIntegral.integral_of_le hst]
  exact ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).integral_comp_comm hω.1).symm

/-- For fixed endpoints the decomposition determines the noise up to almost-sure equality. -/
private theorem noise_unique {s t : ℝ} {G H : Ω → V}
    (hG : ∀ᵐ ω ∂P, ∀ i, X t ω i = X s ω i + G ω i + ∫ q in s..t, D q ω i)
    (hH : ∀ᵐ ω ∂P, ∀ i, X t ω i = X s ω i + H ω i + ∫ q in s..t, D q ω i) :
    G =ᵐ[P] H := by
  filter_upwards [hG, hH] with ω hg hh
  funext i
  linarith [hg i, hh i]

variable [IsProbabilityMeasure P]

/-- For each interval `[s,t]`, one centered noise increment satisfies all the `L^p` bounds
with time factor `√(t - s)`. -/
public theorem noise_moments
    (hn : ∀ p : ℕ, ∃ C : ℝ, ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T → ∃ G : Ω → V,
      Measurable G ∧ IndepFun G (X s) P ∧ (∀ i, ∫ ω, G ω i ∂P = 0) ∧
      (∀ i j, ∫ ω, G ω i * G ω j ∂P = (t - s) * S i j) ∧
      (∫⁻ ω, ‖G ω‖ₑ ^ (2 * p) ∂P) ≤ ENNReal.ofReal (C * (t - s) ^ p) ∧
      ∀ᵐ ω ∂P, ∀ i, X t ω i = X s ω i + G ω i + ∫ q in s..t, D q ω i) :
    ∃ (G : ℝ → ℝ → Ω → V) (B : ℕ → ℝ≥0∞), (∀ p, B p < ∞) ∧
      ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
        Measurable (G s t) ∧ IndepFun (G s t) (X s) P ∧
        (∀ i, ∫ ω, G s t ω i ∂P = 0) ∧
        (∀ i j, ∫ ω, G s t ω i * G s t ω j ∂P = (t - s) * S i j) ∧
        (∀ p : ℕ, p ≠ 0 →
          eLpNorm (G s t) p P ≤ B p * ENNReal.ofReal (Real.sqrt (t - s))) ∧
        ∀ᵐ ω ∂P, ∀ i, X t ω i = X s ω i + G s t ω i + ∫ q in s..t, D q ω i := by
  classical
  choose C H hm hi hz hc hp he using hn
  let G (s t : ℝ) : Ω → V :=
    if h : 0 ≤ s ∧ s < t ∧ t ≤ T then H 1 s t h.1 h.2.1 h.2.2 else 0
  let B (p : ℕ) := max 1 (ENNReal.ofReal (C p))
  refine ⟨G, B, fun p => max_lt_iff.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩, ?_⟩
  intro s t hs hst ht
  have hg : G s t = H 1 s t hs hst ht := dite_eq_left ⟨hs, hst, ht⟩
  rw [hg]
  refine ⟨hm 1 s t hs hst ht, hi 1 s t hs hst ht, hz 1 s t hs hst ht,
    hc 1 s t hs hst ht, ?_, he 1 s t hs hst ht⟩
  intro p hp₀
  have hle : (p : ℝ≥0∞) ≤ ((2 * p : ℕ) : ℝ≥0∞) := by exact_mod_cast (show p ≤ 2*p by omega)
  refine (eLpNorm_le_eLpNorm_of_exponent_le hle).trans (moment_to_lp (hm ..).aestronglyMeasurable
    (Nat.mul_ne_zero (by decide) hp₀) ?_)
  have hae := noise_unique (he 1 s t hs hst ht) (he p s t hs hst ht)
  rw [lintegral_congr_ae (hae.mono fun ω h => by rw [h])]
  refine (hp p s t hs hst ht).trans ?_
  have hdt : 0 ≤ t - s := sub_nonneg.mpr hst.le
  have hsqrt : Real.sqrt (t - s) ^ (2*p) = (t-s)^p := by
    rw [pow_mul, Real.sq_sqrt hdt]
  rw [ENNReal.ofReal_mul' (by positivity : 0 ≤ (t - s)^p), ENNReal.ofReal_pow hdt,
    mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), hsqrt, ENNReal.ofReal_pow hdt]
  gcongr
  exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _)
    (Nat.mul_ne_zero (by decide) hp₀))

end KPZ.Foundations.ItoMean
