module

public import KPZ.Statements.Sec09a.Lower
public import KPZ.Statements.Sec09b.Tilt
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec09b.Centring.Energy
import KPZ.Proofs.Sec09b.Centring.Growth
import KPZ.Proofs.Sec09b.Centring.Moments

/-!
# Lemma 9.21: the effect of one interval

The proof is the paper's:

* "By Lemma 9.20, `‖∂_j𝔉_t‖_p ≤ C(p) + 2‖V_j‖_p`. Averaging the `p`-th powers gives the first
  bound since `A(s) ≥ 1`";
* the second bound follows with `p = 2` and Efron–Stein, as `𝔉_t` is square integrable by
  Lemma 8.6 and the noises on the intervals are independent (from `Foundations.EfronStein`);
* "Consequently `A(T) ≤ C (T/S)^{1/2} A(S)`": Proposition 9.17 (`SizeGrows`) and Lemma 8.6
  (`RoughBounds`).

The hypotheses are Lemma 9.20 (`IntervalTilt`) and Proposition 9.17 (`SizeGrows`).
The Efron–Stein inequality is the theorem `KPZ.Foundations.efronStein`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 9.21** from Lemma 9.20 and Proposition 9.17. -/
theorem intervalEffectBound_of (h1 : IntervalTilt.Stmt) (h2 : SizeGrows.Stmt) :
    IntervalEffectBound.Stmt := by
  intro η C₀ hC₀
  obtain ⟨_, _, _, Cpt, hT⟩ := h1 η C₀ hC₀
  obtain ⟨δ, c2, _, hδ, _, hc2, _, hS⟩ := h2 η C₀ hC₀
  obtain ⟨_, Cpr, _, hCpr, hR⟩ := roughBounds η C₀ hC₀
  let Cm : ℝ → ℝ := fun p => 2 ^ p * |Cpt p| ^ p + 2 ^ p * 2 ^ p * |Cpt p|
  have hCm0 : ∀ p, 0 ≤ Cm p := fun p => by positivity
  refine ⟨max (Cm 2) (max (c2⁻¹ * (1 + Real.sqrt (Cm 2)) * Real.sqrt 2) (2 * (1 + Cpr 2))), Cm, ?_⟩
  intro Ω _ P _ ξ hξ d v hw
  have hξw := hξ.toIsWhiteNoise
  have hd : 0 < d := hw.d_pos
  have hv : 0 ≤ v := hw.v_pos.le
  have hdl : ENNReal.ofReal d ≤ ⊤ := le_top
  have hA1 : ∀ r, 1 ≤ twoEndedGrowthSize η d v P ξ r := fun r => by
    unfold twoEndedGrowthSize; linarith [Real.sqrt_nonneg (variance (twoEndedHeight η d v ξ 0 r 0 0) P)]
  -- the moments of the effect of each interval
  have hmom : ∀ s : ℝ, 4 ≤ s → ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, 1 ≤ p →
      (∀ j < n, MemLp (slabEffect P ξ (j * s) ((j + 1) * s) (twoEndedHeight η d v ξ 0 (n * s) 0 0))
        (ENNReal.ofReal p) P) ∧
      (∑ j ∈ Finset.range n, ∫ ω, |slabEffect P ξ (j * s) ((j + 1) * s)
        (twoEndedHeight η d v ξ 0 (n * s) 0 0) ω| ^ p ∂P) ≤
        n * (Cm p * twoEndedGrowthSize η d v P ξ s ^ p) := by
    intro s hs n hn p hp
    have hs0 : 0 < s := by linarith
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hst : (0 : ℝ) + 2 ≤ n * s := by nlinarith
    obtain ⟨hpall, -⟩ := hT Ω P ξ hξ d v hw s hs n hn
    obtain ⟨hK', hVmem', hVsum'⟩ := hpall p hp
    have hF : MemLp (twoEndedHeight η d v ξ 0 (n * s) 0 0) (ENNReal.ofReal p) P :=
      KPZ.Foundations.twoEndedIntegrable η d v ⊤ hd hv hdl Ω P ξ hξw 0 (n * s) hst 0 0 _
        ENNReal.ofReal_ne_top
    have hj : ∀ j < n, MemLp (slabEffect P ξ (j * s) ((j + 1) * s)
        (twoEndedHeight η d v ξ 0 (n * s) 0 0)) (ENNReal.ofReal p) P ∧
        ∫ ω, |slabEffect P ξ (j * s) ((j + 1) * s) (twoEndedHeight η d v ξ 0 (n * s) 0 0) ω| ^ p
          ∂P ≤ 2 ^ p * (|Cpt p| ^ p + 2 ^ p *
            ∫ ω, |intervalTilt η d v ξ (velocity η d v P ξ) (n * s) (j * s) ((j + 1) * s) ω| ^ p
              ∂P) := fun j hjn =>
      Centring.effect_moment_le (𝓗 := offSlabSigma ξ (j * s) ((j + 1) * s)) hp hF (hVmem' j hjn)
        (hK' j hjn)
    refine ⟨fun j hjn => (hj j hjn).1, ?_⟩
    have hAp : 1 ≤ twoEndedGrowthSize η d v P ξ s ^ p := Real.one_le_rpow (hA1 s) (by linarith)
    have hAp0 : 0 ≤ twoEndedGrowthSize η d v P ξ s ^ p := by linarith
    have hn0 : (0 : ℝ) ≤ n := by linarith
    have hCt : Cpt p * twoEndedGrowthSize η d v P ξ s ^ p ≤
        |Cpt p| * twoEndedGrowthSize η d v P ξ s ^ p :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hAp0
    calc _ ≤ ∑ j ∈ Finset.range n, 2 ^ p * (|Cpt p| ^ p + 2 ^ p *
            ∫ ω, |intervalTilt η d v ξ (velocity η d v P ξ) (n * s) (j * s) ((j + 1) * s) ω| ^ p
              ∂P) :=
          Finset.sum_le_sum fun j hjn => (hj j (Finset.mem_range.1 hjn)).2
      _ = n * (2 ^ p * |Cpt p| ^ p) + 2 ^ p * 2 ^ p * ∑ j ∈ Finset.range n,
            ∫ ω, |intervalTilt η d v ξ (velocity η d v P ξ) (n * s) (j * s) ((j + 1) * s) ω| ^ p
              ∂P := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ n * (2 ^ p * |Cpt p| ^ p * twoEndedGrowthSize η d v P ξ s ^ p) + 2 ^ p * 2 ^ p *
            (n * (|Cpt p| * twoEndedGrowthSize η d v P ξ s ^ p)) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hAp) hn0)
            (mul_le_mul_of_nonneg_left (hVsum'.trans (mul_le_mul_of_nonneg_left hCt hn0))
              (by positivity))
      _ = n * (Cm p * twoEndedGrowthSize η d v P ξ s ^ p) := by
          simp only [Cm]; ring
  -- the energy of the partition
  have hE : ∀ s : ℝ, 4 ≤ s → ∀ n : ℕ, 1 ≤ n →
      partitionEnergy P ξ (twoEndedHeight η d v ξ 0 (n * s) 0 0) s n ≤
        Cm 2 * n * twoEndedGrowthSize η d v P ξ s ^ 2 := by
    intro s hs n hn
    have h := (hmom s hs n hn 2 (by norm_num)).2
    simp only [Real.rpow_two, sq_abs] at h
    unfold partitionEnergy
    linarith
  -- the rough bound
  have hrough : ∀ T : ℝ, 2 ≤ T →
      twoEndedGrowthSize η d v P ξ T ≤ 1 + Cpr 2 * Real.sqrt T := by
    intro T hT
    have hF2 : MemLp (twoEndedHeight η d v ξ 0 T 0 0) (ENNReal.ofReal 2) P :=
      KPZ.Foundations.twoEndedIntegrable η d v ⊤ hd hv hdl Ω P ξ hξw 0 T (by linarith) 0 0 _
        ENNReal.ofReal_ne_top
    have hRb := (hR d v hw.toWindow ⊤ le_top hdl Ω P ξ hξ 0 T (by linarith) 0 0).2.2 2
      (by norm_num)
    have hg : MemLp (fun ω => twoEndedHeight η d v ξ 0 T 0 0 ω -
        ∫ ω', twoEndedHeight η d v ξ 0 T 0 0 ω' ∂P) (ENNReal.ofReal 2) P :=
      hF2.sub (memLp_const _)
    have hvar : variance (twoEndedHeight η d v ξ 0 T 0 0) P =
        (eLpNorm (fun ω => twoEndedHeight η d v ξ 0 T 0 0 ω -
          ∫ ω', twoEndedHeight η d v ξ 0 T 0 0 ω' ∂P) (ENNReal.ofReal 2) P).toReal ^ 2 := by
      rw [variance_eq_integral hF2.aestronglyMeasurable.aemeasurable]
      have := Centring.integral_abs_rpow_eq (P := P) (by norm_num : (1 : ℝ) ≤ 2) hg
      simp only [Real.rpow_two, sq_abs] at this
      simpa using this
    have hle := ENNReal.toReal_le_of_le_ofReal (by have := hCpr 2; positivity) hRb
    unfold twoEndedGrowthSize
    rw [hvar, Real.sqrt_sq ENNReal.toReal_nonneg, sub_zero] at *
    linarith
  -- Proposition 9.17
  have hlow : ∀ T T' : ℝ, 2 ≤ T → T ≤ T' →
      c2 * twoEndedGrowthSize η d v P ξ T ≤ twoEndedGrowthSize η d v P ξ T' := by
    intro T T' hT hTT'
    have h := (hS Ω P ξ hξ d v hw T T' hT hTT').1
    have hT0 : 0 < T := by linarith
    have hAT : 0 < twoEndedGrowthSize η d v P ξ T := by linarith [hA1 T]
    have h1 : 1 ≤ (T' / T) ^ δ :=
      Real.one_le_rpow ((one_le_div hT0).2 hTT') hδ.le
    have h2 := (le_div_iff₀ hAT).1 h
    have h3 : c2 * 1 * twoEndedGrowthSize η d v P ξ T ≤
        c2 * (T' / T) ^ δ * twoEndedGrowthSize η d v P ξ T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc2.le) hAT.le
    linarith
  have hen : ∀ (s : ℝ) (n : ℕ), 4 ≤ s → 1 ≤ n →
      twoEndedGrowthSize η d v P ξ (n * s) ≤
        1 + Real.sqrt (Cm 2 * n * twoEndedGrowthSize η d v P ξ s ^ 2) := by
    intro s n hs hn
    have hv' := (Centring.variance_height_le_partitionEnergy (η := η) hd hv hξ hs hn).trans (hE s hs n hn)
    unfold twoEndedGrowthSize at *
    linarith [Real.sqrt_le_sqrt hv']
  have hgrow := Centring.growth_ratio_bound (A := twoEndedGrowthSize η d v P ξ) hc2 (hCm0 2)
    (hCpr 2).le hA1 hlow hen hrough
  refine ⟨fun s hs n hn => ⟨fun p hp => hmom s hs n hn p hp,
    Centring.variance_height_le_partitionEnergy hd hv hξ hs hn, ?_⟩, fun S T hS' hST => ?_⟩
  · refine (hE s hs n hn).trans ?_
    have hC : Cm 2 ≤ max (Cm 2) (max (c2⁻¹ * (1 + Real.sqrt (Cm 2)) * Real.sqrt 2)
        (2 * (1 + Cpr 2))) := le_max_left _ _
    have hn0 : (0 : ℝ) ≤ n := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hn0) (sq_nonneg _)
  · refine (hgrow S T hS' hST).trans ?_
    have hS0 : 0 < S := by linarith
    have hr : 0 ≤ (T / S) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (div_nonneg (by linarith) hS0.le) _
    have hmax := le_max_right (Cm 2) (max (c2⁻¹ * (1 + Real.sqrt (Cm 2)) * Real.sqrt 2)
        (2 * (1 + Cpr 2)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax hr) (by linarith [hA1 S])

end KPZ
