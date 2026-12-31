module

public import YMFlow.M2.Proofs.ThirdGauge.Tele
public import YMFlow.Lib.Gaussian.Gaussian02

/-!
# x.thirdgauge: the expectations of the `Ξ`-terms (10:283)

"Each term of the sum over `k` is at most `C^{3j} sup_f E[‖Ξ_k(X_k)‖_{f,0}]`. By Lemma l.thirdstep(i) and
(e.growth) the expectation is of order `u + 1/2`: on the event in (e.growth) we use the bound `Cβ_k^C`, and
on its complement the second claim of the lemma."
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The pairing of a form with columns `a` in basis directions is at most `W₁W₂ Σ_g |a_0(g)| ‖d‖_{g,D}`. -/
theorem enorm_pair_le (d : (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ) (a : Fin 3 → Link ℤ → ℝ)
    {W1 W2 : ℝ≥0∞} (hw1 : ∀ f, ENNReal.ofReal |a 1 f| ≤ W1) (hw2 : ∀ f, ENNReal.ofReal |a 2 f| ≤ W2)
    (as : Fin 3 → LieIdx N) {D : ℝ} (hD : 0 ≤ D) :
    ‖∑' gs : Fin 3 → Link ℤ, (∏ s, a s (gs s)) * d gs (Lib.Gaussian.bas as)‖ₑ ≤
      W1 * W2 * ∑' g, ENNReal.ofReal |a 0 g| * coefRowNorm (l' := 2) d g D := by
  refine enorm_tsum_le_tsum_enorm.trans ?_
  have h1 : ∀ gs : Fin 3 → Link ℤ, ‖(∏ s, a s (gs s)) * d gs (Lib.Gaussian.bas as)‖ₑ ≤
      (∏ s, ENNReal.ofReal |a s (gs s)|) * coordDerivMax (fun Xs => d gs Xs) := fun gs => by
    rw [enorm_mul, enorm_prod_real]
    exact mul_le_mul_right (Lib.Gaussian.le_coordDerivMax (fun Xs => d gs Xs) as) _
  refine (ENNReal.tsum_le_tsum h1).trans ((tsum_weighted_le (fun s f => ENNReal.ofReal |a s f|)
    hw1 hw2 _).trans (mul_le_mul_right (ENNReal.tsum_le_tsum fun g => mul_le_mul_right ?_ _) _))
  unfold coefRowNorm
  refine ENNReal.tsum_le_tsum fun es => ?_
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + (tupleDiam (Fin.cons g es : Fin 3 → Link ℤ) : ℝ)) ^ D) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) hD)
  calc coordDerivMax (fun Xs => d (Fin.cons g es) Xs) = 1 * coordDerivMax (fun Xs => d (Fin.cons g es) Xs) :=
        (one_mul _).symm
    _ ≤ _ := mul_le_mul_left h2 _

/-- **The expectation of a pairing of `Ξ`** with good and bad events per link: on the good event at `g`
the row norm at `g` is at most `c₁`, always at most `c₂`, and the bad events have probability `≤ pb`. -/
theorem lintegral_pair_le {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    (d : Ω₀ → (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ) (a : Fin 3 → Link ℤ → ℝ)
    {W0 W1 W2 : ℝ≥0∞} (hw0 : ∑' f, ENNReal.ofReal |a 0 f| ≤ W0)
    (hw1 : ∀ f, ENNReal.ofReal |a 1 f| ≤ W1) (hw2 : ∀ f, ENNReal.ofReal |a 2 f| ≤ W2)
    (as : Fin 3 → LieIdx N) {D : ℝ} (hD : 0 ≤ D) {c1 c2 pb : ℝ≥0∞} (bad : Link ℤ → Set Ω₀)
    (hbad : ∀ g, MeasurableSet (bad g)) (hpb : ∀ g, P (bad g) ≤ pb)
    (hgood : ∀ᵐ ω ∂P, ∀ g, ω ∉ bad g → coefRowNorm (l' := 2) (d ω) g D ≤ c1)
    (hall : ∀ᵐ ω ∂P, ∀ g, coefRowNorm (l' := 2) (d ω) g D ≤ c2) :
    ∫⁻ ω, ‖∑' gs : Fin 3 → Link ℤ, (∏ s, a s (gs s)) * d ω gs (Lib.Gaussian.bas as)‖ₑ ∂P ≤
      W1 * W2 * (W0 * (c1 + c2 * pb)) := by
  have hpt : ∀ᵐ ω ∂P, ‖∑' gs : Fin 3 → Link ℤ, (∏ s, a s (gs s)) * d ω gs (Lib.Gaussian.bas as)‖ₑ ≤
      W1 * W2 * ∑' g, ENNReal.ofReal |a 0 g| * (c1 + (bad g).indicator (fun _ => c2) ω) := by
    filter_upwards [hgood, hall] with ω hg ha
    refine (enorm_pair_le (d ω) a hw1 hw2 as hD).trans (mul_le_mul_right (ENNReal.tsum_le_tsum
      fun g => mul_le_mul_right ?_ _) _)
    by_cases hb : ω ∈ bad g
    · rw [Set.indicator_of_mem hb]; exact (ha g).trans le_add_self
    · exact (hg g hb).trans le_self_add
  have hmi : ∀ g, Measurable fun ω => c1 + (bad g).indicator (fun _ => c2) ω := fun g =>
    Measurable.const_add (measurable_const.indicator (hbad g)) c1
  have hmg : ∀ g, Measurable fun ω => ENNReal.ofReal |a 0 g| * (c1 + (bad g).indicator (fun _ => c2) ω) :=
    fun g => (hmi g).const_mul _
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul _ (Measurable.tsum hmg)]
  refine mul_le_mul_right ?_ _
  rw [lintegral_tsum fun g => (hmg g).aemeasurable]
  calc ∑' g, ∫⁻ ω, ENNReal.ofReal |a 0 g| * (c1 + (bad g).indicator (fun _ => c2) ω) ∂P
      ≤ ∑' g, ENNReal.ofReal |a 0 g| * (c1 + c2 * pb) := ENNReal.tsum_le_tsum fun g => by
        rw [lintegral_const_mul _ (hmi g), lintegral_add_left measurable_const,
          lintegral_indicator_const (hbad g), lintegral_const, measure_univ, mul_one]
        exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (hpb g) _)) _
    _ = (∑' g, ENNReal.ofReal |a 0 g|) * (c1 + c2 * pb) := ENNReal.tsum_mul_right
    _ ≤ W0 * (c1 + c2 * pb) := mul_le_mul_left hw0 _

end YMFlow.M2.Proofs.ThirdGauge
