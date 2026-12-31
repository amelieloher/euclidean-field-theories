module

public import KPZ.Statements.Sec09a.Information
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The entropy inequality (Donsker–Varadhan for probability measures)

Proves `KPZ.entropyInequality` (`KPZ.EntropyInequality.Stmt`, Section 9.1):
`E'[X] ≤ KL(P' ‖ P) + log E[e^X]` and `P'[E] log(1/P[E]) ≤ KL(P' ‖ P) + log 2`.

The Gibbs step is `integral_le_toReal_klDiv_add_log`, with Gibbs' inequality inlined
(`toReal_klDiv_of_measure_eq`). The integrability of the positive part is by truncation and
monotone convergence.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace KPZ.Foundations.Entropy

variable {α : Type*} [MeasurableSpace α]

/-- Gibbs variational inequality `∫ g dμ ≤ KL(μ ‖ ν) + log ∫ e^g dν`. -/
theorem integral_le_toReal_klDiv_add_log {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hkl : klDiv μ ν ≠ ⊤) {g : α → ℝ} (hgμ : Integrable g μ)
    (hgν : Integrable (fun x => Real.exp (g x)) ν) :
    ∫ x, g x ∂μ ≤ (klDiv μ ν).toReal + Real.log (∫ x, Real.exp (g x) ∂ν) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hkl
  have : IsProbabilityMeasure (ν.tilted g) := isProbabilityMeasure_tilted hgν
  have hμ : μ ≪ ν.tilted g := hac.trans (absolutelyContinuous_tilted hgν)
  have h0 : 0 ≤ ∫ x, llr μ (ν.tilted g) x ∂μ := by
    rw [← toReal_klDiv_of_measure_eq hμ (by simp)]
    exact ENNReal.toReal_nonneg
  rw [integral_llr_tilted_right hac hgμ hgν hint] at h0
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  linarith

theorem exp_max_le (x : ℝ) : Real.exp (max x 0) ≤ Real.exp x + 1 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, Real.exp_zero]; linarith [Real.exp_pos x]
  · rw [max_eq_left h]; linarith

/-- The positive part of `X` is `P'`-integrable when `e^X` is `P`-integrable and `KL(P' ‖ P) < ∞`. -/
theorem integrable_max_zero {P P' : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (hkl : klDiv P' P ≠ ⊤) {X : α → ℝ} (hX : Measurable X)
    (hexp : Integrable (fun ω => Real.exp (X ω)) P) :
    Integrable (fun ω => max (X ω) 0) P' := by
  set Y : α → ℝ := fun ω => max (X ω) 0 with hY
  have hYm : Measurable Y := hX.max measurable_const
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => le_max_right _ _
  have hYexp : ∀ ω, Real.exp (Y ω) ≤ Real.exp (X ω) + 1 := fun ω => exp_max_le (X ω)
  have hexpY : Integrable (fun ω => Real.exp (Y ω)) P :=
    (hexp.add (integrable_const 1)).mono' (Real.measurable_exp.comp hYm).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hYexp ω)
  set K : ℝ := (klDiv P' P).toReal + Real.log (∫ x, Real.exp (Y x) ∂P) with hK
  let g : ℕ → α → ℝ := fun n ω => min (Y ω) n
  have hgm : ∀ n, Measurable (g n) := fun n => hYm.min measurable_const
  have hg0 : ∀ n ω, 0 ≤ g n ω := fun n ω => le_min (hY0 ω) (Nat.cast_nonneg _)
  have hgY : ∀ n ω, g n ω ≤ Y ω := fun n ω => min_le_left _ _
  have hgint : ∀ n (ρ : Measure α) [IsFiniteMeasure ρ], Integrable (g n) ρ := fun n ρ _ =>
    (integrable_const (n : ℝ)).mono' (hgm n).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hg0 n ω)]; exact min_le_right _ _)
  have hgexp : ∀ n, Integrable (fun ω => Real.exp (g n ω)) P := fun n =>
    hexpY.mono' (Real.measurable_exp.comp (hgm n)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (hgY n ω))
  have key : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (g n ω) ∂P' ≤ ENNReal.ofReal K := by
    intro n
    have h := integral_le_toReal_klDiv_add_log hkl (hgint n P') (hgexp n)
    have hpos : 0 < ∫ x, Real.exp (g n x) ∂P := integral_exp_pos (hgexp n)
    have hle : ∫ x, Real.exp (g n x) ∂P ≤ ∫ x, Real.exp (Y x) ∂P :=
      integral_mono (hgexp n) hexpY fun ω => Real.exp_le_exp.2 (hgY n ω)
    have hlog := Real.log_le_log hpos hle
    rw [← ofReal_integral_eq_lintegral_ofReal (hgint n P') (ae_of_all _ (hg0 n))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsup : (fun ω => ENNReal.ofReal (Y ω)) = fun ω => ⨆ n : ℕ, ENNReal.ofReal (g n ω) := by
    funext ω
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (hgY n ω))
    obtain ⟨n, hn⟩ := exists_nat_ge (Y ω)
    refine le_trans ?_ (le_iSup _ n)
    simp only [g, min_eq_left hn, le_refl]
  have hmono : Monotone fun n : ℕ => fun ω => ENNReal.ofReal (g n ω) := fun m n hmn ω =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 hmn))
  have hint : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P' ≤ ENNReal.ofReal K := by
    rw [hsup]
    exact (lintegral_iSup (f := fun n ω => ENNReal.ofReal (g n ω))
      (fun n => ENNReal.measurable_ofReal.comp (hgm n)) hmono).trans_le (iSup_le key)
  refine ⟨hYm.aestronglyMeasurable, ?_⟩
  have : (fun ω => ‖Y ω‖ₑ) = fun ω => ENNReal.ofReal (Y ω) := by
    funext ω; exact Real.enorm_of_nonneg (hY0 ω)
  rw [HasFiniteIntegral, this]
  exact hint.trans_lt ENNReal.ofReal_lt_top

/-- `P'[E] log (1/P[E]) ≤ KL(P' ‖ P) + log 2`. -/
theorem real_mul_log_le {P P' : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (hkl : klDiv P' P ≠ ⊤) {E : Set α} (hE : MeasurableSet E)
    (hp : 0 < P.real E) :
    P'.real E * Real.log (1 / P.real E) ≤ (klDiv P' P).toReal + Real.log 2 := by
  set p := P.real E with hpdef
  set c := Real.log (1 / p) with hc
  have hp1 : p ≤ 1 := measureReal_le_one
  have hc0 : 0 ≤ c := Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  let g : α → ℝ := E.indicator fun _ => c
  have hgm : Measurable g := measurable_const.indicator hE
  have hgint : ∀ (ρ : Measure α) [IsFiniteMeasure ρ], Integrable g ρ := fun ρ _ =>
    (integrable_const c).mono' hgm.aestronglyMeasurable (ae_of_all _ fun ω => by
      by_cases h : ω ∈ E <;> simp [g, h, hc0, abs_of_nonneg hc0])
  have hexpg : Integrable (fun ω => Real.exp (g ω)) P :=
    (integrable_const (1 / p + 1)).mono' (Real.measurable_exp.comp hgm).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        by_cases h : ω ∈ E
        · simp only [g, Set.indicator_of_mem h, hc]
          rw [Real.exp_log (by positivity)]; linarith
        · simp only [g, Set.indicator_of_notMem h, Real.exp_zero]
          have : 0 ≤ 1 / p := by positivity
          linarith)
  have h := integral_le_toReal_klDiv_add_log hkl (hgint P') hexpg
  have h1 : ∫ x, g x ∂P' = P'.real E * c := by
    simp [g, integral_indicator hE, mul_comm]
  have h2 : ∫ x, Real.exp (g x) ∂P = 1 + p * (1 / p - 1) := by
    have : (fun x => Real.exp (g x)) = fun x => 1 + E.indicator (fun _ => 1 / p - 1) x := by
      funext x
      by_cases hx : x ∈ E
      · simp only [g, Set.indicator_of_mem hx, hc]
        rw [Real.exp_log (by positivity)]; ring
      · simp [g, hx]
    rw [this, integral_add (integrable_const 1) ((integrable_const _).indicator hE),
      integral_indicator hE]
    simp [hpdef]
  have h3 : 1 + p * (1 / p - 1) = 2 - p := by field_simp; ring
  have h4 : Real.log (2 - p) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith)
  rw [h1, h2, h3] at h
  linarith

end KPZ.Foundations.Entropy

namespace KPZ

/-- **Donsker–Varadhan inequality** (9.2) of Section 9.1. -/
theorem entropyInequality : EntropyInequality.Stmt := by
  intro Ω _ P P' _ _ hkl
  refine ⟨fun X hX hexp => ?_, fun E hE hp => Foundations.Entropy.real_mul_log_le hkl hE hp⟩
  have hint := Foundations.Entropy.integrable_max_zero hkl hX hexp
  have hexpY : Integrable (fun ω => Real.exp (max (X ω) 0)) P := by
    refine (hexp.add (integrable_const 1)).mono'
      (Real.measurable_exp.comp (hX.max measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Foundations.Entropy.exp_max_le (X ω)
  exact ⟨hint, Foundations.Entropy.integral_le_toReal_klDiv_add_log hkl hint hexpY,
    fun hX' => Foundations.Entropy.integral_le_toReal_klDiv_add_log hkl hX' hexp⟩

end KPZ
