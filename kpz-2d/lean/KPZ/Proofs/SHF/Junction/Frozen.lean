module

public import KPZ.Statements.Window
public import KPZ.Proofs.Sec08.RemovalRatio.Tilted
public import KPZ.Proofs.Sec08.RemovalRatio.PairTest
public import KPZ.Defs.Products
import KPZ.Proofs.SHF.Junction.PairBound
import KPZ.Proofs.Sec08.RemovalRatio.FrozenMoments
import KPZ.Proofs.Sec08.RemovalRatio.Annealed
import KPZ.Proofs.Sec08.RemovalRatio.PairDoubling
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Theorem 3.1 of the SHF paper: the fine bound for a frozen law of the path

The second bound of (e.junction.fine) given `F_{J₀}`
(`paper-shf/sections/03-junction.tex`, Section 3.3): for a fixed law `μ` of the path whose piece on
`J₀ = [s, s + 2h]` is a mixture of bridges (the law `𝐏^{I∖J₀}` given `F_{J₀}`) and the fresh
weight `W` of the noise during an active set `A ⊆ J₀`, the mass `Q = ∫ W dμ` satisfies
`E[(Q - 1)²] = E[Q²] - 1 ≤ ∬ (exp ∫_A w(X - X') - 1) dμ dμ ≤ C Λ / (1 + log(1/h))` ((e.second) and
Cases 1 and 2).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

open Removal

private theorem measurable_sub_path'' : Measurable (fun p : Path × Path => p.1 - p.2) :=
  ContinuousMap.measurable_iff_eval.2 fun u =>
    ((ContinuousMap.measurable_eval u).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval u).comp measurable_snd)

/-- Replace a measurable active subset of `[s, s+2h]` by the two halves (as in the proof of
`ratio_frozen_middle`). -/
private theorem active_two_halves {w : Plane → ℝ} (hw : Continuous w)
    {K : ℝ} (hw0 : ∀ x, 0 ≤ w x) (hwK : ∀ x, w x ≤ K)
    {A : Set ℝ} {s h : ℝ} (hh : 0 < h) (hA : A ⊆ Set.Icc s (s + 2 * h)) (X : Path) :
    ENNReal.ofReal (Real.exp (∫ t in A, w (X t))) ≤
      interaction w s (s + h) X * interaction w (s + h) (s + 2 * h) X := by
  let S := Set.Ioc s (s + h) ∪ Set.Ioc (s + h) (s + 2 * h)
  have hS : S =ᵐ[(volume : Measure ℝ)] Set.Icc s (s + h) ∪ Set.Icc (s + h) (s + 2 * h) :=
    Ioc_ae_eq_Icc.union Ioc_ae_eq_Icc
  have hA2 : A ⊆ Set.Icc s (s + h) ∪ Set.Icc (s + h) (s + 2 * h) := by
    intro t ht
    obtain ⟨ha, hb⟩ := hA ht
    by_cases hs : t ≤ s + h
    · exact Or.inl ⟨ha, hs⟩
    · exact Or.inr ⟨(le_of_not_ge hs), hb⟩
  have hA' : A ∩ S =ᵐ[(volume : Measure ℝ)] A := by
    refine (EventuallyEqSet.inter EventuallyEq.rfl hS).trans ?_
    rw [Set.inter_eq_left.2 hA2]
  rw [← setIntegral_congr_set hA']
  exact ratio_interaction_two_bands hw hw0 hwK (by linarith) le_rfl (by linarith)
    Set.inter_subset_right X

/-- `E[(Q-1)²] = E[Q²] - 1` in `[0, ∞]`, for `E[Q] = 1`. -/
public theorem lintegral_sub_one_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Ω → ℝ≥0∞} (hQ : Measurable Q) (h1 : (∫⁻ ω, Q ω ∂P) = 1)
    {Z : ℝ≥0∞}
    (h2 : (∫⁻ ω, Q ω ^ 2 ∂P) ≤ 1 + Z) :
    (∫⁻ ω, ENNReal.ofReal (((Q ω).toReal - 1) ^ 2) ∂P) ≤ Z := by
  have hfin : ∀ᵐ ω ∂P, Q ω < ⊤ := ae_lt_top hQ (by rw [h1]; exact ENNReal.one_ne_top)
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (((Q ω).toReal - 1) ^ 2) + 2 * Q ω = Q ω ^ 2 + 1 := by
    filter_upwards [hfin] with ω hω
    have hq := ENNReal.ofReal_toReal hω.ne
    set q := (Q ω).toReal
    have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
    rw [← hq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_pow hq0,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sq_nonneg _) zero_le_one]
    congr 1; ring
  have hm : Measurable (fun ω => ENNReal.ofReal (((Q ω).toReal - 1) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((ENNReal.measurable_toReal.comp hQ).sub_const _).pow_const _)
  have hsum : (∫⁻ ω, ENNReal.ofReal (((Q ω).toReal - 1) ^ 2) ∂P) + 2 =
      (∫⁻ ω, Q ω ^ 2 ∂P) + P Set.univ := by
    have e1 := lintegral_congr_ae hpt
    rw [lintegral_add_left hm, lintegral_const_mul _ hQ, h1, mul_one,
      lintegral_add_left (hQ.pow_const 2), lintegral_const, one_mul] at e1
    exact e1
  rw [measure_univ] at hsum
  refine ENNReal.le_of_add_le_add_right (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ?_
  rw [hsum]
  calc (∫⁻ ω, Q ω ^ 2 ∂P) + 1 ≤ 1 + Z + 1 := add_le_add_left h2 _
    _ = Z + 2 := by rw [add_comm 1 Z, add_assoc, one_add_one_eq_two]

/-- **The frozen pair bound.** For a frozen law `μ` of the path whose piece on `J₀ = [s, s + 2h]`
is a mixture of bridges and a fresh weight `W` of the noise during `A ⊆ J₀`:
`1 ≤ E[W(X) W(X')]` and `∬ E[W(X) W(X')] dμ dμ ≤ 1 + C Λ / (1 + log(1/h))`. -/
public theorem junction_frozen_pair (η : Mollifier) (V' : ℝ) (hV : 1 ≤ V') :
    ∃ K : ℝ, 0 < K ∧ ∀ {d v : ℝ}, Window V' d v → ∀ {l : ℝ≥0∞}, 8 ≤ l →
      ENNReal.ofReal d ≤ l → ∀ {s h : ℝ}, 0 < h → h ≤ 1 →
      ∀ (μ : Measure Path) [IsProbabilityMeasure μ],
      μ.map (Path.clamp s (s + 2 * h)) =
        tiltedBridgeKernel s h none ∘ₘ μ.map (fun X => (X s, X (s + 2 * h))) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsWhiteNoise l ξ P →
      ∀ {A : Set ℝ}, MeasurableSet A → volume A < ⊤ → A ⊆ Set.Icc s (s + 2 * h) →
      ∀ {W : Path × Ω → ℝ≥0∞}, Measurable W →
        (∀ X, (fun ω => W (X, ω)) =ᵐ[P]
          fun ω => ENNReal.ofReal (weight η d v ξ A X ω)) →
      (∀ p : Path × Path, 1 ≤ ∫⁻ ω, W (p.1, ω) * W (p.2, ω) ∂P) ∧
      (∫⁻ p, (∫⁻ ω, W (p.1, ω) * W (p.2, ω) ∂P) ∂(μ.prod μ)) ≤
        1 + ENNReal.ofReal (K / (1 + Real.log (1 / h))) *
          ∫⁻ p, pathProfilePair d l h s (s + 2 * h) p ∂(μ.prod μ) := by
  obtain ⟨K, hK, hpair⟩ := junction_pair_bound η V' hV
  refine ⟨K, hK, ?_⟩
  intro d v hw l hl hdl s h hh hh1 μ _ hμ Ω _ P _ ξ hξ A hA hAf hAs W hW hWfix
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hl0 : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le hl
  let w := periodize l (pairPotential η d v)
  have hwP := ratio_pairPotential_bounds η hd hv.le hl0 hdl
  have hwM : Measurable w := hwP.1.measurable
  -- `E[Q²] = ∬ exp ∫_A w(X - X')`
  set c := ENNReal.ofReal (K / (1 + Real.log (1 / h)))
  let E (p : Path × Path) := interaction w s (s + h) (p.1 - p.2) *
    interaction w (s + h) (s + 2 * h) (p.1 - p.2)
  have hE : Measurable E := ((measurable_interaction hwM s (s + h)).comp measurable_sub_path'').mul
    ((measurable_interaction hwM (s + h) (s + 2 * h)).comp measurable_sub_path'')
  have hFE (p : Path × Path) : (∫⁻ ω, W (p.1, ω) * W (p.2, ω) ∂P) ≤ E p := by
    have hp := ratio_freshPair hξ η hd hv.le hdl hA hAf hWfix p 1
    simp only [mul_one] at hp
    rw [hp]
    exact active_two_halves hwP.1 (fun z => (hwP.2 z).1) (fun z => (hwP.2 z).2) hh hAs (p.1 - p.2)
  have hF1 (p : Path × Path) : 1 ≤ ∫⁻ ω, W (p.1, ω) * W (p.2, ω) ∂P := by
    have hp := ratio_freshPair hξ η hd hv.le hdl hA hAf hWfix p 1
    simp only [mul_one] at hp
    rw [hp, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    exact setIntegral_nonneg hA fun u _ => (hwP.2 _).1
  -- the pair bound, integrated over the ends of `J₀`
  let G (q : (Plane × Plane) × (Plane × Plane)) := 1 + c * profilePair d l h q.1 q.2
  have htest (u u' : Plane × Plane) :
      (∫⁻ p, E p ∂((tiltedBridgeKernel s h none u).prod (tiltedBridgeKernel s h none u'))) ≤
        G (u, u') := by
    rcases u with ⟨x, y⟩
    rcases u' with ⟨x', y'⟩
    apply ratio_tilted_pair_bound hh none x x' y y' hE
    simp only [midpointInsertion, midpointNormalizer, one_mul]
    refine (hpair hw hl hdl hh hh1 x x' y y').trans (le_of_eq ?_)
    simp only [G, c, profilePair]
    have hL : 0 ≤ Real.log (1 / h) :=
      Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨hh, hh1⟩)
    rw [← ENNReal.ofReal_mul (div_nonneg hK.le (by linarith))]
    congr 2
    ring
  have hclamp (p : Path × Path) :
      E (Path.clamp s (s + 2 * h) p.1, Path.clamp s (s + 2 * h) p.2) = E p := by
    have he (a b : ℝ) (ha : s ≤ a) (hb : b ≤ s + 2 * h) (hab : a ≤ b) :
        interaction w a b (Path.clamp s (s + 2 * h) p.1 - Path.clamp s (s + 2 * h) p.2) =
          interaction w a b (p.1 - p.2) := by
      unfold interaction
      congr 2
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      exact congrArg w (congrArg₂ (· - ·)
        (Foundations.FeynmanKac.clamp_apply_of_mem p.1 (ha.trans hu.1) (hu.2.trans hb))
        (Foundations.FeynmanKac.clamp_apply_of_mem p.2 (ha.trans hu.1) (hu.2.trans hb)))
    have hh' : s + h ≤ s + 2 * h := by linarith
    have hh'' : s ≤ s + h := by linarith
    simp only [E, he _ _ le_rfl hh' hh'', he _ _ hh'' le_rfl hh']
  have hb := ratio_trimmed_pair_bound hh none μ hμ hE G htest
  simp_rw [hclamp] at hb
  have hG : (∫⁻ p : Path × Path, G ((p.1 s, p.1 (s + 2 * h)), (p.2 s, p.2 (s + 2 * h)))
      ∂(μ.prod μ)) = 1 + c * ∫⁻ p, pathProfilePair d l h s (s + 2 * h) p ∂(μ.prod μ) := by
    simp only [G]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
      ← lintegral_const_mul _ (measurable_pathProfilePair d l h s (s + 2 * h))]
    rfl
  rw [hG] at hb
  exact ⟨hF1, (lintegral_mono hFE).trans hb⟩

/-- **The fine bound for a frozen law of the path.** -/
public theorem junction_frozen (η : Mollifier) (V' : ℝ) (hV : 1 ≤ V') :
    ∃ K : ℝ, 0 < K ∧ ∀ {d v : ℝ}, Window V' d v → ∀ {l : ℝ≥0∞}, 8 ≤ l →
      ENNReal.ofReal d ≤ l → ∀ {s h : ℝ}, 0 < h → h ≤ 1 →
      ∀ (μ : Measure Path) [IsProbabilityMeasure μ],
      μ.map (Path.clamp s (s + 2 * h)) =
        tiltedBridgeKernel s h none ∘ₘ μ.map (fun X => (X s, X (s + 2 * h))) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsWhiteNoise l ξ P →
      ∀ {A : Set ℝ}, MeasurableSet A → volume A < ⊤ → A ⊆ Set.Icc s (s + 2 * h) →
      ∀ {W : Path × Ω → ℝ≥0∞}, Measurable W →
        (∀ X, (fun ω => W (X, ω)) =ᵐ[P]
          fun ω => ENNReal.ofReal (weight η d v ξ A X ω)) →
      (∫⁻ ω, ENNReal.ofReal (((∫⁻ X, W (X, ω) ∂μ).toReal - 1) ^ 2) ∂P) ≤
        ENNReal.ofReal (K / (1 + Real.log (1 / h))) *
          ∫⁻ p, pathProfilePair d l h s (s + 2 * h) p ∂(μ.prod μ) := by
  obtain ⟨K, hK, hpair⟩ := junction_frozen_pair η V' hV
  refine ⟨K, hK, ?_⟩
  intro d v hw l hl hdl s h hh hh1 μ _ hμ Ω _ P _ ξ hξ A hA hAf hAs W hW hWfix
  obtain ⟨-, hb⟩ := hpair hw hl hdl hh hh1 μ hμ hξ hA hAf hAs hW hWfix
  let Q (ω : Ω) := ∫⁻ X, W (X, ω) ∂μ
  have hQm : Measurable Q := hW.lintegral_prod_left'
  have hmean := ratio_freshMean hξ η hw.d_pos hw.v_pos.le hdl hA hAf hWfix
  have h1 : (∫⁻ ω, Q ω ∂P) = 1 := by
    rw [lintegral_lintegral_swap (f := fun (ω : Ω) (X : Path) => W (X, ω))
      (hW.comp measurable_swap).aemeasurable]
    simp only [hmean, lintegral_const, measure_univ, one_mul]
  have hWW : Measurable (fun q : Ω × (Path × Path) => W (q.2.1, q.1) * W (q.2.2, q.1)) :=
    (hW.comp (measurable_snd.fst.prodMk measurable_fst)).mul
      (hW.comp (measurable_snd.snd.prodMk measurable_fst))
  have h2 : (∫⁻ ω, Q ω ^ 2 ∂P) = ∫⁻ p, (∫⁻ ω, W (p.1, ω) * W (p.2, ω) ∂P) ∂(μ.prod μ) := by
    have hsq (ω : Ω) : Q ω ^ 2 = ∫⁻ p, W (p.1, ω) * W (p.2, ω) ∂(μ.prod μ) := by
      rw [sq, lintegral_prod_mul (f := fun X => W (X, ω)) (g := fun X => W (X, ω))
        (hW.comp (measurable_id.prodMk measurable_const)).aemeasurable
        (hW.comp (measurable_id.prodMk measurable_const)).aemeasurable]
    simp_rw [hsq]
    rw [lintegral_lintegral_swap hWW.aemeasurable]
  exact lintegral_sub_one_sq_le hQm h1 (h2.trans_le hb)

end KPZ.SHF
