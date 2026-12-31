module

public import KPZ.Proofs.Sec10.Boxes.Pieces
public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Sec10.Boxes.Lower
import KPZ.Proofs.Sec10.Boxes.Upper
import KPZ.Proofs.Sec10.Boxes.Point
import KPZ.Proofs.Sec10.Boxes.Scales
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The two-sided estimate on the finite integer grid of Lemma 10.2. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Boxes

/-- A two-sided absolute moment estimate on the enlarged origin grid. -/
public theorem grid_norm (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℝ, 1 ≤ p → ∃ E : ℝ, 0 < E ∧
    ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    ∀ t : ℝ, 2 ≤ t → K * growthRadius η d v P ξ t ≤ l.toReal →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ growthRadius η d v P ξ t + 4 →
      eLpNorm (fun ω => ⨆ i : (Fin 2 → Fin n) × (Fin 2 → Fin n),
        |twoEndedHeight η d v ξl 0 t (integerPoint n i.1) (integerPoint n i.2) ω -
            velocity η d v P ξ * t|)
          (ENNReal.ofReal p) Pl ≤ ENNReal.ofReal (E * twoEndedGrowthSize η d v P ξ t) := by
  obtain ⟨K₀, hK₀, hpoint⟩ := point_norm η Cw hw₁
  obtain ⟨K₁, hK₁, hlower⟩ := lower_grid_norm η Cw hw₁
  obtain ⟨_, D, _, hD, hscales⟩ := scale_bounds η Cw hw₁
  refine ⟨max K₀ K₁, hK₀.trans (le_max_left ..), fun p hp => ?_⟩
  obtain ⟨E₀, hE₀, hpointp⟩ := hpoint p hp
  obtain ⟨E₁, hE₁, hlowerp⟩ := hlower p hp
  obtain ⟨E₂, hE₂, hupper⟩ := upper_finite_norm η Cw (2*D) hw₁ (by linarith) hp
  let W := (16*D+4)^4 * E₀
  let H := 25*E₂ + (p+1) + 4*(Real.log (D+4) + D)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hlogD : 0 ≤ Real.log (D+4) := Real.log_nonneg (by linarith)
  have hW : 0 < W := by dsimp [W]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨W+H+E₁, by positivity, ?_⟩
  intro l hl hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw t ht hperiod n hn hnR
  classical
  let A := twoEndedGrowthSize η d v P ξ t
  let ρ := growthRadius η d v P ξ t
  let R := ρ+4
  let m := velocity η d v P ξ*t
  let e := ENNReal.ofReal p
  let ι := (Fin 2 → Fin n) × (Fin 2 → Fin n)
  let ends (i : ι) := (integerPoint n i.1, integerPoint n i.2)
  let F (i : ι) := twoEndedHeight η d v ξl 0 t (ends i).1 (ends i).2
  let M (ω : Ωl) := ⨆ i, |F i ω-m|
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have ht₀ : 0 < t := by linarith
  have hρ : 1 ≤ ρ := by
    apply Real.le_sqrt_of_sq_le
    have hh := mul_le_mul ht hA (by norm_num : (0 : ℝ) ≤ 1) ht₀.le
    nlinarith only [hh]
  have hR : 0 < R := by dsimp [R]; linarith
  have hK (K : ℝ) (hK : K ≤ max K₀ K₁) : K * ρ ≤ l.toReal :=
    (mul_le_mul_of_nonneg_right hK (zero_le_one.trans hρ)).trans hperiod
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal hw.d_le_one).trans
    (by simpa only [ENNReal.ofReal_one] using (show (1 : ℝ≥0∞) ≤ l from (by norm_num : (1 : ℝ≥0∞) ≤ 8).trans hl))
  have hF (i : ι) : Measurable (F i) :=
    (Foundations.twoEndedConvex η d v l hw.d_pos hw.v_pos.le hdl Ωl Pl ξl hξl.toIsWhiteNoise 0 t
      (by linarith)).2.1 (ends i).1 (ends i).2
  have hM : Measurable M := Measurable.iSup fun i => continuous_abs.measurable.comp ((hF i).sub_const m)
  have hcard : Fintype.card ι = n^4 := by simp [ι, Fintype.card_prod]; ring
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  have hN : Nonempty ι := ⟨(fun _ => ⟨0, hn₀⟩), fun _ => ⟨0, hn₀⟩⟩
  have hMn (ω : Ωl) : 0 ≤ M ω :=
    (abs_nonneg _).trans (le_ciSup (Finite.bddAbove_range (fun i => |F i ω-m|)) hN.some)
  have he : (1 : ℝ≥0∞) ≤ e := by simpa only [e, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hscale := hscales Ω P ξ hξ d v hw t ht
  have hlog₀ : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlog : Real.log t ≤ D*A := by nlinarith only [hscale.1, hlog₀, sq_nonneg (Real.log t)]
  change eLpNorm M e Pl ≤ _
  by_cases ht' : 16 ≤ t
  · have hVl := hlowerp l hl hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw t ht' (hK K₁ (le_max_right ..)) n hn hnR
    let V (ω : Ωl) := ⨆ i : ι, max (m - F i ω) 0
    let U (ω : Ωl) := max ((⨆ i : ι, F i ω) - m) 0
    let a : Fin (n^4) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
    let c : Plane := WithLp.toLp 2 (fun _ => R/2)
    have hside : R ≤ Real.sqrt (t*(25*A)) := by
      have hh : Real.sqrt (t*(25*A)) = 5 * ρ := by
        rw [show t*(25*A) = 25*(t*A) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 25)]
        rw [show (25 : ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
        rfl
      rw [hh]
      dsimp [R]
      linarith only [hρ]
    have hc (i : Fin 2 → Fin n) : integerPoint n i ∈ closedSquare c R := by
      intro j
      change |((i j).val : ℝ) - R/2| ≤ R/2
      have h := (by exact_mod_cast (i j).isLt.le : ((i j).val : ℝ) ≤ n).trans hnR
      have hi : 0 ≤ ((i j).val : ℝ) := Nat.cast_nonneg _
      exact abs_le.mpr ⟨by linarith only [hi], by linarith only [h]⟩
    have hU₀ := hupper l hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw hdl t (25*A)
      (by linarith) (by linarith only [hA]) (by nlinarith only [hscale.2.2.1, hlog, mul_nonneg hD₀.le hA₀.le])
      c c R R hR.le hside hR.le hside (n^4) (pow_pos hn₀ _) (ends ∘ a)
      (fun i => ⟨hc (a i).1, hc (a i).2⟩)
    have hs (ω : Ωl) : (⨆ i : Fin (n^4), F (a i) ω) = ⨆ i : ι, F i ω :=
      a.surjective.iSup_comp (fun i => F i ω)
    have hU' : eLpNorm U e Pl ≤ ENNReal.ofReal (E₂*(25*A) + (p+1) + Real.log ((n^4 : ℕ) : ℝ)) := by
      change eLpNorm (fun ω => max ((⨆ i : Fin (n^4), F (a i) ω) - m) 0) e Pl ≤ _ at hU₀
      simpa only [hs] using hU₀
    have hnt : (n : ℝ) ≤ (D+4)*t := by
      change (n : ℝ) ≤ ρ + 4 at hnR
      nlinarith only [hnR, hscale.2.1, ht]
    have hlogN : Real.log ((n^4 : ℕ) : ℝ) ≤ 4*(Real.log (D+4)+D)*A := by
      have h := Real.log_le_log (by exact_mod_cast hn₀ : (0 : ℝ) < n) hnt
      rw [Real.log_mul (by positivity) ht₀.ne'] at h
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      nlinarith only [h, hlog, mul_nonneg hlogD (sub_nonneg.mpr hA)]
    have hUbound : eLpNorm U e Pl ≤ ENNReal.ofReal (H*A) :=
      hU'.trans (ENNReal.ofReal_le_ofReal (by
        dsimp [H]
        have hh := mul_nonneg (show 0 ≤ p+1 by linarith) (sub_nonneg.mpr hA)
        nlinarith only [hlogN, hh]))
    have hdom : eLpNorm M e Pl ≤ eLpNorm (U+V) e Pl := by
      apply eLpNorm_mono hM.aestronglyMeasurable
      intro ω
      have hUn : 0 ≤ U ω := le_max_right ..
      have hVn : 0 ≤ V ω := (le_max_right (m-F hN.some ω) 0).trans
        (le_ciSup (Finite.bddAbove_range (fun i => max (m-F i ω) 0)) hN.some)
      rw [Real.norm_of_nonneg (hMn ω)]
      change _ ≤ ‖U ω + V ω‖
      rw [Real.norm_of_nonneg (add_nonneg hUn hVn)]
      apply ciSup_le
      intro i
      rw [abs_le]
      have hU₁ : F i ω - m ≤ U ω :=
        (sub_le_sub_right (le_ciSup (Finite.bddAbove_range (fun i => F i ω)) i) _).trans (le_max_left ..)
      have hV₁ : m - F i ω ≤ V ω := (le_max_left ..).trans
        (le_ciSup (Finite.bddAbove_range (fun i => max (m-F i ω) 0)) i)
      exact ⟨by linarith only [hV₁, hUn], by linarith only [hU₁, hVn]⟩
    refine hdom.trans ((eLpNorm_add_le he).trans ((add_le_add hUbound hVl).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_nonneg hW.le hA₀.le])
  · let f (i : ι) (ω : Ωl) := |F i ω - m|
    have hcost : (n : ℝ) ≤ 16*D+4 := hnR.trans (by
      change ρ + 4 ≤ _
      have h := mul_le_mul_of_nonneg_left (le_of_not_ge ht') hD₀.le
      linarith only [h, hscale.2.1])
    have hdom : eLpNorm M e Pl ≤ eLpNorm (∑ i, f i) e Pl := by
      apply eLpNorm_mono hM.aestronglyMeasurable
      intro ω
      rw [Real.norm_of_nonneg (hMn ω), Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      exact ciSup_le fun i => Finset.single_le_sum (f := fun i => f i ω) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    refine hdom.trans ((eLpNorm_sum_le he).trans ?_)
    have hf (i : ι) : eLpNorm (f i) e Pl ≤ ENNReal.ofReal (E₀*A) := by
      rw [show f i = fun ω => ‖F i ω - m‖ from rfl, eLpNorm_norm (fun ω => F i ω - m) ((hF i).sub_const m).aestronglyMeasurable]
      simpa only [zero_add] using hpointp l hl hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw
        0 t ht (hK K₀ (le_max_left ..)) (ends i).1 (ends i).2
    refine (Finset.sum_le_sum fun i _ => hf i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (n^4))]
    apply ENNReal.ofReal_le_ofReal
    rw [Nat.cast_pow]
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hcost 4)
      (mul_nonneg hE₀.le hA₀.le)
    dsimp [W]
    nlinarith only [h, mul_nonneg hH.le hA₀.le, mul_nonneg hE₁.le hA₀.le]

end KPZ.Boxes
