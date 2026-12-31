module

public import KPZ.Statements.Sec09a.Tails
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# From a one-sided estimate to concentration about the median

The distributional argument in the proof of Lemma 9.8.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem concentration_exponent {z L : ℝ} (hz : 0 ≤ z) (hL : 1 ≤ L) :
    min (z ^ 2) z / (2 * L ^ 2) ≤ z ^ 2 / (2 * L ^ 2) ∧
    (z ≤ L → min (z ^ 2) z / (2 * L ^ 2) ≤ 1) ∧
    min (z ^ 2) z / (2 * L ^ 2) ≤ z / (2 * L) := by
  have hL0 : 0 < L := by linarith
  refine ⟨div_le_div_of_nonneg_right (min_le_left _ _) (by positivity), ?_, ?_⟩
  · intro hzL
    apply (div_le_iff₀ (by positivity : 0 < 2 * L ^ 2)).mpr
    have := min_le_right (z ^ 2) z
    nlinarith only [this, hzL, hL, mul_nonneg (sub_nonneg.mpr hL) hL0.le]
  · have := min_le_right (z ^ 2) z
    apply (div_le_iff₀ (by positivity : 0 < 2 * L ^ 2)).mpr
    calc
      min (z ^ 2) z ≤ z := this
      _ ≤ z * L := by simpa using mul_le_mul_of_nonneg_left hL hz
      _ = z / (2 * L) * (2 * L ^ 2) := by field_simp

theorem concentration_two_sided (hNormal : NormalScore.partB.Stmt)
    (hExp : ExponentialTail.partB.Stmt) {Y : Ω → ℝ} (hY : Measurable Y)
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g)
    (hgLaw : ∀ x, P.real {ω | Y ω ≤ x} = cdf (gaussianReal 0 1) (g x))
    (hconv : ConcaveOn ℝ univ
      (fun z => Real.log ((P.prod (expMeasure 1)) {p | z ≤ Y p.1 + p.2}).toReal))
    {m B b α L : ℝ} (hm₁ : 1 / 2 ≤ P.real {ω | Y ω ≤ m})
    (hm₂ : 1 / 2 ≤ P.real {ω | m ≤ Y ω})
    (hB : 0 < B) (hb : 0 < b) (hL : 1 ≤ L) (hα : 4 ≤ α)
    (hlog : 4 * Real.log 2 ≤ α) (hBL : B + α ≤ L * b)
    (hupper : P.real {ω | m + B < Y ω} ≤ Real.exp (-α)) :
    ∀ z : ℝ, 0 ≤ z →
      P.real {ω | z * b < |Y ω - m|} ≤
        2 * Real.exp (-(1 / (2 * L ^ 2) * α * min (z ^ 2) z)) := by
  obtain ⟨hl, hu⟩ := hNormal Ω P Y hY g hg hgLaw m hm₁ hm₂ B α hB hα hupper
  have he := hExp Ω P Y hY hconv m hm₁ hm₂ B α hB hlog hupper
  intro z hz
  let w := 1 / (2 * L ^ 2) * α * min (z ^ 2) z
  have hα₀ : 0 ≤ α := by linarith
  have hL₀ : 0 < L := by linarith
  have hBα : 0 < B + α := by positivity
  obtain ⟨hz1, hz2, hz3⟩ := concentration_exponent hz hL
  have heq : w = α * (min (z ^ 2) z / (2 * L ^ 2)) := by dsimp [w]; ring
  have hwq : w ≤ α * z ^ 2 / (2 * L ^ 2) := by
    rw [heq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hz1 hα₀
  have hunif : ∀ D : ℝ, 0 < D → D ≤ L * b → z / L ≤ z * b / D := by
    intro D hD hDL
    calc
      z / L = z * b / (L * b) := by field_simp
      _ ≤ z * b / D := div_le_div_of_nonneg_left (mul_nonneg hz hb.le) hD hDL
  have hBLe : B ≤ L * b := by linarith only [hBL, hα₀]
  have hscale : w ≤ α * (z * b / B) ^ 2 / 2 := by
    refine hwq.trans ?_
    have hsq := pow_le_pow_left₀ (div_nonneg hz hL₀.le) (hunif B hB hBLe) 2
    have hrewrite : α * z ^ 2 / (2 * L ^ 2) = α * (z / L) ^ 2 / 2 := by ring
    rw [hrewrite]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hα₀) (by norm_num)
  have harg : z * b / B * B = z * b := div_mul_cancel₀ _ hB.ne'
  have hlow : P.real {ω | Y ω < m - z * b} ≤ Real.exp (-w) := by
    have hh := hl (z * b / B) (by positivity)
    rw [harg] at hh
    have hmono : P.real {ω | Y ω < m - z * b} ≤ P.real {ω | Y ω ≤ m - z * b} :=
      measureReal_mono (fun ω (hx : Y ω < m - z * b) => show Y ω ≤ m - z * b from hx.le)
        (measure_ne_top P _)
    exact hmono.trans (hh.trans (Real.exp_le_exp.mpr (by linarith only [hscale])))
  have hhigh : P.real {ω | m + z * b < Y ω} ≤ Real.exp (-w) := by
    by_cases hsmall : z * b ≤ B
    · have hh := hu (z * b / B) (by positivity) ((div_le_one hB).mpr hsmall)
      rw [harg] at hh
      exact hh.trans (Real.exp_le_exp.mpr (by linarith only [hscale]))
    by_cases hmid : z * b ≤ B + α
    · have hzL : z ≤ L := (mul_le_mul_iff_left₀ hb).mp (hmid.trans hBL)
      have hw : w ≤ α := by
        rw [heq]
        simpa using mul_le_mul_of_nonneg_left (hz2 hzL) hα₀
      exact (measureReal_mono (μ := P) (fun ω (hω : m + z * b < Y ω) =>
        (show m + B < m + z * b by linarith only [hsmall]).trans hω) (measure_ne_top P _)).trans
        (hupper.trans (Real.exp_le_exp.mpr (neg_le_neg hw)))
    · have hh := he (z * b / (B + α)) ((le_div_iff₀ hBα).mpr (by linarith only [hmid]))
      rw [div_mul_cancel₀ _ hBα.ne'] at hh
      have hw : w ≤ z * b / (B + α) * α / 2 := by
        rw [heq]
        calc
          _ ≤ α * (z / (2 * L)) := mul_le_mul_of_nonneg_left hz3 hα₀
          _ = z / L * α / 2 := by ring
          _ ≤ _ := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hunif _ hBα hBL) hα₀) (by norm_num)
      have hmono : P.real {ω | m + z * b < Y ω} ≤ P.real {ω | m + z * b ≤ Y ω} :=
        measureReal_mono (fun ω (hx : m + z * b < Y ω) => show m + z * b ≤ Y ω from hx.le)
          (measure_ne_top P _)
      exact hmono.trans (hh.trans (Real.exp_le_exp.mpr (by linarith only [hw])))
  have hset : {ω | z * b < |Y ω - m|} =
      {ω | Y ω < m - z * b} ∪ {ω | m + z * b < Y ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, lt_abs]
    constructor <;> rintro (h | h)
    · exact Or.inr (by linarith only [h])
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
    · exact Or.inl (by linarith only [h])
  rw [hset]
  linarith only [measureReal_union_le (μ := P) {ω | Y ω < m - z * b}
      {ω | m + z * b < Y ω}, hlow, hhigh]

theorem concentration_sd_bound {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {Y : Ω → ℝ}, MemLp Y 2 P → ∀ {m b α : ℝ}, 0 < b → 1 ≤ α →
        (∀ z : ℝ, 0 ≤ z → P.real {ω | z * b < |Y ω - m|} ≤
          2 * Real.exp (-(c * α * min (z ^ 2) z))) →
        Real.sqrt (variance Y P) ≤ K * b / Real.sqrt α := by
  let G : ℝ → ℝ := fun t => (2 * Real.exp c) * Real.exp (-c * Real.sqrt t)
  have hGint : IntegrableOn G (Ioi 0) := by
    have hg := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (s := 0)
      (b := c) (by norm_num) (by norm_num) hc
    exact (by simpa only [Real.rpow_zero, one_mul, ← Real.sqrt_eq_rpow, G, IntegrableOn, neg_mul] using
      hg.const_mul (2 * Real.exp c))
  let M := ∫ t in Ioi 0, G t
  refine ⟨Real.sqrt M + 1, by positivity, ?_⟩
  intro Ω _ P _ Y hY m b α hb hα ht
  let A := Real.sqrt α
  have ha : 0 < α := by linarith
  have hA : 0 < A := Real.sqrt_pos.2 ha
  have hAsq : A ^ 2 = α := Real.sq_sqrt ha.le
  have hA1 : 1 ≤ A := by
    dsimp [A]
    simpa using Real.sqrt_le_sqrt hα
  let X : Ω → ℝ := fun ω => (A / b) * (Y ω - m)
  have hX : MemLp X 2 P := (hY.sub (memLp_const m)).const_mul _
  have hsqInt : Integrable (fun ω => X ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
  have htbound (t : ℝ) (ht0 : 0 < t) : P.real {ω | t < X ω ^ 2} ≤ G t := by
    let r := Real.sqrt t
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = t := Real.sq_sqrt ht0.le
    have hz : 0 ≤ r / A := by positivity
    have hset : {ω | t < X ω ^ 2} = {ω | r / A * b < |Y ω - m|} := by
      ext ω
      change t < X ω ^ 2 ↔ r / A * b < |Y ω - m|
      rw [← hr2, ← sq_abs (X ω), sq_lt_sq₀ hr (abs_nonneg _)]
      dsimp [X]
      rw [abs_mul, abs_of_pos (div_pos hA hb)]
      rw [div_mul_eq_mul_div (a := A), div_mul_eq_mul_div (a := r),
        lt_div_iff₀ hb, div_lt_iff₀ hA, mul_comm A]
    rw [hset]
    refine (ht (r / A) hz).trans ?_
    have hscale : α * min ((r / A) ^ 2) (r / A) = min (r ^ 2) (A * r) := by
      rw [mul_min_of_nonneg _ _ ha.le, ← hAsq]
      congr 1 <;> field_simp
    have hmin : r - 1 ≤ min (r ^ 2) (A * r) := by
      apply le_min
      · nlinarith only [sq_nonneg (r - 1 / 2)]
      · linarith only [mul_le_mul_of_nonneg_right hA1 hr]
    change _ ≤ (2 * Real.exp c) * Real.exp (-c * r)
    rw [mul_assoc c, hscale, mul_assoc (2 : ℝ), ← Real.exp_add]
    gcongr
    nlinarith only [mul_le_mul_of_nonneg_left hmin hc.le]
  have hvar : variance X P ≤ M := by
    refine (variance_le_expectation_sq hX.aestronglyMeasurable).trans ?_
    change (∫ ω, X ω ^ 2 ∂P) ≤ M
    rw [hsqInt.integral_eq_integral_meas_lt (.of_forall fun ω => sq_nonneg (X ω))]
    apply setIntegral_mono_on _ hGint measurableSet_Ioi (fun t ht => htbound t ht)
    refine hGint.mono' ?_ ?_
    · have hmono : Antitone (fun t : ℝ => P {ω | t < X ω ^ 2}) :=
        fun _ _ hab => measure_mono (fun _ hx => lt_of_le_of_lt hab hx)
      exact hmono.measurable.ennreal_toReal.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact htbound t ht
  have hV : variance X P = (A / b) ^ 2 * variance Y P := by
    rw [show X = fun ω => (A / b) * ((fun ω => Y ω - m) ω) from rfl, variance_const_mul,
      variance_sub_const hY.aestronglyMeasurable m]
  have hroot := Real.sqrt_le_sqrt hvar
  rw [hV, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hroot
  have hcross := (le_div_iff₀ hA).mpr
    (calc
      Real.sqrt (variance Y P) * A = ((A / b) * Real.sqrt (variance Y P)) * b := by
        field_simp
      _ ≤ Real.sqrt M * b := mul_le_mul_of_nonneg_right hroot hb.le
      _ ≤ (Real.sqrt M + 1) * b := by gcongr; exact le_add_of_nonneg_right zero_le_one)
  exact hcross

end KPZ
