module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential

/-!
# Paper 1, Remark 6.7, step 1: the Taylor expansion of `m_1(h)^{⊗2}` in the height

On a probability space `(α, m)` (later: the cell with the density `p^l_1`), a bounded height `h`
tilts `m ⊗ m` to the measure with density `e^{g(y) + g(z)} / Z²`, where `g = h - ∫ h dm` and
`Z = ∫ e^g dm`. To second order in `h` the density is
`1 + (g(y) + g(z)) + ((g(y) + g(z))² / 2 - ∫ g² dm)`. The error is `O(S³)` in total variation if
`|h| ≤ S`: pointwise for `S ≤ 1/4`, and for `S > 1/4` because each of the four measures has mass
`O(1 + S + S²)` (the tilted one has mass one). No exponential moments are needed.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace KPZ.Weak.TwoPoints.FixedCutoff

theorem abs_add_sub_le (a b c : ℝ) : |a + b - c| ≤ |a| + |b| + |c| :=
  (abs_sub _ _).trans (by linarith [abs_add_le a b])

/-- **A scalar Taylor bound.** If `|s| ≤ 2G`, `0 ≤ q ≤ G²` and `|Z - 1 - q/2| ≤ G³/4` with
`0 ≤ G ≤ 1/2`, then `|e^s / Z² - (1 + s + (s²/2 - q))| ≤ 16 G³`. -/
theorem scalar_taylor {s q Z G : ℝ} (hG0 : 0 ≤ G) (hG : G ≤ 1 / 2) (hs : |s| ≤ 2 * G)
    (hq0 : 0 ≤ q) (hq : q ≤ G ^ 2) (hZ : |Z - 1 - q / 2| ≤ G ^ 3 / 4) :
    |Real.exp s / Z ^ 2 - (1 + s + (s ^ 2 / 2 - q))| ≤ 16 * G ^ 3 := by
  set δ := Z - 1 - q / 2 with hδ
  set A := 1 + s + (s ^ 2 / 2 - q) with hA
  have hs1 : |s| ≤ 1 := by linarith
  have hG3 : 0 ≤ G ^ 3 := pow_nonneg hG0 3
  have hsq : s ^ 2 ≤ 4 * G ^ 2 := by
    have h := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
    nlinarith
  have hG2 : G ^ 2 ≤ G / 2 := by nlinarith
  have hE : |Real.exp s - (1 + s + s ^ 2 / 2)| ≤ 2 * G ^ 3 := by
    have h := Real.exp_bound hs1 (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
      pow_one, Nat.cast_one, div_one, zero_add, Nat.succ_eq_add_one, Nat.cast_ofNat] at h
    have hs3 : |s| ^ 3 ≤ (2 * G) ^ 3 := pow_le_pow_left₀ (abs_nonneg s) hs 3
    have h' : |Real.exp s - (1 + s + s ^ 2 / 2)| ≤ |s| ^ 3 * (4 / 18) := by
      convert h using 2 <;> norm_num
    nlinarith
  have hAb : |A| ≤ 3 := by
    rw [hA, abs_le]
    have := abs_le.1 hs1
    constructor <;> nlinarith
  have h1A : |q * (1 - A)| ≤ 7 / 2 * G ^ 3 := by
    have he : 1 - A = -(s + s ^ 2 / 2 - q) := by rw [hA]; ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg hq0]
    have hb : |s + s ^ 2 / 2 - q| ≤ 2 * G + 3 * G ^ 2 := by
      calc |s + s ^ 2 / 2 - q| ≤ |s| + |s ^ 2 / 2| + |q| := abs_add_sub_le _ _ _
        _ ≤ 2 * G + 2 * G ^ 2 + G ^ 2 := by
          rw [abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2), abs_of_nonneg hq0]
          linarith
        _ = 2 * G + 3 * G ^ 2 := by ring
    calc q * |s + s ^ 2 / 2 - q| ≤ G ^ 2 * (2 * G + 3 * G ^ 2) :=
          mul_le_mul hq hb (abs_nonneg _) (sq_nonneg G)
      _ ≤ 7 / 2 * G ^ 3 := by nlinarith
  have hδ2 : |2 * δ + (q / 2 + δ) ^ 2| ≤ 3 / 4 * G ^ 3 := by
    have hδ' := abs_le.1 hZ
    have hb : |q / 2 + δ| ≤ 5 / 8 * G ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have hb2 : (q / 2 + δ) ^ 2 ≤ 1 / 4 * G ^ 3 := by
      have := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
      nlinarith
    calc |2 * δ + (q / 2 + δ) ^ 2| ≤ |2 * δ| + |(q / 2 + δ) ^ 2| := abs_add_le _ _
      _ ≤ G ^ 3 / 2 + 1 / 4 * G ^ 3 := by
        rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg (q / 2 + δ))]
        linarith
      _ = 3 / 4 * G ^ 3 := by ring
  have hkey : Real.exp s - A * Z ^ 2 = (Real.exp s - (1 + s + s ^ 2 / 2)) + q * (1 - A) -
      A * (2 * δ + (q / 2 + δ) ^ 2) := by
    rw [hδ, hA]; ring
  have hnum : |Real.exp s - A * Z ^ 2| ≤ 8 * G ^ 3 := by
    rw [hkey]
    calc |(Real.exp s - (1 + s + s ^ 2 / 2)) + q * (1 - A) - A * (2 * δ + (q / 2 + δ) ^ 2)|
        ≤ |Real.exp s - (1 + s + s ^ 2 / 2)| + |q * (1 - A)| +
            |A * (2 * δ + (q / 2 + δ) ^ 2)| := abs_add_sub_le _ _ _
      _ ≤ 2 * G ^ 3 + 7 / 2 * G ^ 3 + 3 * (3 / 4 * G ^ 3) := by
        have h3 : |A * (2 * δ + (q / 2 + δ) ^ 2)| ≤ 3 * (3 / 4 * G ^ 3) := by
          rw [abs_mul]
          exact mul_le_mul hAb hδ2 (abs_nonneg _) (by norm_num)
        linarith
      _ ≤ 8 * G ^ 3 := by linarith
  have hZ2 : 1 / 2 ≤ Z ^ 2 := by
    have hδ' := abs_le.1 hZ
    have hZ1 : 3 / 4 ≤ Z := by nlinarith
    nlinarith
  have hZ0 : 0 < Z ^ 2 := by linarith
  have he : Real.exp s / Z ^ 2 - A = (Real.exp s - A * Z ^ 2) / Z ^ 2 := by
    rw [sub_div, mul_div_cancel_right₀ _ hZ0.ne']
  rw [he, abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
  nlinarith [abs_nonneg (Real.exp s - A * Z ^ 2)]

/-- The third-order Taylor bound of the exponential on `[-1, 1]`. -/
theorem abs_exp_sub_taylor_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ 2 / 9 * |x| ^ 3 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
    pow_one, Nat.cast_one, div_one, zero_add, Nat.succ_eq_add_one, Nat.cast_ofNat] at h
  have h' : |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * (4 / 18) := by
    convert h using 2 <;> norm_num
  linarith

variable {α : Type*} [MeasurableSpace α]

/-- The mean `∫ h dm`. -/
def pmean (m : Measure α) (h : α → ℝ) : ℝ := ∫ x, h x ∂m

/-- The centred height `g = h - ∫ h dm`. -/
def centred (m : Measure α) (h : α → ℝ) (x : α) : ℝ := h x - pmean m h

/-- The normalisation `Z = ∫ e^g dm`. -/
def partition (m : Measure α) (h : α → ℝ) : ℝ := ∫ x, Real.exp (centred m h x) ∂m

/-- The second moment `∫ g² dm`. -/
def sqMean (m : Measure α) (h : α → ℝ) : ℝ := ∫ x, centred m h x ^ 2 ∂m

/-- The linear term `g(y) + g(z)`. -/
def linTerm (m : Measure α) (h : α → ℝ) (p : α × α) : ℝ := centred m h p.1 + centred m h p.2

/-- The quadratic term `(g(y) + g(z))² / 2 - ∫ g² dm`. -/
def quadTerm (m : Measure α) (h : α → ℝ) (p : α × α) : ℝ := linTerm m h p ^ 2 / 2 - sqMean m h

/-- The density `e^{g(y) + g(z)} / Z²` of the tilted product measure. -/
def tilt (m : Measure α) (h : α → ℝ) (p : α × α) : ℝ :=
  Real.exp (linTerm m h p) / partition m h ^ 2

theorem abs_integral_le_of_abs_le {β : Type*} [MeasurableSpace β] {μ : Measure β}
    [IsProbabilityMeasure μ] {f : β → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using this

theorem integrable_of_abs_le {β : Type*} [MeasurableSpace β] {μ : Measure β}
    [IsFiniteMeasure μ] {f : β → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x)

variable {m : Measure α} {h : α → ℝ} {S : ℝ}

theorem abs_pmean_le [IsProbabilityMeasure m] (hS : ∀ x, |h x| ≤ S) : |pmean m h| ≤ S := abs_integral_le_of_abs_le hS

theorem abs_centred_le [IsProbabilityMeasure m] (hS : ∀ x, |h x| ≤ S) (x : α) : |centred m h x| ≤ 2 * S := by
  unfold centred
  have := abs_pmean_le (m := m) hS
  calc |h x - pmean m h| ≤ |h x| + |pmean m h| := abs_sub _ _
    _ ≤ 2 * S := by linarith [hS x]

theorem measurable_centred (hm : Measurable h) : Measurable (centred m h) :=
  hm.sub_const _

theorem integral_centred [IsProbabilityMeasure m] (hm : Measurable h) (hS : ∀ x, |h x| ≤ S) :
    ∫ x, centred m h x ∂m = 0 := by
  unfold centred
  rw [integral_sub (integrable_of_abs_le hm hS) (integrable_const _), integral_const,
    probReal_univ, one_smul, pmean, sub_self]

theorem sqMean_nonneg : 0 ≤ sqMean m h := integral_nonneg fun _ => sq_nonneg _

theorem sqMean_le [IsProbabilityMeasure m] (hS : ∀ x, |h x| ≤ S) : sqMean m h ≤ (2 * S) ^ 2 := by
  have h0 : ∀ x, |centred m h x ^ 2| ≤ (2 * S) ^ 2 := fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.1 (abs_centred_le hS x)).1 (abs_le.1 (abs_centred_le hS x)).2
  exact (le_abs_self _).trans (abs_integral_le_of_abs_le h0)

theorem partition_pos [IsProbabilityMeasure m] (hm : Measurable h) (hS : ∀ x, |h x| ≤ S) : 0 < partition m h := by
  refine integral_exp_pos (integrable_of_abs_le (measurable_centred hm).exp (C := Real.exp (2 * S))
    fun x => ?_)
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (le_of_abs_le (abs_centred_le hS x))

theorem abs_partition_sub_le [IsProbabilityMeasure m] (hm : Measurable h) (hS : ∀ x, |h x| ≤ S) (hS4 : S ≤ 1 / 4) :
    |partition m h - 1 - sqMean m h / 2| ≤ (2 * S) ^ 3 / 4 := by
  have hg := measurable_centred (m := m) hm
  have hc (x : α) := abs_centred_le (m := m) hS x
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (abs_pmean_le (m := m) hS)
  have hi1 : Integrable (fun x => Real.exp (centred m h x)) m :=
    integrable_of_abs_le hg.exp (C := Real.exp (2 * S)) fun x => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (le_of_abs_le (hc x))
  have hi2 : Integrable (centred m h) m := integrable_of_abs_le hg hc
  have hi3 : Integrable (fun x => centred m h x ^ 2 / 2) m :=
    integrable_of_abs_le (hg.pow_const 2 |>.div_const 2) (C := (2 * S) ^ 2 / 2) fun x => by
      rw [abs_of_nonneg (by positivity)]
      have := sq_le_sq' (abs_le.1 (hc x)).1 (abs_le.1 (hc x)).2
      linarith
  have he : partition m h - 1 - sqMean m h / 2 =
      ∫ x, (Real.exp (centred m h x) - (1 + centred m h x + centred m h x ^ 2 / 2)) ∂m := by
    have h12 : Integrable (fun x => 1 + centred m h x) m := (integrable_const 1).add hi2
    have hsum : Integrable (fun x => 1 + centred m h x + centred m h x ^ 2 / 2) m := h12.add hi3
    rw [integral_sub hi1 hsum, integral_add h12 hi3, integral_add (integrable_const 1) hi2,
      integral_centred hm hS, integral_const, probReal_univ, one_smul, integral_div, partition,
      sqMean]
    ring
  rw [he]
  refine abs_integral_le_of_abs_le fun x => ?_
  have h1 : |centred m h x| ≤ 1 := by linarith [hc x]
  refine (abs_exp_sub_taylor_le h1).trans ?_
  have := pow_le_pow_left₀ (abs_nonneg _) (hc x) 3
  have h0 : 0 ≤ (2 * S) ^ 3 := by positivity
  linarith

theorem measurable_linTerm (hm : Measurable h) : Measurable (linTerm m h) :=
  ((measurable_centred hm).comp measurable_fst).add ((measurable_centred hm).comp measurable_snd)

theorem abs_linTerm_le [IsProbabilityMeasure m] (hS : ∀ x, |h x| ≤ S) (p : α × α) : |linTerm m h p| ≤ 4 * S := by
  unfold linTerm
  linarith [abs_add_le (centred m h p.1) (centred m h p.2), abs_centred_le (m := m) hS p.1,
    abs_centred_le (m := m) hS p.2]

theorem abs_quadTerm_le [IsProbabilityMeasure m] (hS : ∀ x, |h x| ≤ S) (p : α × α) : |quadTerm m h p| ≤ 12 * S ^ 2 := by
  unfold quadTerm
  have h1 := abs_linTerm_le (m := m) hS p
  have h2 : linTerm m h p ^ 2 ≤ (4 * S) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h3 := sqMean_le (m := m) hS
  have h4 := sqMean_nonneg (m := m) (h := h)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (linTerm m h p)]

theorem tilt_nonneg (p : α × α) : 0 ≤ tilt m h p := div_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem measurable_tilt (hm : Measurable h) : Measurable (tilt m h) :=
  (measurable_linTerm hm).exp.div_const _

theorem tilt_le [IsProbabilityMeasure m] (hS : ∀ x, |h x| ≤ S) (p : α × α) :
    tilt m h p ≤ Real.exp (4 * S) / partition m h ^ 2 :=
  div_le_div_of_nonneg_right (Real.exp_le_exp.2 (le_of_abs_le (abs_linTerm_le hS p)))
    (sq_nonneg _)

theorem integral_tilt [IsProbabilityMeasure m] (hm : Measurable h) (hS : ∀ x, |h x| ≤ S) :
    ∫ p, tilt m h p ∂(m.prod m) = 1 := by
  have he (p : α × α) : tilt m h p =
      Real.exp (centred m h p.1) * Real.exp (centred m h p.2) / partition m h ^ 2 := by
    rw [tilt, linTerm, Real.exp_add]
  simp_rw [he]
  rw [integral_div, integral_prod_mul (μ := m) (ν := m) (fun x => Real.exp (centred m h x))
    (fun x => Real.exp (centred m h x)), ← partition, ← sq,
    div_self (pow_pos (partition_pos hm hS) 2).ne']

/-- **The Taylor expansion of the tilted product measure.** For `|h| ≤ S` and a measurable test
`|f| ≤ 1` on `α × α`, the integrals of `f` against `e^{g(y)+g(z)}/Z² d(m⊗m)` and against
`(1 + (g(y)+g(z)) + ((g(y)+g(z))²/2 - ∫g² dm)) d(m⊗m)` differ by at most `300 S³`. -/
theorem abs_integral_tilt_sub_le [IsProbabilityMeasure m] (hm : Measurable h) (hS : ∀ x, |h x| ≤ S)
    {f : α × α → ℝ} (hf : Measurable f) (hf1 : ∀ p, |f p| ≤ 1) :
    |(∫ p, f p * tilt m h p ∂(m.prod m)) - (∫ p, f p ∂(m.prod m)) -
        (∫ p, f p * linTerm m h p ∂(m.prod m)) - (∫ p, f p * quadTerm m h p ∂(m.prod m))| ≤
      300 * S ^ 3 := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (abs_pmean_le (m := m) hS)
  have hmul {u : α × α → ℝ} (hu : Measurable u) {C : ℝ} (hC : ∀ p, |u p| ≤ C) :
      Integrable (fun p => f p * u p) (m.prod m) :=
    integrable_of_abs_le (μ := m.prod m) (hf.mul hu) (C := C) fun p => by
      rw [abs_mul]
      have := (abs_nonneg _).trans (hC p)
      nlinarith [hf1 p, hC p, abs_nonneg (u p), abs_nonneg (f p)]
  have hT := hmul (measurable_tilt hm) (C := Real.exp (4 * S) / partition m h ^ 2) fun p => by
    rw [abs_of_nonneg (tilt_nonneg p)]; exact tilt_le hS p
  have hF : Integrable f (m.prod m) := integrable_of_abs_le hf hf1
  have hL := hmul (measurable_linTerm (m := m) hm) (abs_linTerm_le (m := m) hS)
  have hQ : Integrable (fun p => f p * quadTerm m h p) (m.prod m) :=
    hmul ((measurable_linTerm (m := m) hm).pow_const 2 |>.div_const 2 |>.sub_const _)
      (abs_quadTerm_le (m := m) hS)
  rcases le_or_gt S (1 / 4) with hS4 | hS4
  · -- small heights: the pointwise expansion
    have hpt (p : α × α) : |tilt m h p - 1 - linTerm m h p - quadTerm m h p| ≤ 16 * (2 * S) ^ 3 := by
      have h1 := scalar_taylor (s := linTerm m h p) (q := sqMean m h) (Z := partition m h)
        (G := 2 * S) (by positivity) (by linarith)
        (by linarith [abs_linTerm_le (m := m) hS p]) sqMean_nonneg (sqMean_le hS)
        (abs_partition_sub_le hm hS hS4)
      convert h1 using 2
      rw [tilt, quadTerm]
      ring
    have he : (∫ p, f p * tilt m h p ∂(m.prod m)) - (∫ p, f p ∂(m.prod m)) -
        (∫ p, f p * linTerm m h p ∂(m.prod m)) - (∫ p, f p * quadTerm m h p ∂(m.prod m)) =
        ∫ p, f p * (tilt m h p - 1 - linTerm m h p - quadTerm m h p) ∂(m.prod m) := by
      have h2 : Integrable (fun p => f p * tilt m h p - f p) (m.prod m) := hT.sub hF
      have h3 : Integrable (fun p => f p * tilt m h p - f p - f p * linTerm m h p) (m.prod m) :=
        h2.sub hL
      have hfun : (fun p => f p * (tilt m h p - 1 - linTerm m h p - quadTerm m h p)) =
          fun p => f p * tilt m h p - f p - f p * linTerm m h p - f p * quadTerm m h p := by
        funext p; ring
      rw [hfun, integral_sub h3 hQ, integral_sub h2 hL, integral_sub hT hF]
    rw [he]
    refine (abs_integral_le_of_abs_le (C := 16 * (2 * S) ^ 3) fun p => ?_).trans
      (by nlinarith [pow_nonneg hS0 3])
    rw [abs_mul]
    exact (mul_le_mul (hf1 p) (hpt p) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  · -- large heights: each measure has mass `O(1 + S + S²)`
    have h1 : |∫ p, f p * tilt m h p ∂(m.prod m)| ≤ 1 := by
      calc |∫ p, f p * tilt m h p ∂(m.prod m)| ≤ ∫ p, |f p * tilt m h p| ∂(m.prod m) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ p, tilt m h p ∂(m.prod m) := by
            have hTi : Integrable (tilt m h) (m.prod m) :=
              integrable_of_abs_le (measurable_tilt hm) fun p => by
                rw [abs_of_nonneg (tilt_nonneg p)]; exact tilt_le hS p
            refine integral_mono hT.abs hTi fun p => ?_
            rw [abs_mul, abs_of_nonneg (tilt_nonneg p)]
            exact mul_le_of_le_one_left (tilt_nonneg p) (hf1 p)
        _ = 1 := integral_tilt hm hS
    have h2 : |∫ p, f p ∂(m.prod m)| ≤ 1 := abs_integral_le_of_abs_le hf1
    have h3 : |∫ p, f p * linTerm m h p ∂(m.prod m)| ≤ 4 * S :=
      abs_integral_le_of_abs_le fun p => by
        rw [abs_mul]
        exact (mul_le_mul (hf1 p) (abs_linTerm_le hS p) (abs_nonneg _) zero_le_one).trans
          (by rw [one_mul])
    have h4 : |∫ p, f p * quadTerm m h p ∂(m.prod m)| ≤ 12 * S ^ 2 :=
      abs_integral_le_of_abs_le fun p => by
        rw [abs_mul]
        exact (mul_le_mul (hf1 p) (abs_quadTerm_le hS p) (abs_nonneg _) zero_le_one).trans
          (by rw [one_mul])
    have hsum := abs_add_sub_le ((∫ p, f p * tilt m h p ∂(m.prod m)) - (∫ p, f p ∂(m.prod m)))
      (-(∫ p, f p * linTerm m h p ∂(m.prod m))) (∫ p, f p * quadTerm m h p ∂(m.prod m))
    rw [abs_neg, ← sub_eq_add_neg] at hsum
    have h12 := abs_sub (∫ p, f p * tilt m h p ∂(m.prod m)) (∫ p, f p ∂(m.prod m))
    nlinarith

end KPZ.Weak.TwoPoints.FixedCutoff
