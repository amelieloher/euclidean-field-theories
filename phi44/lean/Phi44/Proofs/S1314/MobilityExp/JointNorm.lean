module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# From a bound in the joint law to the norms of the two marginals

Let `κ` be a measurable kernel of probability measures from `Y` to `X` and `m` a measure on `Y` with
`∫ κ(y) dm(y) = μ`. For functions `a` of `x` (in `L²(μ)`) and `b` of `y` (in `L²(m)`), the norm of `a(x) − b(y)` in
the joint law bounds the difference of the norms: `|‖a‖_{L²(μ)} − ‖b‖_{L²(m)}| ≤ ‖a − b‖_{L²(joint)}`
(triangle inequality, used at paper line 4909 to read Theorem 12.9).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs.MobilityExpAux

private theorem split_aux {D y u v : ℝ} (hD : 0 ≤ D) (hy : 0 ≤ y) (hDu : D ≤ u) (hyv : y ≤ v)
    (hu : 0 < u) (hv : 0 < v) : (1 + v / u) * D ^ 2 + (1 + (v / u)⁻¹) * y ^ 2 ≤ (u + v) ^ 2 := by
  have e1 : (1 + v / u) * D ^ 2 ≤ (1 + v / u) * u ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hDu 2) (by positivity)
  have e2 : (1 + (v / u)⁻¹) * y ^ 2 ≤ (1 + (v / u)⁻¹) * v ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyv 2) (by positivity)
  have e3 : (1 + v / u) * u ^ 2 + (1 + (v / u)⁻¹) * v ^ 2 = (u + v) ^ 2 := by
    rw [inv_div]
    field_simp
    ring
  linarith

/-- `√x ≤ D + y` from `x ≤ (1+t)D² + (1+1/t)y²` for all `t > 0`. -/
public theorem sqrt_le_of_forall_split {x D y : ℝ} (hD : 0 ≤ D) (hy : 0 ≤ y)
    (h : ∀ t : ℝ, 0 < t → x ≤ (1 + t) * D ^ 2 + (1 + t⁻¹) * y ^ 2) : Real.sqrt x ≤ D + y := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hu : 0 < D + η / 2 := by linarith
  have hv : 0 < y + η / 2 := by linarith
  have h1 := h ((y + η / 2) / (D + η / 2)) (by positivity)
  have h2 := split_aux hD hy (by linarith : D ≤ D + η / 2) (by linarith : y ≤ y + η / 2) hu hv
  calc Real.sqrt x ≤ Real.sqrt ((D + η / 2 + (y + η / 2)) ^ 2) := Real.sqrt_le_sqrt (h1.trans h2)
    _ = D + η / 2 + (y + η / 2) := Real.sqrt_sq (by positivity)
    _ = D + y + η := by ring

private theorem norm_sq_split (u v : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖u‖ ^ 2 ≤ (1 + t) * ‖u - v‖ ^ 2 + (1 + t⁻¹) * ‖v‖ ^ 2 := by
  have h1 : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
    simpa using norm_add_le (u - v) v
  have hp := norm_nonneg (u - v)
  have hq := norm_nonneg v
  have key : 2 * ‖u - v‖ * ‖v‖ ≤ t * ‖u - v‖ ^ 2 + t⁻¹ * ‖v‖ ^ 2 := by
    have : 0 ≤ (t * ‖u - v‖ - ‖v‖) ^ 2 / t := by positivity
    have e : (t * ‖u - v‖ - ‖v‖) ^ 2 / t = t * ‖u - v‖ ^ 2 + t⁻¹ * ‖v‖ ^ 2 - 2 * ‖u - v‖ * ‖v‖ := by
      field_simp
      ring
    linarith
  nlinarith [pow_le_pow_left₀ (norm_nonneg u) h1 2]

private theorem enorm_sq_split (u v : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖u‖ₑ ^ 2 ≤ ENNReal.ofReal (1 + t) * ‖u - v‖ₑ ^ 2 + ENNReal.ofReal (1 + t⁻¹) * ‖v‖ₑ ^ 2 := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (norm_sq_split u v ht)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem iterated_le {κ : Y → Measure X} (hκ : Measurable κ) (hP : ∀ y, IsProbabilityMeasure (κ y))
    (m : Measure Y) {H₁ H₂ H₃ : X × Y → ℝ≥0∞} (h₂ : Measurable H₂) (h₃ : Measurable H₃) (c₁ c₂ : ℝ≥0∞)
    (h : ∀ p, H₁ p ≤ c₁ * H₂ p + c₂ * H₃ p) :
    ∫⁻ y, ∫⁻ x, H₁ (x, y) ∂κ y ∂m ≤
      c₁ * ∫⁻ y, ∫⁻ x, H₂ (x, y) ∂κ y ∂m + c₂ * ∫⁻ y, ∫⁻ x, H₃ (x, y) ∂κ y ∂m := by
  let K : Kernel Y X := ⟨κ, hκ⟩
  have : IsMarkovKernel K := ⟨fun y => hP y⟩
  have hm : ∀ {H : X × Y → ℝ≥0∞}, Measurable H → Measurable fun y => ∫⁻ x, H (x, y) ∂κ y := by
    intro H hH
    exact Measurable.lintegral_kernel_prod_right (κ := K) (f := fun y x => H (x, y))
      (hH.comp measurable_swap)
  calc ∫⁻ y, ∫⁻ x, H₁ (x, y) ∂κ y ∂m
      ≤ ∫⁻ y, (c₁ * ∫⁻ x, H₂ (x, y) ∂κ y + c₂ * ∫⁻ x, H₃ (x, y) ∂κ y) ∂m := by
        refine lintegral_mono fun y => ?_
        have m₂ : Measurable fun x => H₂ (x, y) := h₂.comp measurable_prodMk_right
        have m₃ : Measurable fun x => H₃ (x, y) := h₃.comp measurable_prodMk_right
        rw [← lintegral_const_mul _ m₂, ← lintegral_const_mul _ m₃, ← lintegral_add_left (m₂.const_mul _)]
        exact lintegral_mono fun x => h (x, y)
    _ = _ := by
        rw [lintegral_add_left ((hm h₂).const_mul _), lintegral_const_mul _ (hm h₂),
          lintegral_const_mul _ (hm h₃)]

/-- **The triangle inequality in the joint law.** -/
public theorem joint_sqrt_bound {μ : Measure X} {m : Measure Y} {κ : Y → Measure X} (hκ : Measurable κ)
    (hP : ∀ y, IsProbabilityMeasure (κ y)) (hbind : m.bind κ = μ) {a : X → ℂ} {b : Y → ℂ}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b m) {D : ℝ} (hD : 0 ≤ D)
    (hJ : ∫⁻ y, ∫⁻ x, ‖a x - b y‖ₑ ^ 2 ∂κ y ∂m ≤ ENNReal.ofReal (D ^ 2))
    (hA : ∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ ≠ ∞) (hB : ∫⁻ y, ‖b y‖ₑ ^ 2 ∂m ≠ ∞) :
    |Real.sqrt (∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ).toReal - Real.sqrt (∫⁻ y, ‖b y‖ₑ ^ 2 ∂m).toReal| ≤ D := by
  obtain ⟨a', ha', haeq⟩ := ha
  obtain ⟨b', hb', hbeq⟩ := hb
  have hae : ∀ᵐ y ∂m, ∀ᵐ x ∂κ y, a x = a' x := by
    refine Measure.ae_ae_of_ae_bind hκ.aemeasurable ?_
    rw [hbind]
    exact haeq
  have hJ' : ∫⁻ y, ∫⁻ x, ‖a x - b y‖ₑ ^ 2 ∂κ y ∂m = ∫⁻ y, ∫⁻ x, ‖a' x - b' y‖ₑ ^ 2 ∂κ y ∂m := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae, hbeq] with y h1 h2
    exact lintegral_congr_ae (h1.mono fun x hx => by simp only [hx, h2])
  have hAe : ∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ = ∫⁻ y, ∫⁻ x, ‖a' x‖ₑ ^ 2 ∂κ y ∂m := by
    have : ∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖a' x‖ₑ ^ 2 ∂μ :=
      lintegral_congr_ae (haeq.mono fun x hx => by simp only [hx])
    rw [this, ← hbind, Measure.lintegral_bind hκ.aemeasurable (by fun_prop)]
  have hBe : ∫⁻ y, ‖b y‖ₑ ^ 2 ∂m = ∫⁻ y, ∫⁻ x, ‖b' y‖ₑ ^ 2 ∂κ y ∂m := by
    have : ∫⁻ y, ‖b y‖ₑ ^ 2 ∂m = ∫⁻ y, ‖b' y‖ₑ ^ 2 ∂m :=
      lintegral_congr_ae (hbeq.mono fun y hy => by simp only [hy])
    rw [this]
    refine lintegral_congr fun y => ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hmeas1 : Measurable fun p : X × Y => ‖a' p.1 - b' p.2‖ₑ ^ 2 := by fun_prop
  have hmeas2 : Measurable fun p : X × Y => ‖b' p.2‖ₑ ^ 2 := by fun_prop
  have hmeas3 : Measurable fun p : X × Y => ‖a' p.1‖ₑ ^ 2 := by fun_prop
  -- the two splittings, in `ℝ≥0∞`
  have s1 : ∀ t : ℝ, 0 < t → ∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (1 + t) * ENNReal.ofReal (D ^ 2) + ENNReal.ofReal (1 + t⁻¹) * ∫⁻ y, ‖b y‖ₑ ^ 2 ∂m := by
    intro t ht
    rw [hAe, hBe]
    calc ∫⁻ y, ∫⁻ x, ‖a' x‖ₑ ^ 2 ∂κ y ∂m
        ≤ ENNReal.ofReal (1 + t) * ∫⁻ y, ∫⁻ x, ‖a' x - b' y‖ₑ ^ 2 ∂κ y ∂m +
            ENNReal.ofReal (1 + t⁻¹) * ∫⁻ y, ∫⁻ x, ‖b' y‖ₑ ^ 2 ∂κ y ∂m :=
          iterated_le hκ hP m (H₁ := fun p => ‖a' p.1‖ₑ ^ 2) hmeas1 hmeas2 _ _
            fun p => enorm_sq_split _ _ ht
      _ ≤ _ := by
          gcongr
          rw [← hJ']
          exact hJ
  have s2 : ∀ t : ℝ, 0 < t → ∫⁻ y, ‖b y‖ₑ ^ 2 ∂m ≤
      ENNReal.ofReal (1 + t) * ENNReal.ofReal (D ^ 2) + ENNReal.ofReal (1 + t⁻¹) * ∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ := by
    intro t ht
    rw [hBe, hAe]
    calc ∫⁻ y, ∫⁻ x, ‖b' y‖ₑ ^ 2 ∂κ y ∂m
        ≤ ENNReal.ofReal (1 + t) * ∫⁻ y, ∫⁻ x, ‖a' x - b' y‖ₑ ^ 2 ∂κ y ∂m +
            ENNReal.ofReal (1 + t⁻¹) * ∫⁻ y, ∫⁻ x, ‖a' x‖ₑ ^ 2 ∂κ y ∂m :=
          iterated_le hκ hP m (H₁ := fun p => ‖b' p.2‖ₑ ^ 2) hmeas1 hmeas3 _ _
            fun p => by
              have := enorm_sq_split (b' p.2) (a' p.1) ht
              rwa [← enorm_neg (b' p.2 - a' p.1), neg_sub] at this
      _ ≤ _ := by
          gcongr
          rw [← hJ']
          exact hJ
  -- to real numbers
  set A := (∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ).toReal
  set B := (∫⁻ y, ‖b y‖ₑ ^ 2 ∂m).toReal
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hAr : ∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ = ENNReal.ofReal A := (ENNReal.ofReal_toReal hA).symm
  have hBr : ∫⁻ y, ‖b y‖ₑ ^ 2 ∂m = ENNReal.ofReal B := (ENNReal.ofReal_toReal hB).symm
  have toR : ∀ {x y : ℝ}, 0 ≤ y → (∀ t : ℝ, 0 < t → ENNReal.ofReal x ≤
      ENNReal.ofReal (1 + t) * ENNReal.ofReal (D ^ 2) + ENNReal.ofReal (1 + t⁻¹) * ENNReal.ofReal y) →
      ∀ t : ℝ, 0 < t → x ≤ (1 + t) * D ^ 2 + (1 + t⁻¹) * Real.sqrt y ^ 2 := by
    intro x y hy h t ht
    have := h t ht
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    rwa [Real.sq_sqrt hy]
  have u1 := sqrt_le_of_forall_split (x := A) hD (Real.sqrt_nonneg B)
    (toR hB0 fun t ht => by rw [← hAr, ← hBr]; exact s1 t ht)
  have u2 := sqrt_le_of_forall_split (x := B) hD (Real.sqrt_nonneg A)
    (toR hA0 fun t ht => by rw [← hAr, ← hBr]; exact s2 t ht)
  rw [abs_le]
  constructor <;> linarith

end Phi44.Proofs.MobilityExpAux
