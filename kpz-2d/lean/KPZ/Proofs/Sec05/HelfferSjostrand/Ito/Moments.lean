module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Polynomial moment estimates for the expectation formula in (2.4)
-/

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace KPZ.Foundations.ItoMean

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] {f : Ω → E}

/-- For positive natural `p`, the extended norm moment `∫⁻ ‖f‖^p` equals `‖f‖_{L^p}^p`. -/
private theorem moment_eq (hf : AEStronglyMeasurable f P) {p : ℕ} (hp : p ≠ 0) :
    (∫⁻ ω, ‖f ω‖ₑ ^ p ∂P) = eLpNorm f (p : ℝ≥0∞) P ^ p := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (p : ℝ≥0))
    (by exact_mod_cast hp) hf
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using he.symm

/-- For positive natural `p`, an extended moment bound `∫⁻ ‖f‖^p ≤ C^p` gives `‖f‖_{L^p} ≤ C`. -/
public theorem moment_to_lp (hf : AEStronglyMeasurable f P) {p : ℕ} (hp : p ≠ 0)
    {C : ℝ≥0∞} (h : (∫⁻ ω, ‖f ω‖ₑ ^ p ∂P) ≤ C ^ p) :
    eLpNorm f (p : ℝ≥0∞) P ≤ C := by
  rw [moment_eq hf hp] at h
  have hp' : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  exact (ENNReal.rpow_le_rpow_iff hp').mp (by simpa only [ENNReal.rpow_natCast] using h)

/-- For positive natural `p`, a finite bound `‖f‖_{L^p} ≤ B` gives `∫ ‖f‖^p ≤ B^p`. -/
public theorem integral_norm_pow_le (hf : AEStronglyMeasurable f P) {p : ℕ} (hp : p ≠ 0)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (h : eLpNorm f (p : ℝ≥0∞) P ≤ B) :
    (∫ ω, ‖f ω‖ ^ p ∂P) ≤ B.toReal ^ p := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity)
    (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable, ← ENNReal.toReal_pow]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [moment_eq hf hp]
  exact ENNReal.toReal_mono (ENNReal.pow_ne_top hB) (pow_le_pow_left' h _)

/-- On a finite measure space, if `w ≥ 0` lies in `L^{2k}`, then `w^k` is square integrable. -/
public theorem weight_memLp [IsFiniteMeasure P] {w : Ω → ℝ} {k : ℕ}
    (hw : AEStronglyMeasurable w P) (hw₀ : ∀ ω, 0 ≤ w ω)
    (h : eLpNorm w ((2 * k : ℕ) : ℝ≥0∞) P < ∞) :
    MemLp (fun ω => w ω ^ k) 2 P := by
  rw [memLp_iff]
  apply lt_top_iff_ne_top.mpr
  intro he
  have hm := moment_eq (P := P) (f := fun ω => w ω ^ k)
    (hw.aemeasurable.pow_const _).aestronglyMeasurable (p := 2) (by decide)
  rw [Nat.cast_ofNat, he, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at hm
  have hh : (∫⁻ ω, ‖w ω ^ k‖ₑ ^ 2 ∂P) = ∫⁻ ω, ‖w ω‖ₑ ^ (2 * k) ∂P := by
    apply lintegral_congr
    intro ω
    rw [← ofReal_norm, Real.norm_of_nonneg (pow_nonneg (hw₀ ω) _),
      ENNReal.ofReal_pow (hw₀ ω), Real.enorm_eq_ofReal (hw₀ ω), ← pow_mul, mul_comm]
  rw [hh] at hm
  by_cases hk : k = 0
  · simp [hk] at hm
  · rw [moment_eq hw (Nat.mul_ne_zero (by decide) hk)] at hm
    exact (ENNReal.pow_ne_top h.ne) hm

/-- If `F` is almost everywhere strongly measurable and `|F| ≤ |a| |b|` almost everywhere with
`a, b ∈ L²`, then `F` is integrable and Cauchy–Schwarz gives `|∫ F| ≤ ‖a‖_{L²} ‖b‖_{L²}`. -/
public theorem weighted_integral_bound {a b F : Ω → ℝ}
    (ha : MemLp a 2 P) (hb : MemLp b 2 P) (hF : AEStronglyMeasurable F P)
    (h : ∀ᵐ ω ∂P, ‖F ω‖ ≤ ‖a ω‖ * ‖b ω‖) :
    Integrable F P ∧ ‖∫ ω, F ω ∂P‖ ≤ (eLpNorm a 2 P).toReal * (eLpNorm b 2 P).toReal := by
  have hi : Integrable (fun ω => ‖a ω‖ * ‖b ω‖) P := ha.norm.integrable_mul hb.norm
  refine ⟨hi.mono' hF h, (norm_integral_le_integral_norm _).trans ?_⟩
  refine (integral_mono_ae (hi.mono' hF h).norm hi h).trans ?_
  have h₂ : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hh := integral_mul_norm_le_Lp_mul_Lq h₂
    (by simpa using ha : MemLp a (ENNReal.ofReal 2) P)
    (by simpa using hb : MemLp b (ENNReal.ofReal 2) P)
  simp only [Real.rpow_two] at hh
  refine hh.trans ?_
  have hp (g : Ω → ℝ) (hg : MemLp g 2 P) :
      (∫ ω, ‖g ω‖ ^ 2 ∂P) ^ (1 / (2 : ℝ)) ≤ (eLpNorm g 2 P).toReal := by
    have hg' := integral_norm_pow_le hg.aestronglyMeasurable (p := 2) (by decide)
      hg.eLpNorm_lt_top.ne (le_refl (eLpNorm g 2 P))
    calc
      _ ≤ ((eLpNorm g 2 P).toReal ^ (2 : ℕ)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hg' (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
  gcongr
  · exact hp a ha
  · exact hp b hb

/-- For positive natural `k` and `w ≥ 0`, `‖w‖_{L^{2k}} ≤ B` gives `‖w^k‖_{L²} ≤ B^k`. -/
public theorem weight_lp_bound {w : Ω → ℝ} {k : ℕ} (hk : k ≠ 0)
    (hw : AEStronglyMeasurable w P) (hw₀ : ∀ ω, 0 ≤ w ω) {B : ℝ≥0∞}
    (h : eLpNorm w ((2 * k : ℕ) : ℝ≥0∞) P ≤ B) :
    eLpNorm (fun ω => w ω ^ k) 2 P ≤ B ^ k := by
  apply moment_to_lp (hw.aemeasurable.pow_const _).aestronglyMeasurable (p := 2) (by decide)
  have he : (∫⁻ ω, ‖w ω ^ k‖ₑ ^ 2 ∂P) = ∫⁻ ω, ‖w ω‖ₑ ^ (2 * k) ∂P := by
    apply lintegral_congr
    intro ω
    rw [Real.enorm_eq_ofReal (pow_nonneg (hw₀ ω) _), ENNReal.ofReal_pow (hw₀ ω),
      Real.enorm_eq_ofReal (hw₀ ω), ← pow_mul, mul_comm]
  rw [he, moment_eq hw (Nat.mul_ne_zero (by decide) hk), ← pow_mul, mul_comm k 2]
  exact pow_le_pow_left' h _

/-- On a probability space, the `L^p` seminorm of `1 + ‖x‖ + ‖y‖ + ‖z‖` is at most
`1 + ‖x‖_{L^p} + ‖y‖_{L^p} + ‖z‖_{L^p}` for `p ≥ 1`. -/
public theorem size_lp [IsProbabilityMeasure P] {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {x : Ω → E₁} {y : Ω → E₂} {z : Ω → E₃} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hx : AEStronglyMeasurable x P) (hy : AEStronglyMeasurable y P)
    (hz : AEStronglyMeasurable z P) :
    eLpNorm (fun ω => 1 + ‖x ω‖ + ‖y ω‖ + ‖z ω‖) p P ≤
      1 + eLpNorm x p P + eLpNorm y p P + eLpNorm z p P := by
  calc
    _ ≤ eLpNorm (fun ω => 1 + ‖x ω‖ + ‖y ω‖) p P + eLpNorm (fun ω => ‖z ω‖) p P :=
      eLpNorm_add_le (f := fun ω => 1 + ‖x ω‖ + ‖y ω‖) (g := fun ω => ‖z ω‖) hp
    _ ≤ _ := by
      rw [eLpNorm_norm _ hz]
      gcongr
      calc
        _ ≤ eLpNorm (fun ω => 1 + ‖x ω‖) p P + eLpNorm (fun ω => ‖y ω‖) p P :=
          eLpNorm_add_le (f := fun ω => 1 + ‖x ω‖) (g := fun ω => ‖y ω‖) hp
        _ ≤ _ := by
          rw [eLpNorm_norm _ hy]
          gcongr
          exact (eLpNorm_add_le (f := fun _ : Ω => (1 : ℝ)) (g := fun ω => ‖x ω‖) hp).trans
            (by
              rw [eLpNorm_norm _ hx, eLpNorm_const (1 : ℝ) (ne_of_gt (zero_lt_one.trans_le hp))
                (NeZero.ne P), measure_univ]
              simp)

end KPZ.Foundations.ItoMean
