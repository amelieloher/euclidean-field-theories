module

public import SigmaModel.Proofs.Lift.OffsetNear.LiftAdjoint
public import SigmaModel.Proofs.Lift.OffsetNear.MomentInterpolation

/-! Successive integration by parts recovers arbitrarily small moments of the ordered
derivatives from a small initial moment and polynomial bounds, L4100–L4104. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftOffsetNear

open Bg

/-- The exponent needed before each application of the weighted adjoint. -/
@[expose] def lossExponent (E T : ℝ) : ℕ → ℝ
  | 0 => T
  | k + 1 => 2 * lossExponent E T k + 2 * E + 1

theorem lossExponent_nonneg {E T : ℝ} (hE : 0 ≤ E) (hT : 0 ≤ T) (k : ℕ) :
    0 ≤ lossExponent E T k := by
  induction k with
  | zero => exact hT
  | succ k ih => simp only [lossExponent]; linarith

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

private theorem sqrt_power {b E T : ℝ} (hb : 2 ≤ b) (hE : 0 ≤ E) :
    Real.sqrt ((b ^ E * b ^ E + b ^ E) * b ^ (-(2 * T + 2 * E + 1))) ≤ b ^ (-T) := by
  have hb' : 0 < b := by linarith
  have hB : 1 ≤ b ^ E := Real.one_le_rpow (by linarith) hE
  have h : b ^ E * b ^ E + b ^ E ≤ b ^ (2 * E + 1) := by
    rw [Real.rpow_add hb', Real.rpow_one, show 2 * E = E + E by ring, Real.rpow_add hb']
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg (by linarith : 0 ≤ b ^ E)
      (by linarith : 0 ≤ b ^ E)),
      mul_nonneg (sub_nonneg.mpr hB) (by linarith : 0 ≤ b ^ E)]
  calc
    _ ≤ Real.sqrt (b ^ (2 * E + 1) * b ^ (-(2 * T + 2 * E + 1))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (by positivity))
    _ = _ := by
      rw [← Real.rpow_add hb', Real.sqrt_eq_rpow, ← Real.rpow_mul hb'.le]
      congr 1
      ring

/-- For a fixed ambient lift and joint potential, control all words of a prescribed length.
The exponent depends only on the derivative bounds and the desired terminal moment. -/
theorem recover_word_moment {U : LiftKernel X Y n} (M : AmbientLift U)
    (D f : Joint X Y n → ℝ) (hD : ContDiff ℝ (⊤ : ENat) D)
    (hf : ContDiff ℝ (⊤ : ENat) f) (h : ℕ) (b E T : ℝ) (hb : 2 ≤ b) (hE : 0 ≤ E)
    (hbound : ∀ w : List (LiftLabel Y n), w.length ≤ h + 1 →
      ∀ q : Config (Y ⊕ X) n, |M.alongWord w f (ambientConfig q)| ≤ b ^ E)
    (hdiv : ∀ a (q : Config (Y ⊕ X) n), |M.div a D (ambientConfig q)| ≤ b ^ E)
    (μ : Measure (Config (Y ⊕ X) n)) [IsProbabilityMeasure μ]
    (hμ : μ = (productUnif (Y ⊕ X) n).withDensity
      (fun q => ENNReal.ofReal (Real.exp (-D (ambientConfig q)))))
    (hsmall : (∫ q, |f (ambientConfig q)| ∂μ) ≤ b ^ (-lossExponent E T h)) :
    ∀ w : List (LiftLabel Y n), w.length = h →
      (∫ q, |M.alongWord w f (ambientConfig q)| ∂μ) ≤ b ^ (-T) := by
  have hm (w : List (LiftLabel Y n)) :
      Measurable (fun q : Config (Y ⊕ X) n => M.alongWord w f (ambientConfig q)) :=
    ((M.alongWord_smooth w hf).continuous.comp LocDerivative.ambientConfig_continuous).measurable
  have hrec (w : List (LiftLabel Y n)) (k : ℕ) (hw : w.length + k = h) :
      (∫ q, |M.alongWord w f (ambientConfig q)| ∂μ) ≤ b ^ (-lossExponent E T k) := by
    induction w generalizing k with
    | nil =>
      simp only [List.length_nil, zero_add] at hw
      rw [hw, M.alongWord_nil]
      exact hsmall
    | cons a w ih =>
      let F := M.alongWord w f
      let G := M.along a F
      let H := fun q : Config (Y ⊕ X) n =>
        G (ambientConfig q) * M.div a D (ambientConfig q) -
          M.along a G (ambientConfig q)
      have hmF := hm w
      have hmG : Measurable (fun q : Config (Y ⊕ X) n => G (ambientConfig q)) := by
        simpa only [M.alongWord_cons] using hm (a :: w)
      have hF := M.alongWord_smooth w hf
      have hG := M.along_smooth a hF
      have hmH : Measurable H :=
        (hmG.mul ((M.div_smooth a hD).continuous.comp
          LocDerivative.ambientConfig_continuous).measurable).sub
          ((M.along_smooth a hG).continuous.comp
            LocDerivative.ambientConfig_continuous).measurable
      have hFbound (q : Config (Y ⊕ X) n) : |F (ambientConfig q)| ≤ b ^ E :=
        hbound w (by simp at hw; omega) q
      have hGbound (q : Config (Y ⊕ X) n) : |G (ambientConfig q)| ≤ b ^ E := by
        simpa only [M.alongWord_cons] using hbound (a :: w) (by omega) q
      have hHbound (q : Config (Y ⊕ X) n) : |H q| ≤ b ^ E * b ^ E + b ^ E := by
        have hGG : |M.along a G (ambientConfig q)| ≤ b ^ E := by
          simpa only [M.alongWord_cons] using
            hbound (a :: a :: w) (by simp at hw ⊢; omega) q
        exact (abs_sub _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul (hGbound q) (hdiv a q) (abs_nonneg _) (by positivity))
          hGG)
      have hin : Integrable (fun q => F (ambientConfig q)) μ :=
        (MemLp.of_bound (p := 1) hmF.aestronglyMeasurable (b ^ E)
          (ae_of_all _ fun q => by simpa using hFbound q)).integrable (by norm_num)
      have he := M.adjoint_square a D F hD hF
      have he' : (∫ q, G (ambientConfig q) ^ 2 ∂μ) =
          ∫ q, F (ambientConfig q) * H q ∂μ := hμ.symm ▸ he
      rw [M.alongWord_cons]
      refine (moment_of_adjoint μ _ _ H hmF hmG hmH hGbound hHbound hin he').trans ?_
      have hI := ih (k + 1) (by simp at hw; omega)
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hI (by positivity))).trans ?_
      rw [lossExponent]
      exact sqrt_power hb hE
  intro w hw
  simpa only [lossExponent] using hrec w 0 (by omega)

/-- The terminal first moment gives the requested L^q bound by the polynomial sup norm. -/
theorem recover_word_eLpNorm {U : LiftKernel X Y n} (M : AmbientLift U)
    (D f : Joint X Y n → ℝ) (hD : ContDiff ℝ (⊤ : ENat) D)
    (hf : ContDiff ℝ (⊤ : ENat) f) (h : ℕ) (b E q A : ℝ) (hb : 2 ≤ b) (hE : 0 ≤ E)
    (hq : 1 ≤ q)
    (hbound : ∀ w : List (LiftLabel Y n), w.length ≤ h + 1 →
      ∀ v : Config (Y ⊕ X) n, |M.alongWord w f (ambientConfig v)| ≤ b ^ E)
    (hdiv : ∀ a (v : Config (Y ⊕ X) n), |M.div a D (ambientConfig v)| ≤ b ^ E)
    (μ : Measure (Config (Y ⊕ X) n)) [IsProbabilityMeasure μ]
    (hμ : μ = (productUnif (Y ⊕ X) n).withDensity
      (fun v => ENNReal.ofReal (Real.exp (-D (ambientConfig v)))))
    (hsmall : (∫ v, |f (ambientConfig v)| ∂μ) ≤
      b ^ (-lossExponent E (q * A + E * (q - 1)) h)) :
    ∀ w : List (LiftLabel Y n), w.length = h →
      eLpNorm (fun v => M.alongWord w f (ambientConfig v)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (b ^ (-A)) := by
  intro w hw
  have hh := recover_word_moment M D f hD hf h b E (q * A + E * (q - 1)) hb hE
    hbound hdiv μ hμ hsmall w hw
  have hm : Measurable (fun v : Config (Y ⊕ X) n => M.alongWord w f (ambientConfig v)) :=
    ((M.alongWord_smooth w hf).continuous.comp LocDerivative.ambientConfig_continuous).measurable
  refine (eLpNorm_of_integral_abs μ hm hq (by positivity) (hbound w (by omega)) hh).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_mul (by positivity : 0 ≤ b), ← Real.rpow_add (by positivity : 0 < b),
    ← Real.rpow_mul (by positivity : 0 ≤ b)]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  have hq' : q ≠ 0 := by linarith
  field_simp
  nlinarith

end SigmaModel.LiftOffsetNear
