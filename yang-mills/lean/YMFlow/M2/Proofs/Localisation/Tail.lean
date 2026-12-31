module

public import YMFlow.M2.Proofs.Localisation.Gauss
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.SUChart.SUChart08
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Series.Series05
import YMFlow.Lib.Misc.XU1

/-!
# l.localisation, part (iii), first claim: `Tail` (10:89, proof 10:102)

If `log β < 2` the probability is at most `1 ≤ e^{2w} β^{-w}`. Otherwise, outside the events
`|⟨b_a, Z_f⟩| > (log β)^{D+1}(1+|e-f|)^{D+1}/κ` we have `|A + Z|_{e,D+2} ≤ (log β)^{D+2}`, and the
probabilities of these events sum to `≤ 2 dim S_ρ e^{-ρ(log β)²}`.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.Localisation

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- Outside the exceptional events, `|A + B|_{e,D+2} ≤ L^{D+2}`. -/
theorem weightedSup_add_le {L D : ℝ} (hL : 2 ≤ L) {e : Link ℤ} {A B : Field ℤ (Lie N)}
    (hA : ∀ f, ‖A f‖ ≤ L ^ D * (1 + (ldist e f : ℝ)) ^ D)
    (hB : ∀ f, ‖B f‖ ≤ L ^ D * L * (1 + (ldist e f : ℝ)) ^ D * (1 + (ldist e f : ℝ))) :
    weightedSup (A + B) e (D + 2) ≤ ENNReal.ofReal (L ^ (D + 2)) := by
  refine iSup_le fun f => ENNReal.ofReal_le_ofReal ?_
  set u := 1 + (ldist e f : ℝ)
  have hu : 1 ≤ u := by have := Nat.cast_nonneg (α := ℝ) (ldist e f); simp only [u]; linarith
  have hX : 0 < L ^ D := Real.rpow_pos_of_pos (by linarith) D
  have hY : 0 < u ^ D := Real.rpow_pos_of_pos (by linarith) D
  have e1 : u ^ (D + 2) = u ^ D * u ^ 2 := by
    rw [Real.rpow_add (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e2 : L ^ (D + 2) = L ^ D * L ^ 2 := by
    rw [Real.rpow_add (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e1, e2, div_le_iff₀ (by positivity)]
  have h1 : ‖(A + B) f‖ ≤ L ^ D * u ^ D + L ^ D * L * u ^ D * u :=
    (norm_add_le _ _).trans (add_le_add (hA f) (hB f))
  have h2 : 1 + L * u ≤ L ^ 2 * u ^ 2 := by
    have hLu : 2 ≤ L * u := by nlinarith
    have : L ^ 2 * u ^ 2 = (L * u) ^ 2 := by ring
    rw [this]; nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt (mul_pos hX hY))
  nlinarith

/-- The exceptional event of one coordinate. -/
theorem coord_event_le {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hZ : IsCentredGaussianField P Z Γ)
    {L D : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ D) (hΓ : ∀ f a, Γ (f, a) (f, a) ≤ L ^ (2 * D))
    (e f : Link ℤ) (a : LieIdx N) :
    P {ω | L ^ D * L * (1 + (ldist e f : ℝ)) ^ D * (1 + (ldist e f : ℝ)) / Lib.Misc.nn N <
        |inner ℝ (lieBasis N a) (Z ω f)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(ρN N * L ^ 2))) *
        ENNReal.ofReal (Real.exp (-(ρN N * ldist e f))) := by
  set d := (ldist e f : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  set u := 1 + d
  have hu : 1 ≤ u := by simp only [u]; linarith
  have hX : 0 < L ^ D := Real.rpow_pos_of_pos (by linarith) D
  have hY1 : 1 ≤ u ^ D := Real.one_le_rpow hu hD
  have hκ := Lib.Gaussian.κN_pos N
  have hρ := ρN_pos N
  set s := L ^ D * L * u ^ D * u / Lib.Misc.nn N
  have hs : 0 ≤ s := by positivity
  have hV : 0 < (L ^ D) ^ 2 := by positivity
  have hΓ' : Γ (f, a) (f, a) ≤ (L ^ D) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by linarith), mul_comm]; exact hΓ f a
  rw [Lib.Gaussian.coord_tail_eq hZ f a s]
  refine (Lib.Gaussian.gauss_tail hΓ' hV hs).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have es : s ^ 2 / (2 * (L ^ D) ^ 2) = ρN N * (L ^ 2 * (u ^ D) ^ 2 * u ^ 2) := by
    simp only [s, ρN_eq]; field_simp
  have h1 : L ^ 2 * u ^ 2 ≤ L ^ 2 * (u ^ D) ^ 2 * u ^ 2 := by
    have : 1 ≤ (u ^ D) ^ 2 := one_le_pow₀ hY1
    have : 0 ≤ L ^ 2 * u ^ 2 := by positivity
    nlinarith
  have h2 : L ^ 2 + d ≤ L ^ 2 * u ^ 2 := by
    have hu2 : u ≤ u ^ 2 := by nlinarith
    have : L ^ 2 * u ≤ L ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left hu2 (sq_nonneg L)
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right hL2 hd
    have : L ^ 2 + d ≤ L ^ 2 * u := by simp only [u]; nlinarith
    linarith
  have := mul_le_mul_of_nonneg_left (h2.trans h1) hρ.le
  rw [es]
  linarith

/-- **`Tail`** for one level. -/
theorem tail_core {β D w : ℝ} (hβ : 3 ≤ β) (hD : 1 ≤ D) (hw : 0 ≤ w) {e : Link ℤ}
    {A : Field ℤ (Lie N)} (hA : weightedSup A e D ≤ ENNReal.ofReal (Real.log β ^ D))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hP : IsProbabilityMeasure P)
    (hZ : IsCentredGaussianField P Z Γ) (hΓ : ∀ f a, Γ (f, a) (f, a) ≤ Real.log β ^ (2 * D)) :
    P {ω | ENNReal.ofReal (Real.log β ^ (D + 2)) < weightedSup (A + Z ω) e (D + 2)} ≤
      ENNReal.ofReal (CT N w * β ^ (-w)) := by
  set L := Real.log β
  have hL1 : 1 ≤ L := Lib.Gaussian.one_le_log hβ
  have hβ0 : 0 < β := by linarith
  have hp : 0 ≤ β ^ (-w) := Real.rpow_nonneg hβ0.le _
  by_cases hL2 : L < 2
  · refine (measure_mono (Set.subset_univ _)).trans ?_
    rw [measure_univ, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 1 ≤ Real.exp (2 * w) * β ^ (-w) := by
      rw [Real.rpow_def_of_pos hβ0, ← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (exp_le_CT N w) hp)
  push Not at hL2
  have hD0 : 0 ≤ D := by linarith
  set n := Fintype.card (LieIdx N)
  set c₂ := ENNReal.ofReal (2 * Real.exp (-(ρN N * L ^ 2)))
  -- the exceptional events cover the event
  have hsub : {ω | ENNReal.ofReal (L ^ (D + 2)) < weightedSup (A + Z ω) e (D + 2)} ⊆
      ⋃ f, ⋃ a, {ω | L ^ D * L * (1 + (ldist e f : ℝ)) ^ D * (1 + (ldist e f : ℝ)) / Lib.Misc.nn N <
        |inner ℝ (lieBasis N a) (Z ω f)|} := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hn
    refine (not_lt.2 (weightedSup_add_le hL2 (Lib.Misc.norm_le_of_weightedSup (Real.rpow_nonneg (by linarith) D) hA)
      fun f => ?_)) hω
    have hκ := Lib.Gaussian.κN_pos N
    have hsum := (Lib.SUChart.norm_le_sum_inner (Z ω f)).trans (Finset.sum_le_sum fun a _ => hn f a)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    have ht : 0 ≤ L ^ D * L * (1 + (ldist e f : ℝ)) ^ D * (1 + (ldist e f : ℝ)) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hκ]
    have : (n : ℝ) ≤ Lib.Misc.nn N := by rw [κN_eq]; linarith
    nlinarith
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  calc _ ≤ ∑' f : Link ℤ, ∑' a : LieIdx N, c₂ * ENNReal.ofReal (Real.exp (-(ρN N * ldist e f))) :=
        ENNReal.tsum_le_tsum fun f => (measure_iUnion_le _).trans
          (ENNReal.tsum_le_tsum fun a => coord_event_le hZ hL1 hD0 hΓ e f a)
    _ = (n : ℝ≥0∞) * c₂ * ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(ρN N * ldist e f))) := by
        simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_assoc]
    _ ≤ (n : ℝ≥0∞) * c₂ * ENNReal.ofReal (Lib.Series.Sρ (ρN N)) := by
        gcongr; exact Lib.Series.tsum_exp_ldist_le (ρN_pos N) e
    _ ≤ _ := by
        have hS : 0 ≤ Lib.Series.Sρ (ρN N) := Lib.Misc.Sρ_nonneg (ρN_pos N)
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1 := Lib.Gaussian.exp_neg_sq_le (w := w) (ρN_pos N) hβ0
        calc (n : ℝ) * (2 * Real.exp (-(ρN N * L ^ 2))) * Lib.Series.Sρ (ρN N) =
            2 * n * Lib.Series.Sρ (ρN N) * Real.exp (-(ρN N * L ^ 2)) := by ring
          _ ≤ 2 * n * Lib.Series.Sρ (ρN N) * (Real.exp (w ^ 2 / (4 * ρN N)) * β ^ (-w)) := by gcongr
          _ = (2 * n * Lib.Series.Sρ (ρN N) * Real.exp (w ^ 2 / (4 * ρN N))) * β ^ (-w) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_CT N w) hp

variable {ε : ℝ} {K : Construction N ε}

theorem tail : Localisation.Tail N ε K := by
  intro u cdec Cdec C2 C3 D hD w hw
  exact ⟨CT N w, fun Dt m hm e A hA Ω₀ _ P Z Γ hP hZ hΓ =>
    tail_core (Dt.hyp.three_le m hm) hD hw hA hP hZ hΓ⟩

end YMFlow.M2.Proofs.Localisation
