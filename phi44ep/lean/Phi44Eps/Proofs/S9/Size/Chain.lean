module

public import Phi44Eps.Proofs.S9.Size.Amplitude
public import Phi44Eps.Proofs.S9.Size.Family
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# From the fluctuation and the mean to the moments of the amplitudes

The last step of the proof of Lemma 9.9 (`paper/phi44eps.tex`, line 3074) and the remark at line 3076, for a general group of sites. `SiteKernels` contains what is used of the heat kernels and of the distance `ρ` of a site from the origin,
`IsView` what is used of the distances `ρ'` from the point of view `x`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ObsSize

variable {X : Type} [AddCommGroup X]

/-- The bounds of the heat kernels at the length `r` with constants `B`, and `b M` for the decay of the order `M`. -/
structure SiteKernels (p : ℝ → X → ℝ) (ρ : X → ℝ) (e : Fin 3 → X) (r B : ℝ) (b : ℕ → ℝ) : Prop where
  family : HeatFamily p
  dist_nonneg : ∀ x, 0 ≤ ρ x
  const_nonneg : 0 ≤ B
  decay_nonneg : ∀ M, 0 ≤ b M
  riemann : ∑' w, ENNReal.ofReal ((1 + ρ w / r) ^ 6)⁻¹ ≤ ENNReal.ofReal (B * r ^ 3)
  diag : ∀ t, r ^ 2 / 2 ≤ t → p t 0 ≤ B * (r ^ 3)⁻¹
  kernel : ∀ (M : ℕ) (dirs : List (Fin 3)), dirs.length ≤ 2 → ∀ x, |r ^ dirs.length * gdiffs e dirs (p (r ^ 2 / 4)) x| ≤ b M * (r ^ 3)⁻¹ * ((1 + ρ x / r) ^ M)⁻¹

/-- `ρ'` are the distances of the sites from a point. -/
structure IsView (ρ ρ' : X → ℝ) (r B : ℝ) : Prop where
  dist_nonneg : ∀ x, 0 ≤ ρ' x
  triangle : ∀ z w, ρ' w ≤ ρ (z - w) + ρ' z
  riemann : ∑' w, ENNReal.ofReal ((1 + ρ' w / r) ^ 6)⁻¹ ≤ ENNReal.ofReal (B * r ^ 3)

/-- The first moment of the kernels of the differences. -/
theorem SiteKernels.tsum_weight_le {p : ℝ → X → ℝ} {ρ : X → ℝ} {e : Fin 3 → X} {r B : ℝ} {b : ℕ → ℝ} (hK : SiteKernels p ρ e r B b) (hr : 0 < r) {dirs : List (Fin 3)} (hd : dirs.length ≤ 2) :
    ∑' x, ENNReal.ofReal (|r ^ dirs.length * gdiffs e dirs (p (r ^ 2 / 4)) x| * (1 + ρ x / r)) ≤ ENNReal.ofReal (b 7 * B) := by
  have hb : 0 ≤ b 7 * (r ^ 3)⁻¹ := mul_nonneg (hK.decay_nonneg 7) (by positivity)
  calc _ ≤ ∑' x, ENNReal.ofReal (b 7 * (r ^ 3)⁻¹) * ENNReal.ofReal ((1 + ρ x / r) ^ 6)⁻¹ := ENNReal.tsum_le_tsum fun x => by
        have hw : 0 < 1 + ρ x / r := by have := div_nonneg (hK.dist_nonneg x) hr.le; linarith
        rw [← ENNReal.ofReal_mul hb]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (hK.kernel 7 dirs hd x) hw.le).trans_eq ?_)
        rw [mul_assoc]
        congr 1
        rw [pow_succ (1 + ρ x / r) 6, mul_inv, mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]
    _ ≤ ENNReal.ofReal (b 7 * (r ^ 3)⁻¹) * ENNReal.ofReal (B * r ^ 3) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right hK.riemann _
    _ = _ := by
        rw [← ENNReal.ofReal_mul hb]
        congr 1
        field_simp

variable [Countable X] {p : ℝ → X → ℝ} {ρ ρ' : X → ℝ} {e : Fin 3 → X} {ε r B C : ℝ} {b : ℕ → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → X → ℝ}

/-- The moment of the amplitude of one difference, in `[0,∞]`. -/
theorem lintegral_amp_chain (hK : SiteKernels p ρ e r B b) (hV : IsView ρ ρ' r B) (hr : 0 < r) (hH : Measurable H) (hF : HasSmoothFluctuation ε C r (fun x z => p (r ^ 2 / 4) (x - z)) H P)
    {dirs : List (Fin 3)} (hd : dirs.length ≤ 2) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ z, r ^ ((3 + alphaExp ε) / 2) * |r ^ dirs.length * gdiffs e dirs (fun x => ∫ ω, H ω x ∂P) z| ≤ q * (1 + ρ' z / r)) (m : ℕ) :
    ∫⁻ ω, (1 + amp ε r ρ' (fun z => r ^ dirs.length * gdiffs e dirs (H ω) z)) ^ m ∂P ≤ ENNReal.ofReal (momentConst (b (m + 6) * B) C m * (1 + q) ^ m) := by
  obtain ⟨-, ν, -, hexp, hsum, hlaw⟩ := hF
  have hY : Measurable fun ω x => H ω x - ∫ ω', H ω' x ∂P := Measurable.of_eval fun x => ((measurable_pi_apply x).comp hH).sub_const _
  have h := lintegral_amp_le e (ε := ε) (P := P) m hr hK.dist_nonneg hV.dist_nonneg hV.triangle (b := b (m + 6) * (r ^ 3)⁻¹) (J := B * r ^ 3) (S := b (m + 6) * B)
    (mul_nonneg (hK.decay_nonneg _) (by positivity)) (mul_nonneg hK.const_nonneg (by positivity)) (le_of_eq (by field_simp)) hK.riemann hV.riemann (hK.kernel _ dirs hd) hexp hsum hY hlaw hq0 hq
  simpa only [add_sub_cancel] using h

theorem momentConst_nonneg {S C : ℝ} (hS : 0 ≤ S) (m : ℕ) : 0 ≤ momentConst S C m := by unfold momentConst; positivity

/-- The moments of the amplitude. -/
theorem hasAmplitudeMoment_plain (hK : SiteKernels p ρ e r B b) (hV : IsView ρ ρ' r B) (hr : 0 < r) (hH : Measurable H) (hF : HasSmoothFluctuation ε C r (fun x z => p (r ^ 2 / 4) (x - z)) H P) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ z, r ^ ((3 + alphaExp ε) / 2) * |∫ ω, H ω z ∂P| ≤ q * (1 + ρ' z / r)) (m : ℕ) :
    HasAmplitudeMoment P (fun ω => amplitudeFrom ε r ρ' (H ω)) m (momentConst (b (m + 6) * B) C m * (1 + q) ^ m) := by
  have h := lintegral_amp_chain hK hV hr hH hF (dirs := []) (by simp) hq0 (fun z => by simpa only [List.length_nil, pow_zero, one_mul, gdiffs_nil] using hq z) m
  simp only [List.length_nil, pow_zero, one_mul, gdiffs_nil] at h
  exact hasAmplitudeMoment_of_lintegral (measurable_amplitudeFrom.comp hH) (fun ω => amplitudeFrom_nonneg hr hV.dist_nonneg) (fun ω => ofReal_amplitudeFrom_le _)
    (mul_nonneg (momentConst_nonneg (mul_nonneg (hK.decay_nonneg _) hK.const_nonneg) m) (by positivity)) h

/-- The amplitude in `[0,∞]` is almost surely finite. -/
theorem ae_amp_lt_top (hK : SiteKernels p ρ e r B b) (hV : IsView ρ ρ' r B) (hr : 0 < r) (hH : Measurable H) (hF : HasSmoothFluctuation ε C r (fun x z => p (r ^ 2 / 4) (x - z)) H P) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ z, r ^ ((3 + alphaExp ε) / 2) * |∫ ω, H ω z ∂P| ≤ q * (1 + ρ' z / r)) : ∀ᵐ ω ∂P, amp ε r ρ' (H ω) < ⊤ := by
  have h := lintegral_amp_chain hK hV hr hH hF (dirs := []) (by simp) hq0 (fun z => by simpa only [List.length_nil, pow_zero, one_mul, gdiffs_nil] using hq z) 1
  simp only [List.length_nil, pow_zero, one_mul, gdiffs_nil, pow_one] at h
  have hm : Measurable fun ω => 1 + amp ε r ρ' (H ω) := (measurable_amp.comp hH).const_add 1
  exact (ae_lt_top hm (h.trans_lt ENNReal.ofReal_lt_top).ne).mono fun ω hω => lt_of_le_of_lt le_add_self hω

/-- The indices of the differences of order at most two. -/
abbrev DiffIndex : Type := (k : Fin 3) × (Fin k → Fin 3)

/-- The moments of the larger amplitude of line 3076. -/
theorem hasAmplitudeMoment_diff (hK : SiteKernels p ρ e r B b) (hV : IsView ρ ρ' r B) (hr : 0 < r) (hH : Measurable H) (hF : HasSmoothFluctuation ε C r (fun x z => p (r ^ 2 / 4) (x - z)) H P) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ dirs : List (Fin 3), dirs.length ≤ 2 → ∀ z, r ^ ((3 + alphaExp ε) / 2) * |r ^ dirs.length * gdiffs e dirs (fun x => ∫ ω, H ω x ∂P) z| ≤ q * (1 + ρ' z / r)) (m : ℕ) :
    HasAmplitudeMoment P (fun ω => ⨆ i : DiffIndex, amplitudeFrom ε r ρ' fun z => r ^ (i.1 : ℕ) * gdiffs e (List.ofFn i.2) (H ω) z) m
      (Fintype.card DiffIndex * momentConst (b (m + 6) * B) C m * (1 + q) ^ m) := by
  have hc := momentConst_nonneg (C := C) (mul_nonneg (hK.decay_nonneg (m + 6)) hK.const_nonneg) m
  let a : DiffIndex → Ω → ℝ≥0∞ := fun i ω => amp ε r ρ' fun z => r ^ (i.1 : ℕ) * gdiffs e (List.ofFn i.2) (H ω) z
  have hmg (i : DiffIndex) : Measurable fun ω z => r ^ (i.1 : ℕ) * gdiffs e (List.ofFn i.2) (H ω) z :=
    Measurable.of_eval fun z => ((measurable_pi_apply z).comp ((measurable_gdiffs e _).comp hH)).const_mul _
  have ma (i : DiffIndex) : Measurable (a i) := measurable_amp.comp (hmg i)
  have ha (i : DiffIndex) : ∫⁻ ω, (1 + a i ω) ^ m ∂P ≤ ENNReal.ofReal (momentConst (b (m + 6) * B) C m * (1 + q) ^ m) := by
    have hi : (List.ofFn i.2).length ≤ 2 := by rw [List.length_ofFn]; have := i.1.2; omega
    have h := lintegral_amp_chain hK hV hr hH hF hi hq0 (hq _ hi) m
    simpa only [List.length_ofFn] using h
  refine hasAmplitudeMoment_of_lintegral (A := fun ω => ⨆ i, a i ω) (Measurable.iSup fun i => measurable_amplitudeFrom.comp (hmg i)) (fun ω => Real.iSup_nonneg fun i => amplitudeFrom_nonneg hr hV.dist_nonneg)
    (fun ω => (ofReal_iSup_le _).trans (iSup_mono fun i => ofReal_amplitudeFrom_le _)) (by positivity) ?_
  have instObsSizeDiffIndex : Nonempty DiffIndex := ⟨⟨0, fun _ => 0⟩⟩
  calc _ ≤ ∫⁻ ω, ∑ i, (1 + a i ω) ^ m ∂P := lintegral_mono fun ω => by
        obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => a i ω)
        simp only
        rw [← hi]
        exact Finset.single_le_sum (f := fun i => (1 + a i ω) ^ m) (fun _ _ => zero_le) (Finset.mem_univ i)
    _ = ∑ i, ∫⁻ ω, (1 + a i ω) ^ m ∂P := lintegral_finsetSum _ fun i _ => ((ma i).const_add 1).pow_const m
    _ ≤ ∑ _i : DiffIndex, ENNReal.ofReal (momentConst (b (m + 6) * B) C m * (1 + q) ^ m) := Finset.sum_le_sum fun i _ => ha i
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end Phi44Eps.Proofs.ObsSize
