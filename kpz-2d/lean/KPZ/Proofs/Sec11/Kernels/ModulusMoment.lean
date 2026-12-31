module

public import KPZ.Proofs.Sec11.Kernels.SmallDet
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Passing a comparison outside a small exceptional event to a moment estimate. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.KernelEstimates

variable {Cw : ℝ} {η : Mollifier}

public theorem envelope_one_le (W : KernelScale Cw) (η : Mollifier) (α β : ℝ)
    (I : Finset (ℝ × ℝ)) (ω : W.Ω) : 1 ≤ gainEnvelope W η α β I ω := by
  unfold gainEnvelope
  exact le_add_right le_rfl

public theorem envelope_real_one_le (W : KernelScale Cw) (η : Mollifier) (α β : ℝ)
    (I : Finset (ℝ × ℝ)) (ω : W.Ω) (hf : gainEnvelope W η α β I ω ≠ ∞) :
    1 ≤ (gainEnvelope W η α β I ω).toReal := by
  exact (ENNReal.toReal_one ▸ ENNReal.toReal_mono hf (envelope_one_le W η α β I ω))

public theorem gain_le_real_envelope (W : KernelScale Cw) (η : Mollifier) {α β : ℝ}
    {I : Finset (ℝ × ℝ)} {a b : ℝ} (hab : (a, b) ∈ I) (ht : a < b) (ω : W.Ω)
    (hf : gainEnvelope W η α β I ω ≠ ∞) :
    weightedGain α (fun x y => W.gain η a b x y ω) ≤
      ENNReal.ofReal ((gainEnvelope W η α β I ω).toReal * (b - a) ^ β) := by
  have hh := gain_le_envelope W η hab ht ω (α := α) (β := β)
  rw [← ENNReal.ofReal_toReal hf, mul_comm, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hh
  exact hh

public theorem eventually_inv_small {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, (S n).T⁻¹ ≤ r :=
  ((tendsto_inv_atTop_zero.comp hS.1).eventually_lt_const hr).mono fun _ h => h.le

public theorem tail_majorant_tendsto (B : ℝ) :
    Tendsto (fun R : ℝ => ENNReal.ofReal B / ENNReal.ofReal R) atTop (𝓝 0) := by
  simpa only [ENNReal.div_top] using ENNReal.Tendsto.const_div
    (a := ENNReal.ofReal B) ENNReal.tendsto_ofReal_atTop (Or.inr ENNReal.ofReal_ne_top)

public theorem exists_probability_budget {p e b : ℝ} (hp : 0 < p) (he : 0 < e) :
    ∃ k : ℝ≥0∞, 0 < k ∧ ENNReal.ofReal b * k ^ (1 / p - 1 / (2 * p)) ≤ ENNReal.ofReal e := by
  let r := 1 / p - 1 / (2 * p)
  have hr : 0 < r := sub_pos.2 (one_div_lt_one_div_of_lt hp (by linarith))
  have h : Tendsto (fun k : ℝ≥0∞ => ENNReal.ofReal b * k ^ r) (𝓝 0) (𝓝 0) := by
    have hh := (ENNReal.continuous_rpow_const (y := r)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos hr] at hh
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal b) hh (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨k, hk, hh⟩ := ENNReal.nhds_zero_basis.eventually_iff.1 (h.eventually_lt_const
    (ENNReal.ofReal_pos.2 he))
  obtain ⟨k', h₀, hk'⟩ := exists_between hk
  exact ⟨k', h₀, (hh hk').le⟩

public theorem bound_with_exception {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {p a b e : ℝ} (hp : 1 ≤ p) {X V : Ω → ℝ≥0∞} (hX : Measurable X) (hV : Measurable V)
    {E : Set Ω} (hE : MeasurableSet E)
    (hgood : ∀ᵐ ω ∂P, ω ∉ E → X ω ≤ ENNReal.ofReal a * V ω ^ 2)
    (hbad : ENNReal.ofReal b * P E ^ (1 / p - 1 / (2 * p)) ≤ ENNReal.ofReal e)
    (hb : eLpNorm X (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal b) :
    eLpNorm X (ENNReal.ofReal p) P ≤
      ENNReal.ofReal a * eLpNorm V (ENNReal.ofReal (2 * p)) P ^ 2 + ENNReal.ofReal e := by
  let Y := fun ω => ENNReal.ofReal a * V ω ^ 2
  have hmajor : ∀ᵐ ω ∂P, ‖X ω‖ₑ ≤ ‖(Y + E.indicator X) ω‖ₑ := by
    filter_upwards [hgood] with ω hw
    change X ω ≤ Y ω + E.indicator X ω
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]; exact le_add_of_nonneg_left zero_le
    · rw [indicator_of_notMem h, add_zero]; exact hw h
  have hY := norm_scaled ((hV.pow_const (2 : ℕ)).aestronglyMeasurable (μ := P)) (ENNReal.ofReal p)
    (ENNReal.ofReal a)
  have hp0 := zero_lt_one.trans_le hp
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hnorm := (eLpNorm_mono_enorm_ae hX.aestronglyMeasurable hmajor).trans (eLpNorm_add_le hp')
  have hp2 : ENNReal.ofReal p * 2 = ENNReal.ofReal (2 * p) := by
    rw [mul_comm (2 : ℝ), ENNReal.ofReal_mul hp0.le]
    norm_num
  have hY' := norm_square (P := P) hV p
  rw [hp2] at hY'
  exact hnorm.trans (add_le_add (hY.trans_eq (congrArg (ENNReal.ofReal a * ·) hY'))
    ((norm_bad hX hp0 E hE).trans ((mul_le_mul_left hb _).trans hbad)))

public theorem crude_modulus_norm {S : ℕ → KernelScale Cw} {I : Finset (ℝ × ℝ)}
    {s s' t t' ε M τ D α β B p : ℝ} (hε : 0 < ε) (hM : 1 ≤ M) (hτ : 0 ≤ τ)
    (hD : 1 ≤ D) (hα : α ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hst : ε / 2 ≤ t - s) (hst' : ε / 2 ≤ t' - s')
    (hd : t - s ≤ D) (hd' : t' - s' ≤ D)
    (hI : (s, t) ∈ I) (hI' : (s', t') ∈ I) (hp : 0 < p) {n : ℕ}
    (hspa : (S n).T * s + 2 ≤ (S n).T * t) (hspa' : (S n).T * s' + 2 ≤ (S n).T * t')
    (_hV : Measurable (gainEnvelope (S n) η α β I))
    (hVb : eLpNorm (gainEnvelope (S n) η α β I) (ENNReal.ofReal p) (S n).P ≤ ENNReal.ofReal B) :
    let X := fun ω => kernelModulus M τ (fun x y => (S n).landscape η s t x y ω)
      (fun x y => (S n).landscape η s' t' x y ω)
    Measurable X ∧ eLpNorm X (ENNReal.ofReal p) (S n).P ≤
      ENNReal.ofReal ((6 * D + 8 / ε) * M ^ 2 * B) := by
  let W := S n
  let V := gainEnvelope W η α β I
  let C := (6 * D + 8 / ε) * M ^ 2
  let X := fun ω => kernelModulus M τ (fun x y => W.landscape η s t x y ω)
    (fun x y => W.landscape η s' t' x y ω)
  have hm := measurable_modulus (η := η) W (zero_lt_one.trans_le hM) hτ hspa hspa'
  have hpq := ENNReal.ofReal_pos.2 hp
  have hf : MemLp V (ENNReal.ofReal p) W.P := hVb.trans_lt ENNReal.ofReal_lt_top
  have ha := ae_finite_enorm hpq.ne' ENNReal.ofReal_ne_top hf
  have hXV : ∀ᵐ ω ∂W.P, ‖X ω‖ₑ ≤ ENNReal.ofReal C * ‖V ω‖ₑ := by
    filter_upwards [ha] with ω hω
    let V' := (V ω).toReal
    have hV' : 1 ≤ V' := envelope_real_one_le W η α β I ω hω
    have hV₀ := zero_lt_one.trans_le hV'
    have hgain (a b : ℝ) (hab : (a, b) ∈ I) (hh : ε / 2 ≤ b - a) (hhD : b - a ≤ D) :
        weightedGain α (fun x y => W.gain η a b x y ω) ≤ ENNReal.ofReal (D * V') := by
      have hp : a < b := sub_pos.1 ((half_pos hε).trans_le hh)
      refine (gain_le_real_envelope W η hab hp ω hω).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_comm D V']
      exact mul_le_mul_of_nonneg_left (duration_weight hβ hβ' (sub_pos.2 hp) hD hhD) hV₀.le
    change X ω ≤ ENNReal.ofReal C * V ω
    rw [← ENNReal.ofReal_toReal hω, ← ENNReal.ofReal_mul (show 0 ≤ C by dsimp [C]; positivity)]
    apply modulus_le
    intro x y x' y' hx hy hx' hy' _
    have h₁ := landscape_crude hε hst hM (zero_le_one.trans hD) hV' hα hx hy (hgain s t hI hst hd)
    have h₂ := landscape_crude hε hst' hM (zero_le_one.trans hD) hV' hα hx' hy'
      (hgain s' t' hI' hst' hd')
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp [C]; ring))
  change Measurable X ∧ _
  refine ⟨hm, ?_⟩
  have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (ENNReal.ofReal p)
    hm.aestronglyMeasurable hXV
  exact (hnorm.trans (mul_le_mul_right hVb _)).trans_eq
    (ENNReal.ofReal_mul (show 0 ≤ C by dsimp [C]; positivity)).symm

end KPZ.KernelEstimates
