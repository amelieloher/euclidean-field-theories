module

public import Phi44Eps.Statements.S9.ObservationBounds
import Phi44Eps.Proofs.S9.Size.Supremum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The moments of the amplitude

Paper `paper/phi44eps.tex`, lines 3064–3076: the amplitude of `h_r` and the larger amplitude with differences of order at most two. `gdiffs e dirs` are iterated differences in the directions `e k` of a group of sites; `ℤ³` and the tori
are special cases. `amp ε r ρ h` is the amplitude as a supremum in `[0,∞]`, which is measurable in `h` without a condition; it bounds the real amplitude. If `Y - y` has the law of `K f` with exponential moments of `f`, and if the amplitude of
the function `y` is at most `q`, then the `m`-th moment of `1 + amp Y` is at most `C (1 + q)ᵐ` (`lintegral_amp_le`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ObsSize

/-! ### Differences -/

section Differences

variable {X : Type} [AddCommGroup X] (e : Fin 3 → X)

/-- Iterated differences `h(x + e_k) - h(x)`. -/
@[expose] def gdiffs (dirs : List (Fin 3)) (h : X → ℝ) : X → ℝ := dirs.foldr (fun k h x => h (x + e k) - h x) h

theorem gdiffs_nil (h : X → ℝ) : gdiffs e [] h = h := rfl

theorem gdiffs_cons (k : Fin 3) (dirs : List (Fin 3)) (h : X → ℝ) (x : X) : gdiffs e (k :: dirs) h x = gdiffs e dirs h (x + e k) - gdiffs e dirs h x := rfl

theorem gdiffs_add (dirs : List (Fin 3)) (f g : X → ℝ) (x : X) : gdiffs e dirs (fun x => f x + g x) x = gdiffs e dirs f x + gdiffs e dirs g x := by
  induction dirs generalizing x with
  | nil => rfl
  | cons k dirs ih => rw [gdiffs_cons, gdiffs_cons, gdiffs_cons, ih, ih]; ring

/-- The differences of a convolution are convolutions with the differences of the kernel. -/
theorem hasSum_gdiffs {q f F : X → ℝ} (h : ∀ x, HasSum (fun w => q (x - w) * f w) (F x)) (dirs : List (Fin 3)) (x : X) :
    HasSum (fun w => gdiffs e dirs q (x - w) * f w) (gdiffs e dirs F x) := by
  induction dirs generalizing x with
  | nil => exact h x
  | cons k dirs ih =>
    refine ((ih (x + e k)).sub (ih x)).congr_fun fun w => ?_
    rw [gdiffs_cons, sub_mul, show x + e k - w = x - w + e k by abel]

theorem measurable_gdiffs (dirs : List (Fin 3)) : Measurable (gdiffs e dirs) := by
  induction dirs with
  | nil => exact measurable_id
  | cons k dirs ih => exact Measurable.of_eval fun x => ((measurable_pi_apply (x + e k)).comp ih).sub ((measurable_pi_apply x).comp ih)

end Differences

/-! ### Amplitudes in `[0,∞]` -/

section Amp

variable {X : Type} {ε r : ℝ} {ρ : X → ℝ}

/-- The amplitude as a supremum in `[0,∞]`. -/
@[expose] noncomputable def amp (ε r : ℝ) (ρ : X → ℝ) (h : X → ℝ) : ℝ≥0∞ := ⨆ z, ENNReal.ofReal (r ^ ((3 + alphaExp ε) / 2) * |h z| / (1 + ρ z / r))

theorem ofReal_iSup_le {ι : Sort*} (a : ι → ℝ) : ENNReal.ofReal (⨆ i, a i) ≤ ⨆ i, ENNReal.ofReal (a i) := by
  by_cases h : (⨆ i, ENNReal.ofReal (a i)) = ⊤
  · rw [h]; exact le_top
  · refine ENNReal.ofReal_le_of_le_toReal (Real.iSup_le (fun i => ?_) ENNReal.toReal_nonneg)
    exact (ENNReal.ofReal_le_iff_le_toReal h).1 (le_iSup (fun i => ENNReal.ofReal (a i)) i)

theorem ofReal_amplitudeFrom_le (h : X → ℝ) : ENNReal.ofReal (amplitudeFrom ε r ρ h) ≤ amp ε r ρ h := ofReal_iSup_le _

private theorem measurable_term (z : X) : Measurable fun h : X → ℝ => r ^ ((3 + alphaExp ε) / 2) * |h z| / (1 + ρ z / r) := by
  have h1 : Measurable fun h : X → ℝ => |h z| := continuous_abs.measurable.comp (measurable_pi_apply z)
  exact (h1.const_mul _).div_const _

variable [Countable X]

theorem measurable_amp : Measurable (amp ε r ρ) :=
  Measurable.iSup fun z => (measurable_term z).ennreal_ofReal

theorem measurable_amplitudeFrom : Measurable (amplitudeFrom ε r ρ) :=
  Measurable.iSup fun z => measurable_term z

omit [Countable X] in
/-- The amplitude of a sum with a function of amplitude at most `q`. -/
theorem amp_add_le (hr : 0 < r) (hρ : ∀ x, 0 ≤ ρ x) {f g : X → ℝ} {q : ℝ} (hq : ∀ z, r ^ ((3 + alphaExp ε) / 2) * |f z| ≤ q * (1 + ρ z / r)) :
    amp ε r ρ (fun z => f z + g z) ≤ ENNReal.ofReal q + amp ε r ρ g := by
  refine iSup_le fun z => ?_
  have h1 : 0 < 1 + ρ z / r := by have := div_nonneg (hρ z) hr.le; linarith
  have h2 : 0 ≤ r ^ ((3 + alphaExp ε) / 2) := Real.rpow_nonneg hr.le _
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun z => ENNReal.ofReal (r ^ ((3 + alphaExp ε) / 2) * |g z| / (1 + ρ z / r))) z))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [div_le_iff₀ h1, add_mul, div_mul_cancel₀ _ h1.ne']
  have h3 := mul_le_mul_of_nonneg_left (abs_add_le (f z) (g z)) h2
  have h4 := hq z
  linarith

end Amp

/-! ### The moments -/

section Moments

variable {X : Type} [AddCommGroup X] [Countable X] (e : Fin 3 → X) {ε r : ℝ} {ρ ρ' : X → ℝ} {k₀ : X → ℝ} {ν : Measure (X → ℝ)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The moment of the amplitude of the differences of `K f`, as a moment of a supremum of convolutions. -/
private theorem lintegral_amp_eq (hr : 0 < r) (M : ℕ) (dirs : List (Fin 3)) (hsum : ∀ᵐ f ∂ν, ∀ x, Summable fun z => k₀ (x - z) * f z) {Y : Ω → X → ℝ} (hY : Measurable Y)
    (hlaw : P.map Y = ν.map fun f x => ∑' z, k₀ (x - z) * f z) :
    ∫⁻ ω, amp ε r ρ' (fun z => r ^ dirs.length * gdiffs e dirs (Y ω) z) ^ M ∂P =
      ∫⁻ f, (⨆ z, ENNReal.ofReal (|∑' w, r ^ dirs.length * gdiffs e dirs k₀ (z - w) * (r ^ ((3 + alphaExp ε) / 2) * f w)| / (1 + ρ' z / r))) ^ M ∂ν := by
  have mΦ : Measurable fun g : X → ℝ => amp ε r ρ' (fun z => r ^ dirs.length * gdiffs e dirs g z) ^ M :=
    (measurable_amp.comp (Measurable.of_eval fun z => ((measurable_pi_apply z).comp (measurable_gdiffs e dirs)).const_mul _)).pow_const _
  have mK : Measurable fun (f : X → ℝ) (x : X) => ∑' z, k₀ (x - z) * f z := Measurable.of_eval fun x => Measurable.tsum fun y => (measurable_pi_apply y).const_mul _
  rw [← lintegral_map mΦ hY, hlaw, lintegral_map mΦ mK]
  refine lintegral_congr_ae (hsum.mono fun f hf => ?_)
  have h1 (z : X) : ∑' w, r ^ dirs.length * gdiffs e dirs k₀ (z - w) * (r ^ ((3 + alphaExp ε) / 2) * f w) =
      r ^ ((3 + alphaExp ε) / 2) * (r ^ dirs.length * gdiffs e dirs (fun x => ∑' z, k₀ (x - z) * f z) z) := by
    rw [← (hasSum_gdiffs e (fun x => (hf x).hasSum) dirs z).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun w => by ring
  simp only [h1, abs_mul (r ^ ((3 + alphaExp ε) / 2)), abs_of_pos (Real.rpow_pos_of_pos hr _), amp]

omit [AddCommGroup X] [Countable X] in
private theorem moment_le (hr : 0 < r) {C : ℝ}
    (hexp : ∀ (t : ℝ) (z : X), Integrable (fun f => Real.exp (t * f z)) ν ∧ ∫ f, Real.exp (t * f z) ∂ν ≤ Real.exp (C * t ^ 2 * r ^ (-3 - alphaExp ε))) (M : ℕ) (w : X) :
    ∫⁻ f, ENNReal.ofReal |r ^ ((3 + alphaExp ε) / 2) * f w| ^ M ∂ν ≤ ENNReal.ofReal (2 * M.factorial * Real.exp C) := by
  have hTr : (r ^ ((3 + alphaExp ε) / 2)) ^ 2 * r ^ (-3 - alphaExp ε) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr, show (3 + alphaExp ε) / 2 * ((2 : ℕ) : ℝ) + (-3 - alphaExp ε) = 0 by push_cast; ring, Real.rpow_zero]
  have h1 := hexp (r ^ ((3 + alphaExp ε) / 2)) w
  have h2 := hexp (-r ^ ((3 + alphaExp ε) / 2)) w
  rw [mul_assoc, hTr, mul_one] at h1
  rw [neg_sq, mul_assoc, hTr, mul_one] at h2
  simp only [neg_mul] at h2
  exact lintegral_abs_pow_le h1.1 h2.1 h1.2 h2.2 M

omit [AddCommGroup X] [Countable X] in
/-- The sum of a kernel. -/
private theorem tsum_kernel_le {M : ℕ} (hM : 6 ≤ M) (hr : 0 < r) (hρ : ∀ x, 0 ≤ ρ x) {b J S : ℝ} (hb : 0 ≤ b) (hbJ : b * J ≤ S)
    (hJ : ∑' w, ENNReal.ofReal ((1 + ρ w / r) ^ 6)⁻¹ ≤ ENNReal.ofReal J) {L : X → ℝ} (hL : ∀ x, |L x| ≤ b * ((1 + ρ x / r) ^ M)⁻¹) : ∑' x, ENNReal.ofReal |L x| ≤ ENNReal.ofReal S := by
  calc _ ≤ ∑' x, ENNReal.ofReal b * ENNReal.ofReal ((1 + ρ x / r) ^ 6)⁻¹ := ENNReal.tsum_le_tsum fun x => by
        rw [← ENNReal.ofReal_mul hb]
        refine ENNReal.ofReal_le_ofReal ((hL x).trans (mul_le_mul_of_nonneg_left ?_ hb))
        have h1 : 1 ≤ 1 + ρ x / r := by have := div_nonneg (hρ x) hr.le; linarith
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 hM)
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        refine (mul_le_mul_right hJ _).trans ?_
        rw [← ENNReal.ofReal_mul hb]
        exact ENNReal.ofReal_le_ofReal hbJ

/-- The `M`-th moment of the amplitude of the differences of `K f`. -/
private theorem lintegral_amp_pow_le {M : ℕ} (hM : 6 ≤ M) (hr : 0 < r) (hρ : ∀ x, 0 ≤ ρ x) (hρ' : ∀ x, 0 ≤ ρ' x) (htri : ∀ z w, ρ' w ≤ ρ (z - w) + ρ' z) {b J S C : ℝ} (hb : 0 ≤ b) (hJ0 : 0 ≤ J)
    (hbJ : b * J ≤ S) (hJ : ∑' w, ENNReal.ofReal ((1 + ρ w / r) ^ 6)⁻¹ ≤ ENNReal.ofReal J) (hJ' : ∑' w, ENNReal.ofReal ((1 + ρ' w / r) ^ 6)⁻¹ ≤ ENNReal.ofReal J) {dirs : List (Fin 3)}
    (hL : ∀ x, |r ^ dirs.length * gdiffs e dirs k₀ x| ≤ b * ((1 + ρ x / r) ^ M)⁻¹)
    (hexp : ∀ (t : ℝ) (z : X), Integrable (fun f => Real.exp (t * f z)) ν ∧ ∫ f, Real.exp (t * f z) ∂ν ≤ Real.exp (C * t ^ 2 * r ^ (-3 - alphaExp ε)))
    (hsum : ∀ᵐ f ∂ν, ∀ x, Summable fun z => k₀ (x - z) * f z) {Y : Ω → X → ℝ} (hY : Measurable Y) (hlaw : P.map Y = ν.map fun f x => ∑' z, k₀ (x - z) * f z) :
    ∫⁻ ω, amp ε r ρ' (fun z => r ^ dirs.length * gdiffs e dirs (Y ω) z) ^ M ∂P ≤ ENNReal.ofReal (S ^ M * (2 * M.factorial * Real.exp C)) := by
  have hS0 : 0 ≤ S := (mul_nonneg hb hJ0).trans hbJ
  rw [lintegral_amp_eq e hr M dirs hsum hY hlaw]
  have h := lintegral_iSup_conv_le M hM hρ hρ' htri hr hb hL (tsum_kernel_le hM hr hρ hb hbJ hJ hL) hJ' (ν := ν) (f := fun f w => r ^ ((3 + alphaExp ε) / 2) * f w)
    (Measurable.of_eval fun w => (measurable_pi_apply w).const_mul _) (moment_le hr hexp M)
  refine h.trans ?_
  generalize 2 * (M.factorial : ℝ) * Real.exp C = E
  rw [← mul_assoc (ENNReal.ofReal b), ← ENNReal.ofReal_mul hb, ENNReal.ofReal_mul (pow_nonneg hS0 M), ENNReal.ofReal_pow hS0, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hbJ) _

private theorem add_pow_le' (x y : ℝ≥0∞) (m : ℕ) : (x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m) := by
  have h1 : x + y ≤ 2 * max x y := by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (pow_le_pow_left₀ zero_le h1 m).trans ?_
  rw [mul_pow]
  refine mul_le_mul_right ?_ _
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

/-- The constant in the moments of the amplitude. -/
@[expose] noncomputable def momentConst (S C : ℝ) (m : ℕ) : ℝ := 2 ^ m * (2 + S ^ (m + 6) * (2 * (m + 6).factorial * Real.exp C))

/-- **The moments of the amplitude** of the differences of `y + Y`, where `Y` has the law of `K f`. -/
theorem lintegral_amp_le [IsProbabilityMeasure P] (m : ℕ) (hr : 0 < r) (hρ : ∀ x, 0 ≤ ρ x) (hρ' : ∀ x, 0 ≤ ρ' x) (htri : ∀ z w, ρ' w ≤ ρ (z - w) + ρ' z) {b J S C : ℝ} (hb : 0 ≤ b) (hJ0 : 0 ≤ J)
    (hbJ : b * J ≤ S) (hJ : ∑' w, ENNReal.ofReal ((1 + ρ w / r) ^ 6)⁻¹ ≤ ENNReal.ofReal J) (hJ' : ∑' w, ENNReal.ofReal ((1 + ρ' w / r) ^ 6)⁻¹ ≤ ENNReal.ofReal J) {dirs : List (Fin 3)}
    (hL : ∀ x, |r ^ dirs.length * gdiffs e dirs k₀ x| ≤ b * ((1 + ρ x / r) ^ (m + 6))⁻¹)
    (hexp : ∀ (t : ℝ) (z : X), Integrable (fun f => Real.exp (t * f z)) ν ∧ ∫ f, Real.exp (t * f z) ∂ν ≤ Real.exp (C * t ^ 2 * r ^ (-3 - alphaExp ε)))
    (hsum : ∀ᵐ f ∂ν, ∀ x, Summable fun z => k₀ (x - z) * f z) {Y : Ω → X → ℝ} (hY : Measurable Y) (hlaw : P.map Y = ν.map fun f x => ∑' z, k₀ (x - z) * f z)
    {y : X → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ z, r ^ ((3 + alphaExp ε) / 2) * |r ^ dirs.length * gdiffs e dirs y z| ≤ q * (1 + ρ' z / r)) :
    ∫⁻ ω, (1 + amp ε r ρ' (fun z => r ^ dirs.length * gdiffs e dirs (fun x => y x + Y ω x) z)) ^ m ∂P ≤ ENNReal.ofReal (momentConst S C m * (1 + q) ^ m) := by
  have hS0 : 0 ≤ S := (mul_nonneg hb hJ0).trans hbJ
  let a : Ω → ℝ≥0∞ := fun ω => amp ε r ρ' (fun z => r ^ dirs.length * gdiffs e dirs (Y ω) z)
  have ma : Measurable a := measurable_amp.comp (Measurable.of_eval fun z => ((measurable_pi_apply z).comp ((measurable_gdiffs e dirs).comp hY)).const_mul _)
  have h1 := lintegral_amp_pow_le e (ε := ε) (P := P) (by omega : 6 ≤ m + 6) hr hρ hρ' htri hb hJ0 hbJ hJ hJ' hL hexp hsum hY hlaw
  have h2 (ω : Ω) : (1 + amp ε r ρ' (fun z => r ^ dirs.length * gdiffs e dirs (fun x => y x + Y ω x) z)) ^ m ≤ 2 ^ m * (ENNReal.ofReal ((1 + q) ^ m) + (1 + a ω ^ (m + 6))) := by
    have h3 : amp ε r ρ' (fun z => r ^ dirs.length * gdiffs e dirs (fun x => y x + Y ω x) z) ≤ ENNReal.ofReal q + a ω := by
      simp only [gdiffs_add, mul_add]
      exact amp_add_le hr hρ' hq
    have h4 : (1 : ℝ≥0∞) + ENNReal.ofReal q = ENNReal.ofReal (1 + q) := by rw [ENNReal.ofReal_add zero_le_one hq0, ENNReal.ofReal_one]
    have h5 := (add_le_add (le_refl (1 : ℝ≥0∞)) h3).trans_eq (add_assoc _ _ _).symm
    refine (pow_le_pow_left₀ zero_le h5 m).trans ((add_pow_le' _ _ m).trans ?_)
    rw [h4, ENNReal.ofReal_pow (by linarith)]
    refine mul_le_mul_right (add_le_add le_rfl ?_) _
    rcases le_total (a ω) 1 with h | h
    · exact (pow_le_one₀ zero_le h).trans le_self_add
    · exact (pow_le_pow_right₀ h (by omega)).trans le_add_self
  refine (lintegral_mono h2).trans ?_
  have m1 : Measurable fun ω => 1 + a ω ^ (m + 6) := (ma.pow_const _).const_add 1
  have m2 : Measurable fun ω => ENNReal.ofReal ((1 + q) ^ m) + (1 + a ω ^ (m + 6)) := m1.const_add _
  rw [lintegral_const_mul _ m2, lintegral_add_left measurable_const, lintegral_add_left measurable_const, lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]
  refine (mul_le_mul_right (add_le_add le_rfl (add_le_add le_rfl h1)) _).trans ?_
  have h5 : (1 : ℝ) ≤ (1 + q) ^ m := one_le_pow₀ (by linarith)
  have h6 : 0 ≤ S ^ (m + 6) * (2 * (m + 6).factorial * Real.exp C) := by positivity
  have e2 : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal (2 ^ m) := by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [e2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h6, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold momentConst
  generalize S ^ (m + 6) * (2 * (m + 6).factorial * Real.exp C) = E at h6 ⊢
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

end Moments

/-! ### Real amplitudes -/

/-- From the moment in `[0,∞]` of a larger variable to `HasAmplitudeMoment`. -/
theorem hasAmplitudeMoment_of_lintegral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a : Ω → ℝ} (ha : Measurable a) (ha0 : ∀ ω, 0 ≤ a ω) {A : Ω → ℝ≥0∞} (hA : ∀ ω, ENNReal.ofReal (a ω) ≤ A ω) {m : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∫⁻ ω, (1 + A ω) ^ m ∂P ≤ ENNReal.ofReal B) : HasAmplitudeMoment P a m B := by
  have h0 (ω : Ω) : 0 ≤ (1 + a ω) ^ m := pow_nonneg (by linarith [ha0 ω]) m
  have hm : Measurable fun ω => (1 + a ω) ^ m := (ha.const_add 1).pow_const m
  have h1 : ∫⁻ ω, ENNReal.ofReal ((1 + a ω) ^ m) ∂P ≤ ENNReal.ofReal B := by
    refine (lintegral_mono fun ω => ?_).trans h
    rw [ENNReal.ofReal_pow (by linarith [ha0 ω]), ENNReal.ofReal_add zero_le_one (ha0 ω), ENNReal.ofReal_one]
    exact pow_le_pow_left₀ zero_le (add_le_add le_rfl (hA ω)) m
  have hi : Integrable (fun ω => (1 + a ω) ^ m) P := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (.of_forall h0)).1 (h1.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hi, ?_⟩
  rwa [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0), ENNReal.ofReal_le_ofReal_iff hB] at h1

end Phi44Eps.Proofs.ObsSize
