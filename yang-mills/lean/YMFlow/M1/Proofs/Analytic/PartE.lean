module

public import YMFlow.M1.Proofs.Analytic.PartA
public import YMFlow.M1.Proofs.Analytic.Alg
public import YMFlow.M1.Proofs.Analytic.Periodic
public import YMFlow.M1.Defs.Fourier
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus06

/-!
# Part (e) of Statement 4.11 (helper of Analytic)

`w(a) = a/8`. After a shift by `2πℤ⁴` (periodicity), `|Re k_β| ≤ π`; on `A_a ∩ S_{a/8}`,
`Re D_0 ≥ (4a²/π² - 8w²)/ℓ² ≥ a²/(4ℓ²)` (note:870), so `k ∈ 𝒟_m` and
`|Ĝ_m| ≤ C_A + 4T₀a⁻²`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix

theorem Dz0_re_ge {b : ℕ} (hb : Odd b) (m : ℕ) {k : Dir → ℂ} {w a : ℝ} (hw1 : w ≤ 1)
    (hre : ∀ β, |(k β).re| ≤ Real.pi) (him : ∀ β, |(k β).im| ≤ w) {α : Dir}
    (hα : a ≤ |(k α).re|) (ha : 0 ≤ a) :
    (4 * a ^ 2 / Real.pi ^ 2 - 8 * w ^ 2) / ((b ^ m : ℕ) : ℝ) ^ 2 ≤ (Dz b m 0 k).re := by
  obtain ⟨h, hh⟩ := Lib.Torus.odd_half (hb.pow (n := m))
  set L : ℝ := ((b ^ m : ℕ) : ℝ) with hLd
  have hL : L = 2 * h + 1 := by rw [hLd, hh]; push_cast; ring
  have hL1 : 1 ≤ L := by rw [hL]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hpi := Real.pi_pos
  have hterm : ∀ i, 4 * (k i).re ^ 2 / (L ^ 2 * Real.pi ^ 2) - 2 * w ^ 2 / L ^ 2 ≤
      (4 * Complex.sin ((k i + 2 * Real.pi * (((0 : Pt ℤ) i : ℤ) : ℂ)) / (2 * ellC b m)) ^ 2).re := by
    intro i
    have hE : ellC b m = ((L : ℝ) : ℂ) := by rw [hLd]; unfold ellC; push_cast; rfl
    obtain ⟨e1, e2, e3⟩ := arg_re_im (k i) L ((0 : Pt ℤ) i)
    rw [hE, e1]
    have him1 : |((k i + 2 * Real.pi * (((0 : Pt ℤ) i : ℤ) : ℂ)) / L).im| ≤ 1 := by
      rw [e3, abs_div, abs_of_pos (show (0 : ℝ) < L by linarith)]
      rw [div_le_one (by linarith)]; linarith [him i]
    refine le_trans ?_ (re_four_sin_sq_ge _ him1)
    rw [e2, e3]
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
    have hxL : |(k i).re / L| ≤ Real.pi := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < L by linarith), div_le_iff₀ (by linarith)]
      nlinarith [hre i, abs_nonneg (k i).re]
    have hs := Lib.Misc.sin_sq_lower hxL
    have hy : ((k i).im / L) ^ 2 ≤ w ^ 2 / L ^ 2 := by
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (him i) 2
    have e4 : 4 * (k i).re ^ 2 / (L ^ 2 * Real.pi ^ 2) =
        4 * (((k i).re / L) ^ 2 / Real.pi ^ 2) := by
      field_simp
    have hy' : 2 * ((k i).im / L) ^ 2 ≤ 2 * w ^ 2 / L ^ 2 := by rw [mul_div_assoc]; linarith
    linarith
  unfold Dz
  rw [Complex.re_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Lib.Misc.card_dir, nsmul_eq_mul]
  have hsingle : 4 * (k α).re ^ 2 / (L ^ 2 * Real.pi ^ 2) ≤
      ∑ i, 4 * (k i).re ^ 2 / (L ^ 2 * Real.pi ^ 2) :=
    Finset.single_le_sum (f := fun i => 4 * (k i).re ^ 2 / (L ^ 2 * Real.pi ^ 2))
      (fun i _ => by positivity) (Finset.mem_univ α)
  have ha2 : a ^ 2 ≤ (k α).re ^ 2 := by
    rw [← sq_abs ((k α).re)]; exact pow_le_pow_left₀ ha hα 2
  have : 4 * a ^ 2 / (L ^ 2 * Real.pi ^ 2) ≤ 4 * (k α).re ^ 2 / (L ^ 2 * Real.pi ^ 2) := by
    gcongr
  have e5 : (4 * a ^ 2 / Real.pi ^ 2 - 8 * w ^ 2) / L ^ 2 =
      4 * a ^ 2 / (L ^ 2 * Real.pi ^ 2) - ((4 : ℕ) : ℝ) * (2 * w ^ 2 / L ^ 2) := by
    push_cast; field_simp; ring
  rw [e5]; linarith

theorem reduce (k : Dir → ℂ) : ∃ n : Pt ℤ, ∀ β, |((k - shc n) β).re| ≤ Real.pi ∧
    ((k - shc n) β).im = (k β).im ∧ ((k - shc n) β).re = (k β).re - 2 * Real.pi * n β := by
  refine ⟨fun β => round ((k β).re / (2 * Real.pi)), fun β => ?_⟩
  have hre : ((k - shc (fun β => round ((k β).re / (2 * Real.pi)))) β).re =
      (k β).re - 2 * Real.pi * (round ((k β).re / (2 * Real.pi)) : ℤ) := by
    simp [shc]
  refine ⟨?_, by simp [shc], hre⟩
  rw [hre]
  have hpi := Real.pi_pos
  have h1 := abs_sub_round ((k β).re / (2 * Real.pi))
  have e : (k β).re - 2 * Real.pi * (round ((k β).re / (2 * Real.pi)) : ℤ) =
      2 * Real.pi * ((k β).re / (2 * Real.pi) - round ((k β).re / (2 * Real.pi))) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  nlinarith

/-- The constant of (e). -/
def CE (r : ℕ) : ℝ := CA r + 4 * T0 r

theorem wt_zero (r : ℕ) : wt r 0 = 1 := by simp [wt]

/-- Part (e) of Statement 4.11 with `w(a) = a/8`. -/
theorem partE {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {r : ℕ} (hr : 1 ≤ r) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (m : ℕ) {k : Dir → ℂ} (hk : k ∈ awayA a ∩ stripS (a / 8)) :
    InDm b m k ∧ mnorm (Ghat b r m k) ≤ CE r * a⁻¹ ^ 2 := by
  obtain ⟨n, hn⟩ := reduce k
  set k' := k - shc n with hk'
  have hkk : k = k' + shc n := by rw [hk', sub_add_cancel]
  rw [hkk, Ghat_shiftC hb, InDm_shiftC hb]
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have him : ∀ β, |(k' β).im| ≤ a / 8 := fun β => by rw [(hn β).2.1]; exact (hk.2 β).le
  have hΩ : k' ∈ OmegaW w0 := ⟨fun β => by
      rw [(hn β).2.1]; have := hk.2 β; unfold w0; linarith,
    fun β => by have := (hn β).1; linarith⟩
  obtain ⟨α, hα⟩ := hk.1
  have hα' : a ≤ |(k' α).re| := by rw [(hn α).2.2]; exact (hα (n α)).le
  have hD := Dz0_re_ge hb m (by linarith) (fun β => (hn β).1) him hα' ha.le
  set L : ℝ := ((b ^ m : ℕ) : ℝ) with hLd
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hL : 0 < L := by positivity
  have hD2 : a ^ 2 / (4 * L ^ 2) ≤ (Dz b m 0 k').re := by
    refine le_trans ?_ hD
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 3 / 8 * Real.pi ^ 2 ≤ 4 := by nlinarith
    have h4 : a ^ 2 / 4 ≤ 4 * a ^ 2 / Real.pi ^ 2 - 8 * (a / 8) ^ 2 := by
      rw [show 4 * a ^ 2 / Real.pi ^ 2 - 8 * (a / 8) ^ 2 = a ^ 2 * (4 / Real.pi ^ 2 - 1 / 8) by ring]
      have : 3 / 8 ≤ 4 / Real.pi ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith [sq_nonneg a]
    nlinarith [sq_nonneg L]
  have hpos : 0 < a ^ 2 / (4 * L ^ 2) := by positivity
  have hD0 : Dz b m 0 k' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hD2; linarith
  refine ⟨(partA hb hb3 r hr m le_rfl).1 k' hΩ |>.resolve_right hD0, ?_⟩
  rw [Ghat_split hb]
  refine (Lib.Misc.mnorm_add _ _).trans ?_
  rw [Lib.Misc.mnorm_smul, norm_inv]
  have hG := mnorm_greg_le hb hb3 r hr m hΩ
  have hb1 : 1 ≤ b ^ m := Nat.one_le_iff_ne_zero.2 (pow_ne_zero m hb0)
  have ht := mnorm_tjz_le hb r m (k := k')
    (fun β => ⟨by have := (hn β).1; linarith, by have := him β; linarith⟩)
    (zero_mem_centredCube hb1)
  rw [wt_zero, mul_one, ← hLd] at ht
  have hDn : a ^ 2 / (4 * L ^ 2) ≤ ‖Dz b m 0 k'‖ := hD2.trans (Complex.re_le_norm _)
  have hT := T0_pos r
  have h1 : ‖Dz b m 0 k'‖⁻¹ * mnorm (tjz b r m 0 k') ≤ (a ^ 2 / (4 * L ^ 2))⁻¹ * (L⁻¹ ^ 2 * T0 r) :=
    mul_le_mul (inv_anti₀ hpos hDn) ht (Lib.Torus.mnorm_nonneg _) (inv_nonneg.2 hpos.le)
  have e1 : (a ^ 2 / (4 * L ^ 2))⁻¹ * (L⁻¹ ^ 2 * T0 r) = 4 * T0 r * a⁻¹ ^ 2 := by
    field_simp
  have ha2 : 1 ≤ a⁻¹ ^ 2 := one_le_pow₀ (one_le_inv₀ ha |>.2 ha1)
  have hCA : CA r ≤ CA r * a⁻¹ ^ 2 := le_mul_of_one_le_right (CA_pos r).le ha2
  unfold CE
  have hG' : mnorm (Greg b r m k') ≤ CA r := hG
  nlinarith

end YMFlow.M1.Analytic
