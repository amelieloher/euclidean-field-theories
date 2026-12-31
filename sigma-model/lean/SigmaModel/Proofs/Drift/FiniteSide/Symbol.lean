module

public import SigmaModel.Proofs.Obs.FreeStep.RealBounds
import SigmaModel.Proofs.Obs.FreeStep.OutputKernel
import SigmaModel.Proofs.Obs.FreeStep.Symmetry
import Mathlib.Tactic.Linarith

/-!
# Real alias bounds for the kinetic term of `DriftFiniteSide`

The affine coefficient in L2308 and L2664 only uses the real symbol. A fixed
ordinary side permits constants depending on the incoming form and on the side.
-/

public section

namespace SigmaModel.DriftFiniteSide

open FreeStep Filter
open scoped Matrix Topology

theorem nonprincipal_real_bound {g : StepGrid} (hg : g.IsLawful)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {D : Finset Lattice} (hD : Bg.IsDigitSet g.matᵀ D) (h0 : (0 : Lattice) ∈ D)
    {a : Lattice} (ha : a ∈ D) (ha0 : a ≠ 0)
    (p : Fin 2 → ℝ) (hp : ∀ i, |p i| ≤ 4) :
    4 * F.lower / Real.pi ^ 2 ≤ ‖denominator g κ a (realMomentum p)‖ := by
  let k := Bg.aliasMomentum g.mat (realMomentum p) a
  obtain ⟨z, m, hz, hkm⟩ := shift_to_cube k
  let q : Fin 2 → ℝ := fun i => (z i).re
  have hred (i : Fin 2) : (k i).re = q i + (m i : ℝ) * (2 * Real.pi) := by
    have hi := congrArg Complex.re (congrFun hkm i)
    simpa [q, periodShift, mul_comm (m i : ℝ)] using hi
  have hq := nonprincipal_re_lower hg hD h0 ⟨a, ha⟩ ha0
    (p := realMomentum p) (by simpa [realMomentum] using hp) q m hred
  have hzr : z = realMomentum q := by
    funext i
    apply Complex.ext (by rfl)
    have hi := congrArg Complex.im (congrFun hkm i)
    have hk := congrArg (fun z : Fin 2 → ℂ => (z i).im) (alias_real_im_zero hg p a)
    simpa only [Pi.add_apply, Complex.add_im, periodShift_im, add_zero,
      realMomentum, Complex.ofReal_im] using hi.symm.trans hk.symm
  have hsq : ‖q‖ ^ 2 ≤ ∑ i, q i ^ 2 := by
    have hn : ‖q‖ ≤ √(∑ i, q i ^ 2) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      exact Real.abs_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (q j)) (Finset.mem_univ i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt (by positivity))
  have hpq := (hκ.elliptic q hz).1
  have ht : 0 ≤ formSymbol κ q := hpq.trans' (mul_nonneg F.lower_pos.le
    (Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (q i)]))
  rw [show denominator g κ a (realMomentum p) = (g.side : ℂ) ^ 2 * waveSymbol κ k from rfl,
    hkm, waveSymbol_shift, hzr, waveSymbol_real (even_of_turn hκ.turn)
      (summable_abs_of_decay F.rate_pos.le hκ.decay),
    norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hLo := latticeSymbol_ge_square q hz
  have h1 : (1 : ℝ) ≤ (g.side : ℝ) ^ 2 * (∑ i, q i ^ 2) := by
    have hp' := pow_le_pow_left₀ zero_le_one hq 2
    calc
      _ ≤ ((g.side : ℝ) * ‖q‖) ^ 2 := by simpa only [one_pow] using hp'
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hLo F.lower_pos.le
  have h3 := mul_le_mul_of_nonneg_left (h2.trans hpq) (sq_nonneg (g.side : ℝ))
  calc
    _ ≤ (4 * F.lower / Real.pi ^ 2) * ((g.side : ℝ) ^ 2 * (∑ i, q i ^ 2)) :=
      le_mul_of_one_le_right (div_nonneg (mul_nonneg (by norm_num) F.lower_pos.le)
        (sq_nonneg _)) h1
    _ ≤ _ := by
      convert h3 using 1
      ring

/-- The scaled principal denominator has the same quadratic coefficient as the input. -/
theorem principal_real_estimate {g : StepGrid} (hg : g.IsLawful) (hL : 8 ≤ g.side)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (p : Fin 2 → ℝ) (hp : ∀ i, |p i| ≤ Real.pi) :
    let s := ∑ i, p i ^ 2
    ∃ d : ℝ, denominator g κ 0 (realMomentum p) = (d : ℂ) ∧
      (4 * F.lower / Real.pi ^ 2) * s ≤ d ∧ d ≤ F.upper * s ∧
      |d - s| ≤ (F.upper + 4 * Real.exp 1) * s ^ 2 := by
  intro s
  let q i := (Bg.aliasMomentum g.mat (realMomentum p) 0 i).re
  let S := (g.side : ℝ)
  have hS : 8 ≤ S := by
    dsimp [S]
    exact_mod_cast hL
  have hs : 0 < S := by linarith
  have hp' : ‖p‖ ≤ Real.pi :=
    (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr (by simpa using hp)
  have hq : ‖q‖ ≤ 2 * ‖p‖ / S := by
    rw [← norm_realMomentum_eq q, alias_real_im_zero hg, ← norm_realMomentum_eq p]
    exact principal_norm g hg _
  have hq₁ : ‖q‖ ≤ 1 := hq.trans ((div_le_iff₀ hs).mpr (by
    linarith only [hp', Real.pi_lt_four, hS, one_mul S]))
  have hqc (i : Fin 2) : |q i| ≤ Real.pi :=
    (show |q i| ≤ ‖q‖ by simpa using norm_le_pi_norm q i).trans
      (hq₁.trans (by linarith only [Real.pi_gt_three]))
  let r := ∑ i, q i ^ 2
  have hrs : S ^ 2 * r = s := by
    have hsum (u : Fin 2 → ℝ) :
        momentumSquare (realMomentum u) = ((∑ i, u i ^ 2 : ℝ) : ℂ) := by
      simp [momentumSquare, realMomentum]
    have hh := principal_square hg (realMomentum p)
    rw [← alias_real_im_zero hg, hsum, hsum,
      show (g.side : ℂ) = (S : ℂ) by simp [S],
      ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hh
    exact Complex.ofReal_injective hh
  let d := S ^ 2 * formSymbol κ q
  have hD : denominator g κ 0 (realMomentum p) = (d : ℂ) := by
    rw [denominator, ← alias_real_im_zero hg, waveSymbol_real (even_of_turn hκ.turn)
      (summable_abs_of_decay F.rate_pos.le hκ.decay)]
    simp [d, S, q, Complex.ofReal_mul, Complex.ofReal_pow]
  obtain ⟨hlo, hup⟩ := hκ.elliptic q hqc
  have hZ : 0 ≤ F.upper := by simpa using hκ.decay ∅
  have hdl := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (latticeSymbol_ge_square q hqc) F.lower_pos.le).trans hlo)
    (sq_nonneg S)
  have hdu := mul_le_mul_of_nonneg_left
    (hup.trans (mul_le_mul_of_nonneg_left (latticeSymbol_le_square q) hZ)) (sq_nonneg S)
  refine ⟨d, hD, ?_, ?_, ?_⟩
  · calc
      _ = S ^ 2 * (F.lower * (4 / Real.pi ^ 2 * r)) := by rw [← hrs]; ring
      _ ≤ _ := hdl
  · calc
      _ ≤ S ^ 2 * (F.upper * r) := hdu
      _ = F.upper * s := by rw [← hrs]; ring
  have hnorm : ‖q‖ ^ 2 ≤ r := by
    have hn : ‖q‖ ≤ √r := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      exact Real.abs_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (q j)) (Finset.mem_univ i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt (by dsimp [r]; positivity))
  have hrem := latticeSymbol_quartic hq₁
  have hrr : momentumSquare (realMomentum q) = (r : ℂ) := by
    simp [momentumSquare, realMomentum, r]
  rw [hrr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hrem
  have hh : ‖q‖ ^ 4 ≤ r ^ 2 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg ‖q‖) hnorm 2
  have hsr : r ≤ s := by
    rw [← hrs]
    exact le_mul_of_one_le_left (by dsimp [r]; positivity) (by nlinarith)
  rw [← hrs, show d - S ^ 2 * r = S ^ 2 * (formSymbol κ q - r) by dsimp [d]; ring,
    abs_mul, abs_of_nonneg (sq_nonneg S)]
  rw [hrs]
  calc
    _ ≤ S ^ 2 * (|formSymbol κ q - latticeSymbol q| + |latticeSymbol q - r|) := by
      gcongr
      exact abs_sub_le _ _ _
    _ ≤ S ^ 2 * ((F.upper + 4 * Real.exp 1) * r ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg S)
      rw [add_mul]
      exact add_le_add (hκ.expand q hqc) (hrem.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
    _ = (F.upper + 4 * Real.exp 1) * (r * s) := by rw [← hrs]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right hsr (by dsimp [s]; positivity))
        (by positivity)

variable {A : ℕ → ℝ} {g : StepGrid}

/-- Adapted from `SigmaModel/Proofs/Obs/FreeStep/RealBounds.lean` in the
sigma-model repository. -/
private theorem principal_amplitude_near_one (hg : g.IsRegular A) (x : Fin 2 → ℝ) :
    ‖amplitudeProduct g (Bg.aliasMomentum g.mat (realMomentum x) 0) - 1‖ ≤ 64 * ‖x‖ ^ 2 := by
  let k i := (Bg.aliasMomentum g.mat (realMomentum x) 0 i).re
  let P := amplitude g (realMomentum k)
  have hk : ‖k‖ ≤ 2 * ‖x‖ / (g.side : ℝ) := by
    rw [← norm_realMomentum_eq k, alias_real_im_zero hg.lawful, ← norm_realMomentum_eq x]
    exact principal_norm g hg.lawful _
  rw [← alias_real_im_zero hg.lawful, amplitudeProduct_real]
  change ‖((‖P‖ ^ 2 : ℝ) : ℂ) - 1‖ ≤ _
  have hP : ‖P‖ ≤ 1 := by
    unfold P amplitude Bg.blockAmplitude
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg hg _), wave_real_norm, mul_one]
    rw [Finset.sum_coe_sort g.block (fun y => g.weight y), weight_sum hg]
  have hphase (y : g.block) : |∑ i, k i * (y.val i : ℝ)| ≤ 8 * ‖x‖ := by
    have hy (i : Fin 2) : |(y.val i : ℝ)| ≤ 2 * (g.side : ℝ) := by
      exact_mod_cast ObsGrid.site_coord_abs_le hg.lawful y.property i
    have hki (i : Fin 2) : |k i| ≤ 2 * ‖x‖ / (g.side : ℝ) :=
      (by simpa using (norm_le_pi_norm k i).trans hk)
    have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.lawful.side_pos
    simp only [Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have hb (i : Fin 2) := mul_le_mul (hki i) (hy i) (abs_nonneg _)
      (show 0 ≤ 2 * ‖x‖ / (g.side : ℝ) by positivity)
    have he : 2 * ‖x‖ / (g.side : ℝ) * (2 * (g.side : ℝ)) = 4 * ‖x‖ := by field_simp; ring
    linarith only [hb 0, hb 1, he]
  have hr : 1 - 32 * ‖x‖ ^ 2 ≤ P.re := by
    unfold P amplitude Bg.blockAmplitude
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, wave_real_re]
    calc
      _ = ∑ y : g.block, g.weight y * (1 - 32 * ‖x‖ ^ 2) := by
        rw [← Finset.sum_mul, Finset.sum_coe_sort g.block (fun y => g.weight y), weight_sum hg,
          one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg hg y)
        have h := pow_le_pow_left₀ (abs_nonneg _) (hphase y) 2
        rw [sq_abs] at h
        linarith only [h, Real.one_sub_sq_div_two_le_cos (x := ∑ i, k i * (y.val i : ℝ))]
  have he : ‖P‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg P) hP 2
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr he), neg_sub]
  have h := mul_le_mul_of_nonneg_right hP (sub_nonneg.mpr hP)
  linarith only [Complex.re_le_norm P, hr, h]

private theorem realAlias_amplitude_le (hg : g.IsRegular A) (p : Fin 2 → ℝ) (z : Lattice) :
    ‖amplitudeProduct g (Bg.aliasMomentum g.mat (realMomentum p) z)‖ ≤ Real.exp 1 ^ 2 := by
  have h := block_amplitude_bound hg (p := realMomentum p)
    (fun i => by norm_num [realMomentum]) z
  have hreal := alias_real_im_zero hg.lawful p z
  rw [← hreal, amplitudeProduct_real, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  rw [hreal]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem real_remainder_bound {F : FormClass} {κ : Lattice → ℝ} {D : Finset Lattice}
    (hg : g.IsRegular A) (hκ : IsForm F κ)
    (hD : Bg.IsDigitSet g.matᵀ D) (h0 : (0 : Lattice) ∈ D)
    (p : Fin 2 → ℝ) (hp : ∀ i, |p i| ≤ 4) :
    ‖remainder g κ D (realMomentum p)‖ ≤
      1 + D.card * (Real.exp 1 ^ 2 / (4 * F.lower / Real.pi ^ 2)) := by
  classical
  let B := 4 * F.lower / Real.pi ^ 2
  have hB : 0 < B := div_pos (mul_pos (by norm_num) F.lower_pos) (by positivity)
  unfold remainder
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  apply add_le_add_right
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ D.erase 0, Real.exp 1 ^ 2 / B := by
      apply Finset.sum_le_sum
      intro z hz
      rw [norm_div]
      exact div_le_div₀ (by positivity) (realAlias_amplitude_le hg p z) hB
        (nonprincipal_real_bound hg.lawful hκ hD h0 (Finset.mem_of_mem_erase hz)
          (Finset.ne_of_mem_erase hz) p hp)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (Finset.erase_subset 0 D))
        (by positivity)

private theorem squared_momentum_le_sum (p : Fin 2 → ℝ) : ‖p‖ ^ 2 ≤ ∑ i, p i ^ 2 := by
  have h : ‖p‖ ≤ √(∑ i, p i ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact Real.abs_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (by positivity))

private theorem laplace_quartic_on_cube (p : Fin 2 → ℝ) :
    |(∑ i, p i ^ 2) - latticeSymbol p| ≤ (4 * Real.exp 1 + 1) * (∑ i, p i ^ 2) ^ 2 := by
  let s := ∑ i, p i ^ 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hnorm := squared_momentum_le_sum p
  have hΔ : 0 ≤ latticeSymbol p := Finset.sum_nonneg fun i _ => by
    linarith only [Real.cos_le_one (p i)]
  have hb : 0 ≤ 4 * Real.exp 1 := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (latticeSymbol_le_square p))]
  by_cases hp : ‖p‖ ≤ 1
  · have h := latticeSymbol_quartic hp
    have hs' : momentumSquare (realMomentum p) = (s : ℂ) := by
      simp [momentumSquare, realMomentum, s]
    rw [hs', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (latticeSymbol_le_square p))] at h
    have hnorm₄ : ‖p‖ ^ 4 ≤ s ^ 2 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg ‖p‖) hnorm 2
    exact h.trans ((mul_le_mul_of_nonneg_left hnorm₄ hb).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)))
  · have hs₁ : 1 ≤ s := (by
      simpa using pow_le_pow_left₀ zero_le_one (le_of_not_ge hp) 2 : 1 ≤ ‖p‖ ^ 2).trans hnorm
    calc
      _ ≤ s := sub_le_self _ hΔ
      _ ≤ s ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left hs hs₁
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hb])

private theorem realCleared_estimate {F : FormClass} {κ : Lattice → ℝ} {D : Finset Lattice}
    (hg : g.IsRegular A) (hL : 8 ≤ g.side) (hκ : IsForm F κ)
    (hD : Bg.IsDigitSet g.matᵀ D) (h0 : (0 : Lattice) ∈ D) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) →
      ∃ H : ℝ, cleared g κ D (realMomentum p) = (H : ℂ) ∧
        1 / 16 ≤ H ∧ |H - 1| ≤ B * (∑ i, p i ^ 2) := by
  let R₀ := 1 + (D.card : ℝ) * (Real.exp 1 ^ 2 / (4 * F.lower / Real.pi ^ 2))
  have hF : 0 ≤ F.upper := by simpa using hκ.decay ∅
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; have := F.lower_pos; positivity
  refine ⟨64 + F.upper * R₀, by positivity, ?_⟩
  intro p hp
  have hp₄ (i : Fin 2) := (hp i).trans Real.pi_lt_four.le
  let s := ∑ i, p i ^ 2
  obtain ⟨d, hde, hd₁, hd₂, _⟩ := principal_real_estimate hg.lawful hL hκ p hp
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hd₀ : 0 ≤ d := (mul_nonneg
    (div_nonneg (mul_nonneg (by norm_num) F.lower_pos.le) (sq_nonneg _)) hs).trans hd₁
  obtain ⟨R, hR, hRe⟩ := remainder_real (D := D) hg.lawful hκ p
  have hRu := real_remainder_bound hg hκ hD h0 p hp₄
  rw [hRe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR] at hRu
  obtain ⟨H, hH, hHe⟩ := cleared_real (D := D) hg hκ p hp₄
  refine ⟨H, hHe, hH, ?_⟩
  have he : (H : ℂ) - 1 =
      (amplitudeProduct g (Bg.aliasMomentum g.mat (realMomentum p) 0) - 1) +
        (d : ℂ) * (R : ℂ) := by rw [← hHe, cleared, hde, hRe]; ring
  have hnorm := norm_add_le
    (amplitudeProduct g (Bg.aliasMomentum g.mat (realMomentum p) 0) - 1)
    ((d : ℂ) * (R : ℂ))
  rw [← he, ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hd₀, abs_of_nonneg hR] at hnorm
  refine hnorm.trans ?_
  have hA := principal_amplitude_near_one hg p
  have hDR : d * R ≤ F.upper * s * R₀ := mul_le_mul hd₂ hRu hR (mul_nonneg hF hs)
  have hs₂ := mul_le_mul_of_nonneg_left (squared_momentum_le_sum p) (by norm_num : 0 ≤ (64 : ℝ))
  change 64 * ‖p‖ ^ 2 ≤ 64 * s at hs₂
  exact (add_le_add (hA.trans hs₂) hDR).trans_eq (by ring)

theorem ordinary_next_symbol {F : FormClass} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} (hg : g.IsRegular A) (hL : 8 ≤ g.side)
    (hκ : IsForm F κ) (hC : g.IsCovariance κ C) :
    ∃ l B : ℝ, 0 < l ∧ 0 < B ∧ ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) →
      latticeSymbol p ≠ 0 →
      l * latticeSymbol p ≤ formSymbol (g.nextForm C) p ∧
      formSymbol (g.nextForm C) p ≤ B * latticeSymbol p ∧
      |formSymbol (g.nextForm C) p - latticeSymbol p| ≤ B * (∑ i, p i ^ 2) ^ 2 := by
  obtain ⟨D, hD, h0⟩ := digits_containing_zero g.matᵀ
    (by rw [Matrix.det_transpose]; exact grid_det_ne hg.lawful)
  obtain ⟨U, hU, hclear⟩ := realCleared_estimate hg hL hκ hD h0
  let A₀ := 1 + U * (2 * Real.pi ^ 2)
  let a := 4 * F.lower / Real.pi ^ 2
  let E := F.upper + 4 * Real.exp 1
  let V := 16 * F.upper * (Real.pi ^ 2 / 4)
  let W := 16 * (E + U) + (4 * Real.exp 1 + 1)
  have hF : 0 ≤ F.upper := by simpa using hκ.decay ∅
  have ha : 0 < a := div_pos (mul_pos (by norm_num) F.lower_pos) (by positivity)
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨a / A₀, V + W + 1, div_pos ha hA₀, by positivity, ?_⟩
  intro p hp hp₀
  let s := ∑ i, p i ^ 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsmax : s ≤ 2 * Real.pi ^ 2 := by
    have hh (i : Fin 2) := pow_le_pow_left₀ (abs_nonneg _) (hp i) 2
    simp only [sq_abs] at hh
    dsimp [s]; rw [Fin.sum_univ_two]
    linarith only [hh 0, hh 1]
  have hΔ : 0 ≤ latticeSymbol p := Finset.sum_nonneg fun i _ => by
    linarith only [Real.cos_le_one (p i)]
  obtain ⟨H, hHe, hHl, hH₁⟩ := hclear p hp
  have hHp : 0 < H := by linarith only [hHl]
  have hHu : H ≤ A₀ := by
    have h := mul_le_mul_of_nonneg_left hsmax hU.le
    dsimp [A₀]
    linarith only [(abs_le.mp hH₁).2, h]
  obtain ⟨d, hde, hlo, hup, hdiff⟩ := principal_real_estimate hg.lawful hL hκ p hp
  have hq : formSymbol (g.nextForm C) p = d / H := by
    apply Complex.ofReal_injective
    rw [← quotient_real hg hκ hC hD h0 p hp₀, quotientSymbol, hde, hHe, Complex.ofReal_div]
  rw [hq]
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hHp]
    calc
      _ ≤ a / A₀ * latticeSymbol p * A₀ :=
        mul_le_mul_of_nonneg_left hHu (mul_nonneg (div_nonneg ha.le hA₀.le) hΔ)
      _ = a * latticeSymbol p := by field_simp
      _ ≤ d := (mul_le_mul_of_nonneg_left (latticeSymbol_le_square p) ha.le).trans hlo
  · have h1 : d / H ≤ V * latticeSymbol p := by
      rw [div_le_iff₀ hHp]
      have hpL := latticeSymbol_ge_square p hp
      have h1 : F.upper * s ≤ V * latticeSymbol p / 16 := by
        dsimp [V]
        rw [show 16 * F.upper * (Real.pi ^ 2 / 4) * latticeSymbol p / 16 =
          F.upper * (Real.pi ^ 2 / 4 * latticeSymbol p) by ring]
        apply mul_le_mul_of_nonneg_left _ hF
        rwa [mul_comm (Real.pi ^ 2 / 4),
          ← div_le_iff₀ (show 0 < Real.pi ^ 2 / 4 by positivity),
          show s / (Real.pi ^ 2 / 4) = 4 / Real.pi ^ 2 * s by ring]
      exact (hup.trans h1).trans (by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa using hHl) (mul_nonneg hV hΔ))
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hW]) hΔ)
  · have hq' : |d / H - s| ≤ 16 * (E + U) * s ^ 2 := by
      rw [show d / H - s = (d - s * H) / H by field_simp,
        abs_div, abs_of_pos hHp, div_le_iff₀ hHp,
        show d - s * H = (d - s) - s * (H - 1) by ring]
      have hh : |d - s| + |s * (H - 1)| ≤ (E + U) * s ^ 2 := by
        rw [abs_mul, abs_of_nonneg hs, add_mul]
        exact add_le_add hdiff ((mul_le_mul_of_nonneg_left hH₁ hs).trans_eq (by ring))
      exact (abs_sub _ _).trans (hh.trans (by
        have h := mul_le_mul_of_nonneg_left hHl
          (show 0 ≤ 16 * (E + U) * s ^ 2 by positivity)
        linarith only [h]))
    have hlap := laplace_quartic_on_cube p
    change |s - latticeSymbol p| ≤ _ at hlap
    rw [show d / H - latticeSymbol p = (d / H - s) + (s - latticeSymbol p) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hq' hlap).trans (by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
      change W ≤ V + W + 1
      linarith only [hV]))

private theorem latticeSymbol_ne_zero_on_cube {p : Fin 2 → ℝ}
    (hp : ∀ i, |p i| ≤ Real.pi) (h0 : p ≠ 0) : latticeSymbol p ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! h
    exact h0 (funext h)
  have hs := (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i))
  exact ((mul_pos (by positivity : 0 < 4 / Real.pi ^ 2) hs).trans_le
    (latticeSymbol_ge_square p hp)).ne'

theorem exists_next_form {F : FormClass} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hL : 8 ≤ g.side) (hκ : IsForm F κ) (hC : g.IsCovariance κ C) :
    ∃ F' : FormClass, IsForm F' (g.nextForm C) := by
  obtain ⟨l, B, hl, hB, hs⟩ := ordinary_next_symbol hg hL hκ hC
  obtain ⟨r, D, hr, hD⟩ := nextForm_initial_decay hg hC
  have hD₀ : 0 ≤ D := by simpa using hD ∅
  have hturn := nextForm_turn hg hκ hC
  let k := g.nextForm C
  have habs := summable_abs_of_decay hr.le hD
  have he (p : Fin 2 → ℝ) : waveSymbol k (realMomentum p) = (formSymbol k p : ℂ) :=
    waveSymbol_real (even_of_turn hturn) habs p
  have hcont : ContinuousAt (formSymbol k) 0 := by
    have hw : ContinuousAt (waveSymbol k) 0 :=
      (waveSymbol_of_sums hr hD).1.2.1.continuousOn.continuousAt
        ((isOpen_strip (r / 2)).mem_nhds (fun i => by simpa using half_pos hr))
    have hp : Continuous (realMomentum : (Fin 2 → ℝ) → Fin 2 → ℂ) := by
      apply continuous_pi
      intro i
      exact Complex.continuous_ofReal.comp (continuous_apply i)
    have hp0 : realMomentum 0 = 0 := by ext i; simp [realMomentum]
    have hw' : ContinuousAt (waveSymbol k) (realMomentum 0) := by rwa [hp0]
    have hwc : ContinuousAt (fun p => waveSymbol k (realMomentum p)) 0 :=
      hw'.comp (hp.continuousAt (x := (0 : Fin 2 → ℝ)))
    have hcomp : ContinuousAt (fun p => (waveSymbol k (realMomentum p)).re) 0 :=
      Complex.continuous_re.continuousAt.comp hwc
    convert hcomp using 1
    ext p
    simp only [he, Complex.ofReal_re]
  have hz : formSymbol k 0 = 0 := by
    let p (t : ℝ) : Fin 2 → ℝ := ![t, 0]
    have hpc : Continuous p := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_id
      · exact continuous_const
    have hp0 : p 0 = 0 := by ext i; fin_cases i <;> rfl
    have ht : Filter.Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 (0 : Fin 2 → ℝ)) := by
      rw [← hp0]
      exact hpc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hks := hcont.tendsto.comp ht
    have hlo : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ formSymbol k (p t) := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds] with t ht htp
      have htp' : 0 < t := ht
      have hc (i : Fin 2) : |p t i| ≤ Real.pi := by
        fin_cases i
        · change |t| ≤ _
          rw [abs_of_pos htp']
          exact htp.le
        · simp [p, Real.pi_pos.le]
      have hne : p t ≠ 0 := fun e => htp'.ne' (congrFun e 0)
      have hΔ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        show 0 ≤ 2 - 2 * Real.cos (p t i) by linarith [Real.cos_le_one (p t i)]
      exact (mul_nonneg hl.le hΔ).trans (hs _ hc (latticeSymbol_ne_zero_on_cube hc hne)).1
    have hup : ∀ᶠ t in 𝓝[>] (0 : ℝ), formSymbol k (p t) ≤ B * (2 - 2 * Real.cos t) := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds] with t ht htp
      have htp' : 0 < t := ht
      have hc (i : Fin 2) : |p t i| ≤ Real.pi := by
        fin_cases i
        · change |t| ≤ _
          rw [abs_of_pos htp']
          exact htp.le
        · simp [p, Real.pi_pos.le]
      have hne : p t ≠ 0 := fun e => htp'.ne' (congrFun e 0)
      have hlap : latticeSymbol (p t) = 2 - 2 * Real.cos t := by
        simp [latticeSymbol, p, Fin.sum_univ_two]
        ring
      rw [← hlap]
      exact (hs _ hc (latticeSymbol_ne_zero_on_cube hc hne)).2.1
    have hc : Continuous fun t : ℝ => B * (2 - 2 * Real.cos t) := by fun_prop
    have huu : Filter.Tendsto (fun t : ℝ => B * (2 - 2 * Real.cos t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact le_antisymm (le_of_tendsto_of_tendsto hks huu hup)
      (le_of_tendsto_of_tendsto tendsto_const_nhds hks hlo)
  refine ⟨⟨r, l, B + D, hr, hl⟩, ⟨fun S => (hD S).trans (by linarith), hturn, ?_, ?_⟩⟩
  · intro p hp
    by_cases h0 : p = 0
    · subst p
      simp [k, hz, latticeSymbol]
    · obtain ⟨h₁, h₂, _⟩ := hs p hp (latticeSymbol_ne_zero_on_cube hp h0)
      refine ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [hD₀]) ?_)⟩
      exact Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (p i)]
  · intro p hp
    by_cases h0 : p = 0
    · subst p
      simp [k, hz, latticeSymbol]
    · exact ((hs p hp (latticeSymbol_ne_zero_on_cube hp h0)).2.2).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hD₀]) (sq_nonneg _))

end SigmaModel.DriftFiniteSide
