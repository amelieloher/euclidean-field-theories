module

public import YMFlow.M2.Proofs.MaxwellSymbol.Cauchy
public import YMFlow.M2.Statements.Linear
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Torus.Torus03

/-!
# The periodisation `Σ_n 𝓘(k + 2πn)`

`Iq z = (z_0² + z_1²)/q(z) e^{-q(z)}` is the entire-off-`q = 0` extension of `Iflat`; `Rper` is the sum of
its translates by `2πn`, `n ≠ 0`. On the balls `B(k₀, 1/2)`, `k₀ ∈ [-π,π]⁴`, its terms are smooth and at
most `6 Π_α e^{-n_α²}` (summable, as in M1 `Covariance/Decay`, whose `summable_exp_int` and
`summable_exp_pi` are copied here). The real series is summable for every `k` (clause 1), splits at
`n = 0`, and is `2π`-periodic.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology

namespace YMFlow.M2.Proofs.MaxwellSymbol

open YMFlow YMFlow.M2.MaxwellSymbol

/-! ## Summability on `ℤ⁴` (copied from M1 `Covariance/Decay`) -/

theorem summable_gauss_int : Summable fun j : ℤ => Real.exp (-((j : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) (fun j => ?_)
    (Lib.Series.summable_exp_int (a := 1) one_pos)
  rw [Real.exp_le_exp, Nat.cast_natAbs, Int.cast_abs, one_mul, neg_le_neg_iff]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
    rw [← sq_abs]
    nlinarith

/-- The Gaussian weights `Π_α e^{-n_α²}`. -/
def gw (n : Pt ℤ) : ℝ := ∏ α, Real.exp (-((n α : ℝ) ^ 2))

theorem summable_gw : Summable gw := by
  have h := Lib.Series.summable_exp_pi 4 summable_gauss_int (fun _ => (Real.exp_pos _).le)
  unfold gw
  exact h

theorem gw_eq (n : Pt ℤ) : gw n = Real.exp (-∑ α, (n α : ℝ) ^ 2) := by
  rw [gw, ← Real.exp_sum, Finset.sum_neg_distrib]

/-! ## The function `Iq` -/

/-- `𝓘(z) = (z_0² + z_1²)/q(z) e^{-q(z)}` for complex `z`. -/
def Iq (z : Dir → ℂ) : ℂ := (z 0 ^ 2 + z 1 ^ 2) / qform z * Complex.exp (-qform z)

/-- `2πn` as a complex momentum. -/
def shiftN (n : Pt ℤ) : Dir → ℂ := fun i => ((2 * Real.pi * n i : ℝ) : ℂ)

/-- The terms of `Rper`. -/
def perTerm (n : Pt ℤ) (z : Dir → ℂ) : ℂ := if n = 0 then 0 else Iq (z + shiftN n)

/-- `Σ_{n ≠ 0} 𝓘(z + 2πn)`. -/
def Rper (z : Dir → ℂ) : ℂ := ∑' n : Pt ℤ, perTerm n z

theorem Iq_realK (x : Dir → ℝ) : Iq (realK x) = ((Iflat x : ℝ) : ℂ) := by
  unfold Iq Iflat qform realK
  push_cast
  rfl

theorem realK_add_shiftN (k : Dir → ℝ) (n : Pt ℤ) :
    realK k + shiftN n = realK fun i => k i + 2 * Real.pi * n i := by
  ext i
  simp [realK, shiftN]

theorem contDiff_qform {j : WithTop ℕ∞} : ContDiff ℂ j qform := by
  unfold qform
  fun_prop

theorem contDiffAt_Iq {j : WithTop ℕ∞} {w : Dir → ℂ} (hw : qform w ≠ 0) :
    ContDiffAt ℂ j Iq w := by
  have hn : ContDiff ℂ j fun z : Dir → ℂ => z 0 ^ 2 + z 1 ^ 2 := by fun_prop
  have hq := (contDiff_qform (j := j)).contDiffAt (x := w)
  exact (hn.contDiffAt.div hq hw).mul hq.neg.cexp

theorem qform_re (w : Dir → ℂ) :
    (qform w).re = ∑ i, (w i).re ^ 2 - ∑ i, (w i).im ^ 2 := by
  unfold qform
  rw [Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pow_two]

theorem norm_num_le (w : Dir → ℂ) :
    ‖w 0 ^ 2 + w 1 ^ 2‖ ≤ ∑ i, (w i).re ^ 2 + ∑ i, (w i).im ^ 2 := by
  have hs : ∀ i, ‖w i ^ 2‖ = (w i).re ^ 2 + (w i).im ^ 2 := fun i => by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]; ring
  calc ‖w 0 ^ 2 + w 1 ^ 2‖ ≤ ‖w 0 ^ 2‖ + ‖w 1 ^ 2‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [hs, hs, ← Finset.sum_add_distrib, Fin.sum_univ_four]
      nlinarith [sq_nonneg (w 2).re, sq_nonneg (w 2).im, sq_nonneg (w 3).re, sq_nonneg (w 3).im]

/-- `|𝓘(w)| ≤ 2e^{1-A}` if `A = Σ(Re w)² ≥ 4` and `Σ(Im w)² ≤ 1`. -/
theorem norm_Iq_le (w : Dir → ℂ) (hB : ∑ i, (w i).im ^ 2 ≤ 1) (hA : 4 ≤ ∑ i, (w i).re ^ 2) :
    ‖Iq w‖ ≤ 2 * Real.exp (1 - ∑ i, (w i).re ^ 2) ∧ qform w ≠ 0 := by
  set A := ∑ i, (w i).re ^ 2
  set B := ∑ i, (w i).im ^ 2
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hq : A - B ≤ ‖qform w‖ := by rw [← qform_re]; exact Complex.re_le_norm _
  have hqpos : 0 < ‖qform w‖ := by linarith
  refine ⟨?_, norm_pos_iff.1 hqpos⟩
  unfold Iq
  rw [norm_mul, norm_div, Complex.norm_exp, Complex.neg_re, qform_re]
  have h1 : ‖w 0 ^ 2 + w 1 ^ 2‖ / ‖qform w‖ ≤ 2 := by
    rw [div_le_iff₀ hqpos]
    have := norm_num_le w
    linarith
  have h2 : Real.exp (-(A - B)) ≤ Real.exp (1 - A) := Real.exp_le_exp.2 (by linarith)
  calc ‖w 0 ^ 2 + w 1 ^ 2‖ / ‖qform w‖ * Real.exp (-(A - B)) ≤ 2 * Real.exp (1 - A) := by
        gcongr
    _ = _ := rfl

theorem ball_coord {z0 z : Dir → ℂ} {r : ℝ} (hz : z ∈ ball z0 r) (i : Dir) :
    ‖z i - z0 i‖ < r := by
  rw [mem_ball, dist_eq_norm] at hz
  exact (norm_le_pi_norm (z - z0) i).trans_lt hz

theorem re_im_close {k0 : Dir → ℝ} {z : Dir → ℂ} {r : ℝ} (hz : z ∈ ball (realK k0) r) (i : Dir) :
    |(z i).re - k0 i| < r ∧ |(z i).im| < r := by
  have h := ball_coord hz i
  simp only [realK] at h
  constructor
  · have := Complex.abs_re_le_norm (z i - (k0 i : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  · have := Complex.abs_im_le_norm (z i - (k0 i : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    linarith

private lemma re_sq_ge {u k t : ℝ} (hk : |k| ≤ Real.pi) (hu : |u - k| < 1 / 2) (ht : t = 0 ∨ 1 ≤ |t|) :
    4 * t ^ 2 ≤ (u + 2 * Real.pi * t) ^ 2 := by
  rcases ht with rfl | ht
  · simp; positivity
  have hpi := Real.pi_gt_three
  have hu' : |u| ≤ Real.pi + 1 / 2 := by
    have := abs_sub_abs_le_abs_sub u k
    linarith
  have h1 : 2 * |t| ≤ |u + 2 * Real.pi * t| := by
    have h2 : |2 * Real.pi * t| ≤ |u + 2 * Real.pi * t| + |u| := by
      have := abs_sub (u + 2 * Real.pi * t) u
      simpa using this
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos] at h2
    nlinarith
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  rw [sq_abs, mul_pow, sq_abs] at h3
  linarith

/-- The bound of the terms of `Rper` on `B(k₀, 1/2)`. -/
theorem perTerm_bound {k0 : Dir → ℝ} (hk : k0 ∈ kbox) {z : Dir → ℂ}
    (hz : z ∈ ball (realK k0) (1 / 2)) (n : Pt ℤ) (hn : n ≠ 0) :
    ‖Iq (z + shiftN n)‖ ≤ 6 * gw n ∧ qform (z + shiftN n) ≠ 0 := by
  set w := z + shiftN n
  have hre : ∀ i, (w i).re = (z i).re + 2 * Real.pi * n i := fun i => by
    simp [w, shiftN]
  have him : ∀ i, (w i).im = (z i).im := fun i => by simp [w, shiftN]
  have hcl := re_im_close hz
  have hB : ∑ i, (w i).im ^ 2 ≤ 1 := by
    simp only [him]
    have : ∀ i, (z i).im ^ 2 ≤ 1 / 4 := fun i => by
      have h := (hcl i).2
      have : |(z i).im| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h.le 2
      rw [sq_abs] at this
      linarith
    rw [Fin.sum_univ_four]
    linarith [this 0, this 1, this 2, this 3]
  have hAi : ∀ i, 4 * (n i : ℝ) ^ 2 ≤ (w i).re ^ 2 := fun i => by
    rw [hre]
    refine re_sq_ge (Lib.Torus.kbox_abs hk i) (hcl i).1 ?_
    rcases eq_or_ne (n i) 0 with h | h
    · left; simp [h]
    · right; rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  set S := ∑ i, (n i : ℝ) ^ 2
  have hS : 1 ≤ S := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
    have h1 : (1 : ℝ) ≤ (n i : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(n i : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
      rw [← sq_abs]; nlinarith
    exact h1.trans (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hA : 4 * S ≤ ∑ i, (w i).re ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hAi i
  obtain ⟨h1, h2⟩ := norm_Iq_le w hB (by linarith)
  refine ⟨h1.trans ?_, h2⟩
  rw [gw_eq]
  have he : Real.exp (1 - ∑ i, (w i).re ^ 2) ≤ Real.exp 1 * Real.exp (-S) := by
    rw [← Real.exp_add, Real.exp_le_exp]; linarith
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpos := Real.exp_pos (-S)
  nlinarith

theorem perTerm_le {k0 : Dir → ℝ} (hk : k0 ∈ kbox) (n : Pt ℤ) :
    ∀ z ∈ ball (realK k0) (1 / 2), ‖perTerm n z‖ ≤ 6 * gw n := by
  intro z hz
  unfold perTerm
  split_ifs with hn
  · simp only [norm_zero]
    have : 0 ≤ gw n := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    linarith
  · exact (perTerm_bound hk hz n hn).1

theorem perTerm_contDiffOn {k0 : Dir → ℝ} (hk : k0 ∈ kbox) (n : Pt ℤ) (j : ℕ) :
    ContDiffOn ℂ j (perTerm n) (ball (realK k0) (1 / 2)) := by
  intro z hz
  unfold perTerm
  by_cases hn : n = 0
  · simp only [hn, if_true]
    exact contDiffWithinAt_const
  · simp only [hn, if_false]
    have h := contDiffAt_Iq (j := j) (perTerm_bound hk hz n hn).2
    exact (h.comp z (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt

/-- `Rper` is smooth on `B(k₀, 1/2)`. -/
theorem Rper_contDiffOn {k0 : Dir → ℝ} (hk : k0 ∈ kbox) (j : ℕ) :
    ContDiffOn ℂ j Rper (ball (realK k0) (1 / 2)) :=
  tsum_contDiffOn perTerm (fun n => 6 * gw n) (realK k0) (1 / 2) (summable_gw.mul_left 6)
    (fun n j => perTerm_contDiffOn hk n j) (fun n => perTerm_le hk n) j

/-- `|Rper| ≤ 6 Σ gw` on `B(k₀, 1/2)`. -/
theorem Rper_le {k0 : Dir → ℝ} (hk : k0 ∈ kbox) :
    ∀ z ∈ ball (realK k0) (1 / 2), ‖Rper z‖ ≤ ∑' n, 6 * gw n := fun z hz =>
  norm_tsum_le_of_bound _ _ (summable_gw.mul_left 6) fun n => perTerm_le hk n z hz

/-! ## The real series -/

theorem Iflat_nonneg (x : Dir → ℝ) : 0 ≤ Iflat x := by
  unfold Iflat
  have : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  positivity

theorem Iflat_le (x : Dir → ℝ) : Iflat x ≤ Real.exp (-∑ i, x i ^ 2) := by
  unfold Iflat
  have hs : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hr : (x 0 ^ 2 + x 1 ^ 2) / ∑ i, x i ^ 2 ≤ 1 := by
    rcases hs.eq_or_lt with h | h
    · rw [← h, div_zero]; exact zero_le_one
    · rw [div_le_one h, Fin.sum_univ_four]
      nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  calc ((x 0 ^ 2 + x 1 ^ 2) / ∑ i, x i ^ 2) * Real.exp (-∑ i, x i ^ 2) ≤
      1 * Real.exp (-∑ i, x i ^ 2) := by gcongr
    _ = _ := one_mul _

/-- Clause 1: the periodisation converges absolutely, at every real `k`. -/
theorem summable_Iflat (k : Dir → ℝ) :
    Summable fun n : Pt ℤ => Iflat fun i => k i + 2 * Real.pi * n i := by
  refine Summable.of_nonneg_of_le (fun n => Iflat_nonneg _) (fun n => (Iflat_le _).trans ?_)
    (summable_gw.mul_left (Real.exp (∑ i, k i ^ 2)))
  rw [gw_eq, ← Real.exp_add, Real.exp_le_exp]
  have hpi := Real.pi_gt_three
  have h : ∀ i, (n i : ℝ) ^ 2 - k i ^ 2 ≤ (k i + 2 * Real.pi * n i) ^ 2 := fun i => by
    have hp : 0 ≤ (Real.pi ^ 2 - 1) * (n i : ℝ) ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    nlinarith [sq_nonneg (2 * Real.pi * n i + 2 * k i)]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [Finset.sum_sub_distrib] at this
  linarith

/-- The series splits at `n = 0`. -/
theorem tsum_split (k : Dir → ℝ) :
    ∑' n : Pt ℤ, ((Iflat fun i => k i + 2 * Real.pi * n i : ℝ) : ℂ) =
      ((Iflat k : ℝ) : ℂ) + Rper (realK k) := by
  have hs : Summable fun n : Pt ℤ => ((Iflat fun i => k i + 2 * Real.pi * n i : ℝ) : ℂ) :=
    Complex.summable_ofReal.2 (summable_Iflat k)
  rw [hs.tsum_eq_add_tsum_ite 0]
  congr 1
  · simp
  · unfold Rper
    refine tsum_congr fun n => ?_
    unfold perTerm
    split_ifs
    · rfl
    · rw [realK_add_shiftN, Iq_realK]

/-- The series is `2π`-periodic in every direction. -/
theorem tsum_periodic (k : Dir → ℝ) (α : Dir) :
    ∑' n : Pt ℤ, ((Iflat fun i => (k + Pi.single α (2 * Real.pi) : Dir → ℝ) i +
      2 * Real.pi * n i : ℝ) : ℂ) =
      ∑' n : Pt ℤ, ((Iflat fun i => k i + 2 * Real.pi * n i : ℝ) : ℂ) := by
  conv_rhs => rw [← (Equiv.addRight (Pi.single α 1 : Pt ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  congr 3
  funext i
  simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

end YMFlow.M2.Proofs.MaxwellSymbol
