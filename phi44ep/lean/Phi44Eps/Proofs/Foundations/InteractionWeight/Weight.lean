module

public import Phi44Eps.Statements.Foundations.FndB.LatticeDynamics
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FinCases

/-!
# The weight of the dynamics and the interaction

The target is `interactionWeight` (`paper/phi44eps.tex`, e.vol.weight, line 5668). By (e.ferro.kernels) the interaction `-A(0,x)` is comparable to `|x|^{-3-α}`, and
`|x| ≤ 1 + |x| ≤ 2|x|` for `x ≠ 0`. For the convolution, one of `1 + |x|` and `1 + |x-y|` is at least `(1 + |y|)/2`, so
`ϱ(x) ϱ(x-y) ≤ 32 ϱ(y) (ϱ(x) + ϱ(x-y))`. The weight is at most `(1+|x|)^{-9/2}`, which is summable.
-/

public section

open Set

namespace Phi44Eps.Proofs

namespace DynWeight

theorem siteNorm_nonneg (x : Site) : 0 ≤ siteNorm x := norm_nonneg _

private theorem siteNorm_neg (x : Site) : siteNorm (-x) = siteNorm x := by simp [siteNorm_eq]

private theorem siteNorm_le_add_sub (x y : Site) : siteNorm y ≤ siteNorm x + siteNorm (x - y) := by
  have h : siteToSpace y = siteToSpace x - siteToSpace (x - y) := by
    ext k
    simp [siteToSpace]
  unfold siteNorm
  rw [h]
  exact norm_sub_le _ _

private theorem abs_coord_le (x : Site) (k : Fin 3) : |(x k : ℝ)| ≤ siteNorm x := by
  rw [siteNorm_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => (x k : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k))

theorem one_le_siteNorm {x : Site} (hx : x ≠ 0) : 1 ≤ siteNorm x := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  refine le_trans ?_ (abs_coord_le x k)
  exact_mod_cast Int.one_le_abs hk

theorem dynamicsWeight_pos (ε : ℝ) (x : Site) : 0 < dynamicsWeight ε x :=
  Real.rpow_pos_of_pos (by linarith [siteNorm_nonneg x]) _

/-! ### Summability -/

private noncomputable def lineWeight (n : ℤ) : ℝ := (1 + |(n : ℝ)|) ^ (-(3 / 2) : ℝ)

private theorem lineWeight_nonneg (n : ℤ) : 0 ≤ lineWeight n := by
  unfold lineWeight
  positivity

private theorem summable_lineWeight : Summable lineWeight := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => |(n : ℝ)| ^ (-(3 / 2) : ℝ)) (Real.summable_abs_int_rpow (by norm_num)) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  have hn' : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  rw [Real.norm_of_nonneg (lineWeight_nonneg n)]
  exact Real.rpow_le_rpow_of_nonpos hn' (by linarith) (by norm_num)

/-- `∑ (1+|x|)^{-9/2} < ∞` on `ℤ³`. -/
private theorem summable_majorant : Summable fun x : Site => (1 + siteNorm x) ^ (-(9 / 2) : ℝ) := by
  have h := (summable_lineWeight.mul_of_nonneg (summable_lineWeight.mul_of_nonneg summable_lineWeight lineWeight_nonneg lineWeight_nonneg)
    lineWeight_nonneg fun p => mul_nonneg (lineWeight_nonneg _) (lineWeight_nonneg _)).comp_injective
      (i := fun m : Site => (m 0, m 1, m 2)) (by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    funext i
    fin_cases i
    · exact hab.1
    · exact hab.2.1
    · exact hab.2.2)
  refine Summable.of_nonneg_of_le (fun x => Real.rpow_nonneg (by linarith [siteNorm_nonneg x]) _) (fun x => ?_) h
  have hpos : 0 < 1 + siteNorm x := by linarith [siteNorm_nonneg x]
  have hk (k : Fin 3) : (1 + siteNorm x) ^ (-(3 / 2) : ℝ) ≤ lineWeight (x k) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [abs_coord_le x k]) (by norm_num)
  have h0 : 0 ≤ (1 + siteNorm x) ^ (-(3 / 2) : ℝ) := by positivity
  calc (1 + siteNorm x) ^ (-(9 / 2) : ℝ)
      = (1 + siteNorm x) ^ (-(3 / 2) : ℝ) * ((1 + siteNorm x) ^ (-(3 / 2) : ℝ) * (1 + siteNorm x) ^ (-(3 / 2) : ℝ)) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        norm_num
    _ ≤ lineWeight (x 0) * (lineWeight (x 1) * lineWeight (x 2)) :=
        mul_le_mul (hk 0) (mul_le_mul (hk 1) (hk 2) h0 (lineWeight_nonneg _)) (mul_nonneg h0 h0) (lineWeight_nonneg _)

private theorem dynamicsWeight_le {ε : ℝ} (hε : 0 ≤ ε) (x : Site) : dynamicsWeight ε x ≤ (1 + siteNorm x) ^ (-(9 / 2) : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [siteNorm_nonneg x]) (by rw [alphaExp]; linarith)

theorem summable_dynamicsWeight {ε : ℝ} (hε : 0 ≤ ε) : Summable (dynamicsWeight ε) :=
  Summable.of_nonneg_of_le (fun x => (dynamicsWeight_pos ε x).le) (dynamicsWeight_le hε) summable_majorant

/-! ### The convolution -/

private theorem two_rpow_le {s : ℝ} (hs : s ≤ 5) : (2 : ℝ) ^ s ≤ 32 := by
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two hs).trans (le_of_eq ?_)
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- `b^{-s} ≤ 32 d^{-s}` for `d ≤ 2b`. -/
private theorem rpow_neg_le {b d s : ℝ} (hb : 0 < b) (hd : 0 < d) (hs0 : 0 ≤ s) (hs : s ≤ 5) (h : d ≤ 2 * b) : b ^ (-s) ≤ 32 * d ^ (-s) := by
  have h1 := Real.rpow_le_rpow_of_nonpos hd h (neg_nonpos.2 hs0)
  rw [Real.mul_rpow zero_le_two hb.le] at h1
  have h2 : (2 : ℝ) ^ s * 2 ^ (-s) = 1 := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  calc b ^ (-s) = 2 ^ s * (2 ^ (-s) * b ^ (-s)) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ 32 * d ^ (-s) := mul_le_mul (two_rpow_le hs) h1 (by positivity) (by norm_num)

private theorem weight_mul_le {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (x y : Site) :
    dynamicsWeight ε x * dynamicsWeight ε (x - y) ≤ 32 * dynamicsWeight ε y * (dynamicsWeight ε x + dynamicsWeight ε (x - y)) := by
  have h0 := siteNorm_nonneg x
  have h1 := siteNorm_nonneg y
  have h2 := siteNorm_nonneg (x - y)
  have h3 := siteNorm_le_add_sub x y
  have hs0 : 0 ≤ 3 + alphaExp ε := by rw [alphaExp]; linarith [hε.1]
  have hs : 3 + alphaExp ε ≤ 5 := by rw [alphaExp]; linarith [hε.2]
  have hp := dynamicsWeight_pos ε x
  have hq := dynamicsWeight_pos ε (x - y)
  have hr := dynamicsWeight_pos ε y
  rcases le_total (siteNorm x) (siteNorm (x - y)) with h | h
  · have hk : dynamicsWeight ε (x - y) ≤ 32 * dynamicsWeight ε y :=
      rpow_neg_le (by linarith) (by linarith) hs0 hs (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hk hp.le, mul_pos hr hq]
  · have hk : dynamicsWeight ε x ≤ 32 * dynamicsWeight ε y :=
      rpow_neg_le (by linarith) (by linarith) hs0 hs (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hk hq.le, mul_pos hr hp]

end DynWeight

open DynWeight

/-- **The weight and the interaction** (`Phi44Eps.InteractionWeight.Stmt`, e.vol.weight, line 5668). -/
theorem interactionWeight : Phi44Eps.InteractionWeight.Stmt := by
  obtain ⟨c, hc, C, h⟩ := kineticKernelBounds
  set S : ℝ := ∑' x : Site, (1 + siteNorm x) ^ (-(9 / 2) : ℝ) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun x => Real.rpow_nonneg (by linarith [siteNorm_nonneg x]) _
  have hC0 := abs_nonneg C
  refine ⟨c, S + 32 * |C| + 2048 * |C| * S, hc, fun ε hε => ?_⟩
  have hsum := summable_dynamicsWeight hε.1
  have hle : ∑' x, dynamicsWeight ε x ≤ S := hsum.tsum_le_tsum (dynamicsWeight_le hε.1) summable_majorant
  have hs0 : 0 ≤ 3 + alphaExp ε := by rw [alphaExp]; linarith [hε.1]
  have hs : 3 + alphaExp ε ≤ 5 := by rw [alphaExp]; linarith [hε.2]
  have hexp : -3 - alphaExp ε = -(3 + alphaExp ε) := by ring
  have hlow (z : Site) (hz : z ≠ 0) : c * dynamicsWeight ε z ≤ -kineticKernel ε z := by
    refine le_trans ?_ ((h ε hε).1 z hz).1
    rw [hexp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith [one_le_siteNorm hz]) (by linarith) (neg_nonpos.2 hs0)) hc.le
  have hup (z : Site) (hz : z ≠ 0) : -kineticKernel ε z ≤ 32 * |C| * dynamicsWeight ε z := by
    have h1 := one_le_siteNorm hz
    have h2 : siteNorm z ^ (-(3 + alphaExp ε)) ≤ 32 * dynamicsWeight ε z :=
      rpow_neg_le (by linarith) (by linarith) hs0 hs (by linarith)
    refine ((h ε hε).1 z hz).2.1.trans ?_
    rw [hexp]
    calc C * siteNorm z ^ (-(3 + alphaExp ε)) ≤ |C| * (32 * dynamicsWeight ε z) :=
          mul_le_mul (le_abs_self C) h2 (by positivity) hC0
      _ = _ := by ring
  refine ⟨hsum, by nlinarith [mul_nonneg hC0 hS0], fun x hx => ?_, fun y => ?_⟩
  · have hn : dynamicsWeight ε (-x) = dynamicsWeight ε x := by rw [dynamicsWeight, siteNorm_neg, dynamicsWeight]
    have h1 := hlow (-x) (neg_ne_zero.2 hx)
    have h2 := hup (-x) (neg_ne_zero.2 hx)
    rw [hn] at h1 h2
    rw [latticeInteraction, zero_sub]
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (dynamicsWeight_pos ε x).le)⟩
    nlinarith [mul_nonneg hC0 hS0]
  · have hr := dynamicsWeight_pos ε y
    have hshift : Summable fun x => dynamicsWeight ε (x - y) := (Equiv.subRight y).summable_iff.2 hsum
    have hshift' : ∑' x, dynamicsWeight ε (x - y) = ∑' x, dynamicsWeight ε x := (Equiv.subRight y).tsum_eq (dynamicsWeight ε)
    have hmaj : Summable fun x => 1024 * |C| * dynamicsWeight ε y * (dynamicsWeight ε x + dynamicsWeight ε (x - y)) :=
      (hsum.add hshift).mul_left _
    have hterm (x : Site) : 0 ≤ (if x = y then 0 else dynamicsWeight ε x * -latticeInteraction ε x y) ∧
        (if x = y then 0 else dynamicsWeight ε x * -latticeInteraction ε x y) ≤
          1024 * |C| * dynamicsWeight ε y * (dynamicsWeight ε x + dynamicsWeight ε (x - y)) := by
      have hp := dynamicsWeight_pos ε x
      have hq := dynamicsWeight_pos ε (x - y)
      split_ifs with hxy
      · exact ⟨le_rfl, by positivity⟩
      · have hz : x - y ≠ 0 := sub_ne_zero.2 hxy
        have h1 : 0 ≤ -kineticKernel ε (x - y) := le_trans (by positivity) (hlow _ hz)
        refine ⟨mul_nonneg hp.le h1, ?_⟩
        calc dynamicsWeight ε x * -kineticKernel ε (x - y)
            ≤ dynamicsWeight ε x * (32 * |C| * dynamicsWeight ε (x - y)) := mul_le_mul_of_nonneg_left (hup _ hz) hp.le
          _ = 32 * |C| * (dynamicsWeight ε x * dynamicsWeight ε (x - y)) := by ring
          _ ≤ 32 * |C| * (32 * dynamicsWeight ε y * (dynamicsWeight ε x + dynamicsWeight ε (x - y))) :=
              mul_le_mul_of_nonneg_left (weight_mul_le hε x y) (by positivity)
          _ = _ := by ring
    have hsm := Summable.of_nonneg_of_le (fun x => (hterm x).1) (fun x => (hterm x).2) hmaj
    refine ⟨hsm, (hsm.tsum_le_tsum (fun x => (hterm x).2) hmaj).trans ?_⟩
    rw [tsum_mul_left, hsum.tsum_add hshift, hshift']
    calc 1024 * |C| * dynamicsWeight ε y * (∑' x, dynamicsWeight ε x + ∑' x, dynamicsWeight ε x)
        ≤ 1024 * |C| * dynamicsWeight ε y * (S + S) := by gcongr
      _ = 2048 * |C| * S * dynamicsWeight ε y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hC0]) hr.le

end Phi44Eps.Proofs
