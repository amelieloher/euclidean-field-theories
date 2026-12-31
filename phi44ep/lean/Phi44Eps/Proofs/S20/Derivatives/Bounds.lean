module

public import Phi44Eps.Statements.S20.ChainStatements
public import Phi44Eps.Proofs.S20.Derivatives.Pathwise
import Phi44Eps.Proofs.S20.Derivatives.Cumulant
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.CutSize
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Lower
import Phi44Eps.Proofs.S20.Tangent.Bound
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Kernel
import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Transfer
import Phi44Eps.Proofs.S20.Weights.Truncated

/-!
# The bounds that enter the derivatives of the mean cubic function

Paper `paper/phi44eps.tex`, lines 8917, 9237, 9253. In the setting of Section 20 all bounds of the structure `PathBounds` hold with the constant `Ξ^C` (`eventually_pathBounds`). The size of the square (e.lower.usize) is the only hypothesis.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerKernel MovingWeights

variable {B : LowerBlock}

/-- A matrix that is bounded by a convolution with a finite moment, on a slowly varying function. -/
private theorem mulVec_le (hr : 0 < B.r₀) {A : B.Mat} {q P v : B.Fld} {r C : ℝ} (hr0 : 0 < r) (hrr : r ≤ B.r₀) (hA : ∀ x y, |A x y| ≤ q (x - y)) (hq : ∑ x, q x * wt r x ^ 10 ≤ C)
    (hP : Slow B 10 P) (hv : ∀ x, |v x| ≤ P x) (x : TorusSite B.N) : |(A *ᵥ v) x| ≤ C * P x := by
  calc |(A *ᵥ v) x| ≤ ∑ a, |A x a| * |v a| := by
        rw [Matrix.mulVec, dotProduct]
        exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun a _ => abs_mul _ _)
    _ ≤ ∑ a, q (x - a) * wt r (x - a) ^ 10 * P x := by
        refine sum_le_sum fun a _ => ?_
        have h1 : P a ≤ P x * wt r (x - a) ^ 10 := by
          refine (hP.le a x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos hr _).le ?_ 10) (hP.pos x).le)
          rw [wt_sub_comm _ a x]
          exact wt_anti hr0 hrr _
        refine (mul_le_mul (hA x a) ((hv a).trans h1) (abs_nonneg _) ((abs_nonneg _).trans (hA x a))).trans_eq (by ring)
    _ = (∑ z, q z * wt r z ^ 10) * P x := by
        rw [← sum_mul]
        congr 1
        exact (Equiv.subLeft x).sum_comp fun z => q z * wt r z ^ 10
    _ ≤ _ := mul_le_mul_of_nonneg_right hq (hP.pos x).le

private theorem response_sub (r : ℝ) (h h' v : B.Fld) (z : TorusSite B.N) :
    ((chainResponse B.N B.ε B.g B.lam r h' - chainResponse B.N B.ε B.g B.lam r h) *ᵥ v) z = alphaExp B.ε * cutMass B.ε r *
      ∑ x, torusSmoothingKernel B.N r (z - x) * ∑ y, (fieldCov (torusCutLaw B.N B.ε B.g B.lam r h') x y - fieldCov (torusCutLaw B.N B.ε B.g B.lam r h) x y) * v y := by
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, chainResponse, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_sub_distrib, sum_mul]
  exact sum_congr rfl fun x _ => by ring

private theorem absorb {Ξ k C : ℝ} (hΞ : 2 ≤ Ξ) (hk : 0 ≤ k) (h : 2 * k ≤ C) : k ≤ Ξ ^ C :=
  (le_rpow_self hΞ hk).trans (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hΞ) h)

private theorem exists_total {a b c d e f g : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) :
    ∃ T : ℝ, 0 < T ∧ a ≤ T ∧ b ≤ T ∧ c ≤ T ∧ d ≤ T ∧ e ≤ T ∧ f ≤ T ∧ g ≤ T :=
  ⟨a + b + c + d + e + f + g, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem exists_eps {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    ∃ T : ℝ, 0 < T ∧ T ≤ a ∧ T ≤ b ∧ T ≤ c ∧ T ≤ d ∧ T ≤ e ∧ T ≤ f := by
  refine ⟨min a (min b (min c (min d (min e f)))), by positivity, ?_⟩
  simpa only [le_min_iff] using le_refl (min a (min b (min c (min d (min e f)))))

/-- **All bounds in the setting of the section.** -/
theorem eventually_pathBounds (hsq : Phi44Eps.LowerSquareSize.Stmt) : ForLowerConstants fun S G => ForLowerBlocks S G fun C B => 2 ≤ B.Ξ ∧ PathBounds B (B.Ξ ^ C) := by
  obtain ⟨Cq, hCq, hq⟩ := hsq
  obtain ⟨Ck, hCk, hk⟩ := lowerKernels 16 0
  obtain ⟨Cd, hCd, hd⟩ := cutKernelSize
  filter_upwards [eventually_facts, tangentFlowBound] with Cw h1 h4 G
  refine ((h1 G).and (h4 G)).mono fun S _ h => ?_
  obtain ⟨⟨hS, c, C, ε₁, hc, hC, hε₁, h1⟩, h4⟩ := h
  obtain ⟨Cf, hCf, h4⟩ := h4 10
  obtain ⟨A, hA, hcov⟩ := smooth_cov_sub_le hc C
  obtain ⟨Cr, hCr, hsize⟩ := exists_size G (C := C) hc 2
  obtain ⟨T, hT0, t₁, t₂, t₃, t₄, t₅, t₆, t₇⟩ := exists_total (show 0 < 2 * Cq by positivity) (show 0 < Ck + 2 * 64 by positivity) (show 0 < 2 * Cd by positivity)
    (show 0 < 2 * Cf by positivity) (show 0 < 2 * (2 * A) by positivity) (show 0 < 2 * (Cr * 2 ^ 2) by positivity) (show 0 < 2 * C by positivity)
  refine ⟨T, hT0, fun cΞ hcΞ => ?_⟩
  obtain ⟨e₁, he₁, hq⟩ := hq cΞ hcΞ
  obtain ⟨e₂, he₂, hk⟩ := hk cΞ hcΞ
  obtain ⟨e₃, he₃, h4⟩ := h4 cΞ hcΞ
  obtain ⟨e, he0, l₁, l₂, l₃, l₄, l₅, l₆⟩ := exists_eps hε₁ he₁ he₂ he₃ one_pos (show (0 : ℝ) < 2 ^ (-cΞ⁻¹) by positivity)
  refine ⟨e, he0, fun B R hBc hB => ?_⟩
  have hF := h1 B R (hB.mono l₁)
  obtain ⟨hlen, hside⟩ := hB.lengths hS l₅
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hα := alpha_bounds hε hF.ε_le
  replace hq := hq B hBc hε (hB.ε_lt.trans_le l₂) hlen hside
  replace hk := hk B hBc hε (hB.ε_lt.trans_le l₃) hlen hside
  replace h4 := h4 B R hBc (hB.mono l₄)
  have hΞ : 2 ≤ B.Ξ := two_le_Ξ (hBc ▸ hcΞ) hε (hBc ▸ hB.ε_lt.le.trans l₆)
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  have hΞ1 : 1 ≤ B.Ξ := one_le_two.trans hΞ
  have hE1 : 1 ≤ B.Ξ ^ T := Real.one_le_rpow hΞ1 hT0.le
  have hE0 : 0 < B.Ξ ^ T := one_pos.trans_le hE1
  have hneg (t : ℝ) (ht : 0 ≤ t) : (-1 : ℝ) ≤ t := by linarith
  have hlen0 : B.len 0 = B.r₀ := by rw [LowerBlock.len, neg_zero, Real.exp_zero, mul_one]
  have hle (t : ℝ) (ht : 0 ≤ t) : B.len t ≤ B.r₀ := hlen0 ▸ len_anti hr ht
  have hslow (t : ℝ) (ht : 0 ≤ t) {P : B.Fld} (h : Slow B 5 P) (x a : TorusSite B.N) : P x ≤ P a * wt (B.len t) (x - a) ^ 5 :=
    (h.le x a).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos hr _).le (wt_anti (B.len_pos hr t) (hle t ht) _) 5) (h.pos a).le)
  refine ⟨hΞ, ?_⟩
  constructor
  case ε_pos => exact hε
  case ε_le => exact hF.ε_le
  case param => exact hF.param
  case r_pos => exact hr
  case one_le => exact hE1
  case flow =>
    intro s t h0 hst ht p hp U hU P v hP hv x
    obtain ⟨q, hq, h4⟩ := h4 s t (hneg s h0) hst ht
    have h5 := (h4 p hp U hU).1
    exact (mulVec_le hr (B.len_pos hr s) (hle s h0) (fun x y => (abs_of_nonneg (h5 x y).1).trans_le (h5 x y).2) hq hP hv x).trans
      (mul_le_mul_of_nonneg_right (absorb hΞ hCf.le t₄) (hP.pos x).le)
  case cov =>
    intro t h0 ht h h' v P P' hP hP' hδ hv x
    have h5 := hcov S G B R hF t ⟨hneg t h0, ht⟩ h h' v P P' hP.pos (hslow t h0 hP) hP'.pos (hslow t h0 hP') hδ hv x
    have hd0 := hF.d_pos t
    have hPP : 0 < P x * P' x := mul_pos (hP.pos x) (hP'.pos x)
    have hL := Real.rpow_pos_of_pos (B.len_pos hr t) (3 * (1 + B.α) / 2)
    have hα0 : 0 ≤ alphaExp B.ε := by have := hα.1; change 0 ≤ B.α; linarith
    have hα2 : alphaExp B.ε ≤ 2 := by have := hα.2; change B.α ≤ 2; linarith
    rw [response_sub, abs_mul, abs_of_nonneg (mul_nonneg hα0 (show 0 ≤ cutMass B.ε (B.len t) from hd0.le))]
    calc _ ≤ 2 * B.d t * (A * B.len t ^ (3 * (1 + B.α) / 2) * (P x * P' x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hα2 hd0.le) h5 (abs_nonneg _) (by positivity)
      _ = 2 * A * (B.d t * B.len t ^ (3 * (1 + B.α) / 2)) * (P x * P' x) := by ring
      _ ≤ _ := by
          have := absorb hΞ (by positivity) t₅
          gcongr
  case fker =>
    intro t h0 ht P v hP hv x
    have hl1 : 1 ≤ B.len t := hF.one_le t ⟨hneg t h0, ht⟩
    have hl := B.len_pos hr t
    have h5 := (hk t t h0 le_rfl ht).1
    have h6 (z : TorusSite B.N) : |B.fKer t z| ≤ B.Ξ ^ Ck * B.len t ^ (-3 : ℝ) * (wt (B.len t) z ^ (10 + 6))⁻¹ := by
      refine le_trans ?_ ((h5 z).trans_eq (div_eq_mul_inv _ _))
      have h7 : 0 ≤ B.len t * B.gradAt (B.kKer t) z := mul_nonneg hl.le (Real.sqrt_nonneg _)
      linarith [abs_nonneg (B.kKer t z)]
    have h7 := wsum_le_of_abs_le hl1 10 (by positivity) h6
    have e : B.Ξ ^ Ck * B.len t ^ (-3 : ℝ) * (64 * B.len t ^ 3) = B.Ξ ^ Ck * 64 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hl.le, Real.rpow_natCast]
      field_simp
    refine (mulVec_le (q := fun z => |B.fKer t z|) hr hl (hle t h0) (fun x y => le_rfl) h7 hP hv x).trans (mul_le_mul_of_nonneg_right ?_ (hP.pos x).le)
    have h8 : (64 : ℝ) ≤ B.Ξ ^ (2 * 64 : ℝ) := absorb hΞ (by norm_num) le_rfl
    calc _ ≤ B.Ξ ^ Ck * B.Ξ ^ (2 * 64 : ℝ) := by
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h8 (by positivity))
          exact Eq.trans (by ring) e
      _ = B.Ξ ^ (Ck + 2 * 64) := (Real.rpow_add hΞ0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hΞ1 t₂
  case mass => exact fun t => (hF.mass_le t).trans (absorb hΞ hC.le t₇)
  case column =>
    intro a y
    have hr1 : 1 ≤ B.r₀ := hlen0 ▸ hF.one_le 0 ⟨by norm_num, LowerIdentity.last_nonneg hε⟩
    obtain ⟨h5, -, -, h6⟩ := hd B.N B.ε ⟨hε.le, hF.ε_le⟩ (B.len 0) (hlen0 ▸ hr1)
    have hd0 := hF.d_pos 0
    have h7 := h6 (hlen0 ▸ hside) (a - y)
    rw [Pi.smul_apply, smul_eq_mul, cutColumn, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hd0.le) (h5 _))]
    have hL : 0 ≤ B.lZero (a - y) := ((slow_lZero hε hF.ε_le hr y).pos a).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (absorb hΞ hCd.le t₃) hL)
    refine (mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 hd0.le)).trans_eq ?_
    rw [hlen0]
    change (B.d 0)⁻¹ * (Cd * cutMass B.ε B.r₀ * B.lZero (a - y)) = _
    have e : cutMass B.ε B.r₀ = B.d 0 := by rw [LowerBlock.d, hlen0]
    rw [e]
    field_simp
  case square =>
    intro t ht
    obtain ⟨f1, f0, f2⟩ := hq t ht
    have hl := B.len_pos hr t
    refine ⟨f1, fun k x => ?_⟩
    have hρ : 0 < B.ρ t k x := one_pos.trans_le (one_le_rho hr t k x)
    have h9 : B.Ξ ^ Cq * B.Ξ ^ Cq ≤ B.Ξ ^ T := by
      rw [← Real.rpow_add hΞ0]
      exact Real.rpow_le_rpow_of_exponent_le hΞ1 (by linarith)
    have h10 : B.Ξ ^ Cq ≤ B.Ξ ^ T := Real.rpow_le_rpow_of_exponent_le hΞ1 (by linarith)
    refine ⟨?_, (f2 k x).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 hε.le) (sq_nonneg _))⟩
    refine (mul_le_mul f0 (f2 k x).1 (abs_nonneg _) (by positivity)).trans ?_
    have e : B.len t ^ (3 - B.α) * B.len t ^ (-((3 - B.α) / 2)) = B.len t ^ ((3 - B.α) / 2) := by
      rw [← Real.rpow_add hl]
      congr 1
      ring
    calc _ = B.Ξ ^ Cq * B.Ξ ^ Cq * B.ε * (B.len t ^ (3 - B.α) * B.len t ^ (-((3 - B.α) / 2))) * B.ρ t k x := by ring
      _ ≤ _ := by rw [e]; gcongr
  case size =>
    intro t ht k x
    obtain ⟨g1, g2⟩ := (hsize S B R hF t (hneg t ht.1) ht.2 x).1 0 (by norm_num) ht.1 k
    refine ⟨g1, g2.trans ?_⟩
    have hρ := one_le_rho hr 0 k x
    have g3 : Real.exp (-((3 - B.α) * (t - 0) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1, hα.2])
    have g4 : 1 + Real.exp (-((3 - B.α) * (t - 0) / 2)) * B.ρ 0 k x ≤ 2 * B.ρ 0 k x := by nlinarith
    have g5 : 0 ≤ 1 + Real.exp (-((3 - B.α) * (t - 0) / 2)) * B.ρ 0 k x := by positivity
    calc _ ≤ Cr * (2 * B.ρ 0 k x) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g5 g4 2) hCr.le
      _ = Cr * 2 ^ 2 * B.ρ 0 k x ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (absorb hΞ (by positivity) t₆) (sq_nonneg _)

end Phi44Eps.Proofs.CoarseDeriv
