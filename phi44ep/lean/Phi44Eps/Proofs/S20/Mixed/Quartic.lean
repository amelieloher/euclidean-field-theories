module

public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Proofs.S20.Kernels.Weight
public import Phi44Eps.Proofs.S20.Mixed.Late
import Phi44Eps.Proofs.S5.CumulantSigns.Proof
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Periodic
import Phi44Eps.Proofs.S20.Mixed.Level
import Phi44Eps.Proofs.S20.Mixed.Unfold
import Phi44Eps.Proofs.S20.Weights.Transfer

/-!
# The quartic form tested with a function of two sites

Paper `paper/phi44eps.tex`, lines 9081–9088, in the proof of Lemma 20.11. `quad s K x M = d_s ∑ V₂(y,y',z,z') K(x-y) M(z,z')`. By (e.vol.row4) it is at most `Ξ^C e^{-(t-s)} ε A` for `K = 𝒦_{s,t}`, if
`|M(z,z')| ≤ A r_s^{-(3+α)} (1+|x-z|/r_s)^{20} (1+|x-z'|/r_s)^{20}` (`quad_le`), and it vanishes if `M(z,z')` depends on `z-z'` only (`quad_translate`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LongWave

open MovingWeights LowerKernel

variable {S : StaticConstants} {G : GoodTorusConstants} {c C c₁ D : ℝ} {B : LowerBlock} {R : ℝ}

/-- `d_s ∑ V₂(y,y',z,z') K(x-y) M(z,z')`. -/
@[expose] noncomputable def quad (B : LowerBlock) (s : ℝ) (K : B.Fld) (x : TorusSite B.N) (M : TorusSite B.N → TorusSite B.N → ℝ) : ℝ :=
  B.d s * ∑ y, ∑ y', ∑ z, ∑ z', signedCumulant (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) ![y, y', z, z'] * (K (x - y) * M z z')

theorem quad_eq (s : ℝ) (K : B.Fld) (x : TorusSite B.N) (M : TorusSite B.N → TorusSite B.N → ℝ) : quad B s K x M =
    B.d s * ∑ p : PinnedFamily (TorusSite B.N) 4, signedCumulant (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) p.1 * ∑ y, K (x - y) * M (p.1 2 + y) (p.1 3 + y) := by
  rw [quad, sum_quartic fun y z z' => K (x - y) * M z z']

theorem quartic_eq_quad (s : ℝ) (K : B.Fld) (x : TorusSite B.N) (b b' : B.Fld) : B.quartic s (fun y => K (x - y)) b b' = quad B s K x fun z z' => b z * b' z' := by
  simp only [LowerBlock.quartic, quad, mul_assoc]

theorem quad_add (s : ℝ) (K : B.Fld) (x : TorusSite B.N) (M M' : TorusSite B.N → TorusSite B.N → ℝ) : quad B s K x (fun z z' => M z z' + M' z z') = quad B s K x M + quad B s K x M' := by
  simp only [quad, mul_add, sum_add_distrib]

theorem quad_const_mul (s : ℝ) (K : B.Fld) (x : TorusSite B.N) (a : ℝ) (M : TorusSite B.N → TorusSite B.N → ℝ) : quad B s K x (fun z z' => a * M z z') = a * quad B s K x M := by
  simp only [quad, mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
  ring

/-- A function of `z - z'` does not contribute, because `K` has the sum zero (line 9088). -/
theorem quad_translate (s : ℝ) {K : B.Fld} (hK : ∑ x, K x = 0) (x : TorusSite B.N) (a : B.Fld) : quad B s K x (fun z z' => a (z - z')) = 0 := by
  have h1 : ∑ y, K (x - y) = 0 := by rw [← hK]; exact (Equiv.subLeft x).sum_comp K
  rw [quad_eq]
  simp only [add_sub_add_right_eq_sub, ← sum_mul, h1, zero_mul, mul_zero, sum_const_zero]

/-- `V₂ ≥ 0`. -/
private theorem cumulant_nonneg (h : Late S G c C c₁ D B R) {r : ℝ} (hr : 0 < r) (v : Fin 4 → TorusSite B.N) : 0 ≤ signedCumulant (torusCutLaw B.N B.ε B.g B.lam r 0) v := by
  have h1 : 0 ≤ signedCumulant (torusCutLawTop B.N B.ε B.g B.lam (.ofReal r) 0) v :=
    ((cumulantSigns (TorusSite B.N) B.g (Fin 4) v (by decide) (by decide)).1 (-B.lam) _ h.param (((interactionIncreases B.ε ⟨h.ε_pos.le, h.ε_le⟩ B.lam).2.2 B.N).1 _ (ENNReal.ofReal_pos.2 hr))).2
  have e1 : torusCutLawTop B.N B.ε B.g B.lam (.ofReal r) 0 = torusCutLaw B.N B.ε B.g B.lam r 0 := by
    simp only [torusCutLawTop, torusCutKernelTop, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hr.le]
  rwa [e1] at h1

private theorem norm_le_diam {N : ℕ} (x : Fin 4 → TorusSite N) (i j : Fin 4) : torusNorm (x i - x j) ≤ torusDiam x :=
  le_ciSup (f := fun p : Fin 4 × Fin 4 => torusNorm (x p.1 - x p.2)) (Set.finite_range _).bddAbove (i, j)

/-- The sum over the site `y` with the weights. -/
private theorem inner_le {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) {K : B.Fld} {x : TorusSite B.N} {M : TorusSite B.N → TorusSite B.N → ℝ} (hM : ∀ z z', |M z z'| ≤ A * (wt r (x - z) ^ 20 * wt r (x - z') ^ 20))
    (p : PinnedFamily (TorusSite B.N) 4) : |∑ y, K (x - y) * M (p.1 2 + y) (p.1 3 + y)| ≤ A * wsum r 40 K * (1 + torusDiam p.1 / r) ^ 40 := by
  have h0 : p.1 0 = 0 := p.2 0 rfl
  have hw (i : Fin 4) (y : TorusSite B.N) : wt r (x - (p.1 i + y)) ≤ wt r (x - y) * (1 + torusDiam p.1 / r) := by
    have h1 := wt_add_le hr (x - y) (-(p.1 i))
    have h2 : wt r (-(p.1 i)) ≤ 1 + torusDiam p.1 / r := by
      have h3 := norm_le_diam p.1 i 0
      rw [h0, sub_zero] at h3
      rw [wt_neg, wt]
      gcongr
    rw [show x - y + -(p.1 i) = x - (p.1 i + y) by abel] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (wt_pos hr _).le)
  have hW : 0 ≤ 1 + torusDiam p.1 / r := by
    have h3 := (LowerKernel.torusNorm_nonneg _).trans (norm_le_diam p.1 0 0)
    positivity
  have h4 : wsum r 40 K = ∑ y, |K (x - y)| * wt r (x - y) ^ 40 := ((Equiv.subLeft x).sum_comp fun y => |K y| * wt r y ^ 40).symm
  rw [h4, mul_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  calc |K (x - y)| * |M (p.1 2 + y) (p.1 3 + y)| ≤ |K (x - y)| * (A * ((wt r (x - y) * (1 + torusDiam p.1 / r)) ^ 20 * (wt r (x - y) * (1 + torusDiam p.1 / r)) ^ 20)) := by
        refine mul_le_mul_of_nonneg_left ((hM _ _).trans (mul_le_mul_of_nonneg_left ?_ hA)) (abs_nonneg _)
        exact mul_le_mul (pow_le_pow_left₀ (wt_pos hr _).le (hw 2 y) 20) (pow_le_pow_left₀ (wt_pos hr _).le (hw 3 y) 20) (pow_nonneg (wt_pos hr _).le _)
          (pow_nonneg (mul_nonneg (wt_pos hr _).le hW) _)
    _ = _ := by ring

/-- `∑ |𝒦_{s,t}(x)| (1+|x|/r_s)^{94} ≤ 64 Ξ^D e^{-2(t-s)}`. -/
theorem ker_weighted (h : Late S G c C c₁ D B R) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) {M : ℕ} (hM : M ≤ 94) :
    wsum (B.len s) M (B.op (B.symKer s t)) ≤ 64 * (B.Ξ ^ D * Real.exp (-(2 * (t - s)))) := by
  have hl := B.len_pos h.r_pos s
  have hl1 : 1 ≤ B.len s := h.one_le s ⟨by linarith, hst.trans ht⟩
  have hΞ : 0 < B.Ξ ^ D := Real.rpow_pos_of_pos (by linarith [h.two_le]) _
  have hr3 : 0 < B.len s ^ (-3 : ℝ) := Real.rpow_pos_of_pos hl _
  have h3 : B.len s ^ (-3 : ℝ) = (B.len s ^ 3)⁻¹ := by rw [Real.rpow_neg hl.le]; norm_cast
  refine (wsum_mono_pow hl hM _).trans ((wsum_le_of_abs_le hl1 94 (B := B.Ξ ^ D * Real.exp (-(2 * (t - s))) * B.len s ^ (-3 : ℝ)) (by positivity) fun x => ?_).trans_eq ?_)
  · have h1 := (h.kernels s t hs hst ht).1 x
    have h2 : 0 ≤ B.len s * B.gradAt (B.op (B.symCov s t)) x := mul_nonneg hl.le (Real.sqrt_nonneg _)
    rw [div_eq_mul_inv] at h1
    exact le_trans (by linarith [abs_nonneg (B.op (B.symCov s t) x)]) h1
  · rw [h3]
    field_simp

private theorem exists_weight (hc : 0 < c₁) : ∃ W : ℝ, 0 < W ∧ ∀ y : ℝ, 0 ≤ y → (1 + y) ^ 40 ≤ W * Real.exp (c₁ * y) :=
  ⟨_, by positivity, fun _ hy => one_add_pow_le_exp 40 hc hy⟩

/-- (e.vol.row4) with a polynomial weight. -/
private theorem row_le {W : ℝ} (hW : 0 < W) (hexp : ∀ y : ℝ, 0 ≤ y → (1 + y) ^ 40 ≤ W * Real.exp (c₁ * y)) (h : Late S G c C c₁ D B R) {s : ℝ} (hs : s ∈ Set.Icc 0 B.last) :
    ∑ p : PinnedFamily (TorusSite B.N) 4, signedCumulant (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) p.1 * (1 + torusDiam p.1 / B.len s) ^ 40 ≤ W * (D * B.ε * B.len s ^ (3 + 2 * B.α)) := by
  have hl := B.len_pos h.r_pos s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.cumulant s hs) hW.le)
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  have h2 := hexp _ (div_nonneg ((LowerKernel.torusNorm_nonneg _).trans (norm_le_diam p.1 0 0)) hl.le)
  rw [← mul_div_assoc] at h2
  refine (mul_le_mul_of_nonneg_left h2 (cumulant_nonneg h hl p.1)).trans_eq ?_
  rw [mul_left_comm, mul_comm (signedCumulant _ _)]

private theorem quad_le_aux {W A : ℝ} (hW : 0 < W) (hexp : ∀ y : ℝ, 0 ≤ y → (1 + y) ^ 40 ≤ W * Real.exp (c₁ * y)) (h : Late S G c C c₁ D B R) {s : ℝ} (hs : s ∈ Set.Icc 0 B.last) (hA : 0 ≤ A) (K : B.Fld)
    {x : TorusSite B.N} {M : TorusSite B.N → TorusSite B.N → ℝ} (hM : ∀ z z', |M z z'| ≤ A * (wt (B.len s) (x - z) ^ 20 * wt (B.len s) (x - z') ^ 20)) :
    |quad B s K x M| ≤ B.d s * (A * wsum (B.len s) 40 K * (W * (D * B.ε * B.len s ^ (3 + 2 * B.α)))) := by
  have hl := B.len_pos h.r_pos s
  have hd := h.d_pos s
  rw [quad_eq, abs_mul, abs_of_pos hd]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left (row_le hW hexp h hs) (mul_nonneg hA (wsum_nonneg hl 40 K)))) hd.le
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have hV := cumulant_nonneg h hl p.1
  rw [abs_mul, abs_of_nonneg hV]
  refine (mul_le_mul_of_nonneg_left (inner_le hl hA hM p) hV).trans_eq ?_
  rw [mul_left_comm]

private theorem quad_arith {d r₁ r₂ C D W X ε A w : ℝ} (hC : 0 < C) (hD : 0 < D) (hW : 0 < W) (hX : 0 < X) (hε : 0 < ε) (hA : 0 ≤ A) (hw0 : 0 ≤ w) (hw : w ≤ 64 * X) (h : d * r₁ * r₂ ≤ C) :
    d * (A * r₁ * w * (W * (D * ε * r₂))) ≤ (1 + C * D * W * 64) * (X * ε * A) := by
  calc _ = (d * r₁ * r₂) * (W * D * ε * A * w) := by ring
    _ ≤ C * (W * D * ε * A * (64 * X)) := by gcongr
    _ = (C * D * W * 64) * (X * ε * A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **The bound of the quartic form** (line 9083). -/
theorem exists_quad_le (hc₁ : 0 < c₁) (hC : 0 < C) (hD : 1 ≤ D) : ∃ E : ℝ, 1 ≤ E ∧ ∀ (S : StaticConstants) (G : GoodTorusConstants) (c : ℝ) (B : LowerBlock) (R : ℝ), Late S G c C c₁ D B R → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last →
    ∀ (x : TorusSite B.N) (M : TorusSite B.N → TorusSite B.N → ℝ) (A : ℝ), 0 ≤ A →
      (∀ z z', |M z z'| ≤ A * B.len s ^ (-(3 + B.α)) * (wt (B.len s) (x - z) ^ 20 * wt (B.len s) (x - z') ^ 20)) →
      |quad B s (B.op (B.symKer s t)) x M| ≤ E * (B.Ξ ^ D * Real.exp (-(2 * (t - s))) * B.ε * A) := by
  obtain ⟨W, hW, hexp⟩ := exists_weight hc₁
  have hD0 : 0 < D := one_pos.trans_le hD
  refine ⟨1 + C * D * W * 64, by linarith [show 0 < C * D * W * 64 by positivity], fun S G c B R h s t hs hst ht x M A hA hM => ?_⟩
  have hl := B.len_pos h.r_pos s
  have hΞ : 0 < B.Ξ ^ D := Real.rpow_pos_of_pos (by linarith [h.two_le]) _
  have hp : 0 < B.len s ^ (-(3 + B.α)) := Real.rpow_pos_of_pos hl _
  have h3 : B.d s * B.len s ^ (-(3 + B.α)) * B.len s ^ (3 + 2 * B.α) ≤ C := by
    rw [mul_assoc, ← Real.rpow_add hl, show -(3 + B.α) + (3 + 2 * B.α) = B.α by ring]
    exact h.mass_le s
  exact (quad_le_aux hW hexp h ⟨hs, hst.trans ht⟩ (mul_nonneg hA hp.le) _ hM).trans
    (quad_arith hC hD0 hW (mul_pos hΞ (Real.exp_pos _)) h.ε_pos hA (wsum_nonneg hl 40 _) (ker_weighted h hs hst ht (by norm_num)) h3)

end Phi44Eps.Proofs.LongWave
