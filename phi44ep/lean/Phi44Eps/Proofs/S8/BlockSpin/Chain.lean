module

public import Phi44Eps.Proofs.S8.BlockSpin.Cumulant
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.S7.Bounds.KernelMoments
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S8.BlockSpin.Barrier

/-!
# The chain of inequalities for `B₁, …, B₄`

Paper `paper/phi44eps.tex`, lines 2694–2712, with `t = r/R`: `B₁(r) ≤ C g_R t^{13/2}`, `B₂(r) ≤ C g_R t^{15/4}`, `B₃(r) ≤ C g_R t²` and `r ∂_r B₄(r) ≤ C g_R t^{-1}`. The bounds hold for every set `S` of confined
points, by the number of its elements. The constants depend only on the constants of the kernel `K_r` and of `χ̄_r`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.BlockSpin

open Present

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r : ℝ}

/-- What the chain needs of the law at the lengths `r ≥ R`. -/
structure Setting (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop where
  param : IsFlowParam ε g lam
  one_le : 1 ≤ R
  finite : ∀ r, R ≤ r → cutSusceptibility ε g lam r < ⊤
  strip : ∀ r, R ≤ r → |runningMass ε g lam r - 1| ≤ 1 / 10
  rate : ∀ r, R ≤ r → alphaExp ε * runningMass ε g lam r ≤ 7 / 4
  slow : ∀ r, R ≤ r → runningCoupling ε g lam r ≤ (r / R) ^ (1 / 8 : ℝ) * runningCoupling ε g lam R

private theorem card_block_le (hR : 1 ≤ R) : (#(supBall (R / 2)) : ℝ) ≤ 64 * R ^ 3 := by
  have h1 : (#(supBall (R / 2)) : ℝ) ≤ (2 * (⌈R / 2⌉₊ : ℝ) + 1) ^ 3 := by
    have h := card_le_card (filter_subset (fun x => siteSupNorm x ≤ R / 2) (box ⌈R / 2⌉₊))
    rw [Pressure.card_box] at h
    exact_mod_cast h
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ R / 2 by linarith)
  calc _ ≤ (2 * (⌈R / 2⌉₊ : ℝ) + 1) ^ 3 := h1
    _ ≤ (4 * R) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = _ := by ring

/-- `R^{-2(3+α)}` times the block sum: the number `B_m(r)`, with `m = #S`. -/
@[expose] noncomputable def level (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (S : Finset (Fin (2 * 2))) (r : ℝ) : ℝ := norm4 ε R * blockSum ε g lam (supBall (R / 2)) S r

private theorem scaling (hR : 0 < R) (hr : 0 < r) : norm4 ε R * R ^ 3 * ((r ^ alphaExp ε) ^ 4 * r ^ (-ε)) = (r / R) ^ (6 + ε) := by
  have h1 : norm4 ε R * R ^ 3 = R ^ (-(6 + ε)) := by
    rw [norm4, ← Real.rpow_natCast, ← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
    congr 1
    unfold alphaExp
    push_cast
    ring
  have h2 : (r ^ alphaExp ε) ^ 4 * r ^ (-ε) = r ^ (6 + ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    unfold alphaExp
    push_cast
    ring
  rw [h1, h2, Real.rpow_neg hR.le, Real.div_rpow hr.le hR.le, inv_mul_eq_div]

/-- `B₁(r) ≤ C g_R t^{13/2}` (line 2700). -/
private theorem level_one (H : Setting ε g lam R) {C : ℝ} (hC : ∀ r, R ≤ r → scaledChi ε g lam r ≤ C) (i : Fin (2 * 2)) (hr : R ≤ r) :
    level ε g lam R {i} r ≤ 384 * C ^ 4 * runningCoupling ε g lam R * (r / R) ^ (13 / 2 : ℝ) := by
  have hR0 : 0 < R := one_pos.trans_le H.one_le
  have hr0 : 0 < r := hR0.trans_le hr
  have hs := (runningEquations ε g lam r H.param hr0 (H.finite r hr)).1
  have hG := (runningEquations ε g lam R H.param hR0 (H.finite R le_rfl)).1.coupling_pos
  have ht : 1 ≤ r / R := (one_le_div hR0).2 hr
  have hra : 0 < r ^ alphaExp ε := Real.rpow_pos_of_pos hr0 _
  have hχ : cutChi ε g lam r = scaledChi ε g lam r * r ^ alphaExp ε := by
    rw [scaledChi, mul_right_comm, ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero, one_mul]
  have hX : 0 ≤ scaledChi ε g lam r := mul_nonneg (Real.rpow_nonneg hr0.le _) hs.chi_pos.le
  have hX4 : scaledChi ε g lam r ^ 4 ≤ C ^ 4 := pow_le_pow_left₀ hX (hC r hr) 4
  have hN := norm4_nonneg (ε := ε) hR0
  have hE : 0 ≤ (r ^ alphaExp ε) ^ 4 * r ^ (-ε) := by positivity
  rw [level, blockSum_singleton H.param hr0 (H.finite r hr), hχ]
  calc _ = norm4 ε R * ((r ^ alphaExp ε) ^ 4 * r ^ (-ε)) * (6 * (#(supBall (R / 2)) * (scaledChi ε g lam r ^ 4 * runningCoupling ε g lam r))) := by ring
    _ ≤ norm4 ε R * ((r ^ alphaExp ε) ^ 4 * r ^ (-ε)) * (6 * (64 * R ^ 3 * (C ^ 4 * ((r / R) ^ (1 / 8 : ℝ) * runningCoupling ε g lam R)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (mul_nonneg hN hE)
        exact mul_le_mul (card_block_le H.one_le) (mul_le_mul hX4 (H.slow r hr) hs.coupling_pos.le (by positivity)) (mul_nonneg (by positivity) hs.coupling_pos.le) (by positivity)
    _ = 384 * C ^ 4 * runningCoupling ε g lam R * ((norm4 ε R * R ^ 3 * ((r ^ alphaExp ε) ^ 4 * r ^ (-ε))) * (r / R) ^ (1 / 8 : ℝ)) := by ring
    _ = 384 * C ^ 4 * runningCoupling ε g lam R * (r / R) ^ (6 + ε + 1 / 8) := by rw [scaling hR0 hr0, ← Real.rpow_add (one_pos.trans_le ht)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith [H.param.2.1])) (by positivity)

/-- The inequality of line 2694, from bounds of the sums with one point less in the block. -/
private theorem level_deriv (H : Setting ε g lam R) {D : ℝ} (hD : ∀ r : ℝ, 1 ≤ r → ∀ x, r ^ 3 * smoothingKernel r x ≤ D) {S : Finset (Fin (2 * 2))} (hS : 2 ≤ #S) {B p : ℝ}
    (hB : 0 ≤ B) (h : ∀ l ∈ S, ∀ r, R ≤ r → level ε g lam R (S.erase l) r ≤ B * (r / R) ^ p) (hr : R ≤ r) :
    ∃ d, HasDerivAt (level ε g lam R S) (r⁻¹ * d) r ∧ d ≤ 7 / 4 * (4 - #S) * level ε g lam R S r + 448 * D * B * (r / R) ^ (p - 3) := by
  have hR0 : 0 < R := one_pos.trans_le H.one_le
  have hr0 : 0 < r := hR0.trans_le hr
  have ht : 0 < r / R := div_pos hr0 hR0
  have hrun := runningEquations ε g lam r H.param hr0 (H.finite r hr)
  have hy : 0 ≤ alphaExp ε * runningMass ε g lam r := hrun.2.1.trans hrun.2.2.1
  have hκ (v : Site) : smoothingKernel r v ≤ D / r ^ 3 := by
    rw [le_div_iff₀ (pow_pos hr0 3), mul_comm]
    exact hD r (H.one_le.trans hr) v
  have hD0 : 0 ≤ D := (mul_nonneg (pow_nonneg zero_le_one 3) (FlowRunning.smoothingKernel_nonneg 1 0)).trans (hD 1 le_rfl 0)
  have hN := norm4_nonneg (ε := ε) hR0
  obtain ⟨d, h1, h2⟩ := hasDerivAt_blockSum (Q := supBall (R / 2)) H.param hr0 (H.finite r hr) hS hκ
  refine ⟨norm4 ε R * d, (h1.const_mul (norm4 ε R)).congr_deriv (mul_left_comm _ _ _), ?_⟩
  have hc : D / r ^ 3 * #(supBall (R / 2)) ≤ 64 * D * (r / R) ^ (-3 : ℝ) := by
    calc _ ≤ D / r ^ 3 * (64 * R ^ 3) := mul_le_mul_of_nonneg_left (card_block_le H.one_le) (by positivity)
      _ = _ := by
        rw [Real.rpow_neg ht.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
  have hterm (l : Fin (2 * 2)) (hl : l ∈ S) : D / r ^ 3 * #(supBall (R / 2)) * level ε g lam R (S.erase l) r ≤ 64 * D * B * (r / R) ^ (p - 3) := by
    refine (mul_le_mul hc (h l hl r hr) (mul_nonneg hN blockSum_nonneg) (by positivity)).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add ht]
    ring
  have hsum : norm4 ε R * (∑ l, if l ∈ S then D / r ^ 3 * #(supBall (R / 2)) * blockSum ε g lam (supBall (R / 2)) (S.erase l) r else blockSum ε g lam (supBall (R / 2)) S r) ≤
      (4 - #S) * level ε g lam R S r + 256 * D * B * (r / R) ^ (p - 3) := by
    have hcard : #S ≤ 4 := by simpa using card_le_univ S
    have hcard' : (#S : ℝ) ≤ 4 := by exact_mod_cast hcard
    have hcompl : ((#(univ.filter fun l => l ∉ S) : ℕ) : ℝ) = 4 - #S := by
      rw [filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin, Nat.cast_sub hcard]
      norm_num
    rw [mul_sum]
    have h3 (l : Fin (2 * 2)) : norm4 ε R * (if l ∈ S then D / r ^ 3 * #(supBall (R / 2)) * blockSum ε g lam (supBall (R / 2)) (S.erase l) r else blockSum ε g lam (supBall (R / 2)) S r) ≤
        if l ∈ S then 64 * D * B * (r / R) ^ (p - 3) else level ε g lam R S r := by
      split_ifs with hl
      · refine (hterm l hl).trans' (le_of_eq ?_)
        rw [level, mul_left_comm]
      · exact le_rfl
    refine (sum_le_sum fun l _ => h3 l).trans ?_
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcompl, filter_mem_eq_inter, univ_inter]
    have h4 : 0 ≤ 64 * D * B * (r / R) ^ (p - 3) := by positivity
    linarith [mul_le_mul_of_nonneg_right hcard' h4]
  have hsum0 : 0 ≤ (4 - #S) * level ε g lam R S r + 256 * D * B * (r / R) ^ (p - 3) := by
    refine le_trans (mul_nonneg hN (sum_nonneg fun l _ => ?_)) hsum
    split_ifs
    · exact mul_nonneg (by positivity) blockSum_nonneg
    · exact blockSum_nonneg
  calc norm4 ε R * d ≤ norm4 ε R * (alphaExp ε * runningMass ε g lam r * _) := mul_le_mul_of_nonneg_left h2 hN
    _ = alphaExp ε * runningMass ε g lam r * (norm4 ε R * _) := mul_left_comm _ _ _
    _ ≤ alphaExp ε * runningMass ε g lam r * _ := mul_le_mul_of_nonneg_left hsum hy
    _ ≤ 7 / 4 * ((4 - #S) * level ε g lam R S r + 256 * D * B * (r / R) ^ (p - 3)) := mul_le_mul_of_nonneg_right (H.rate r hr) hsum0
    _ = _ := by ring

/-- More confined points give a smaller sum (line 2701: `B₄(R) ≤ … ≤ B₁(R)`). -/
private theorem level_anti (H : Setting ε g lam R) (hr : R ≤ r) {S S' : Finset (Fin (2 * 2))} (hS : S'.Nonempty) (h : S' ⊆ S) : level ε g lam R S r ≤ level ε g lam R S' r := by
  have hR0 : 0 < R := one_pos.trans_le H.one_le
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (pairing_ne_top H.param (hR0.trans_le hr) (H.finite r hr) hS) (pairing_anti _ h 0)) (norm4_nonneg hR0)

/-- **The bounds of `B₄`** (lines 2701–2712), with an absolute constant. -/
theorem exists_level_bound : ∃ A : ℝ, 0 < A ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, Setting ε g lam R →
    level ε g lam R univ R ≤ A * runningCoupling ε g lam R ∧
    ∀ r r' : ℝ, R ≤ r → r ≤ r' → level ε g lam R univ r' - level ε g lam R univ r ≤ A * runningCoupling ε g lam R * (R / r) := by
  obtain ⟨D, hD0, hD⟩ := exists_scaledKernel_bound
  obtain ⟨_, _, C, hC0, hC⟩ := exists_strip_bounds
  set L : ℝ := 4 * (448 * D) + 1 with hL
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  set A₁ : ℝ := 384 * C ^ 4 with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  refine ⟨L ^ 3 * A₁, by positivity, fun {ε g lam R} H => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le H.one_le
  have hG := (runningEquations ε g lam R H.param hR0 (H.finite R le_rfl)).1.coupling_pos
  set G := runningCoupling ε g lam R
  have hAG : 0 < A₁ * G := mul_pos hA₁0 hG
  have h1 (i : Fin (2 * 2)) (r : ℝ) (hr : R ≤ r) : level ε g lam R {i} r ≤ A₁ * G * (r / R) ^ (13 / 2 : ℝ) :=
    level_one H (fun r hr => (hC ε g lam r H.param (H.strip r hr)).2.1) i hr
  have hstart (S : Finset (Fin (2 * 2))) (hS : S.Nonempty) : level ε g lam R S R ≤ A₁ * G := by
    obtain ⟨i, hi⟩ := hS
    refine (level_anti H le_rfl (singleton_nonempty i) (singleton_subset_iff.2 hi)).trans ((h1 i R le_rfl).trans_eq ?_)
    rw [div_self hR0.ne', Real.one_rpow, mul_one]
  -- one step of the chain
  have step {S : Finset (Fin (2 * 2))} (hS : 2 ≤ #S) {B p P : ℝ} (hB : A₁ * G ≤ B) (hP : 7 / 4 * (4 - (#S : ℝ)) + 1 / 4 ≤ P) (hp : p - 3 ≤ P)
      (h : ∀ l ∈ S, ∀ r, R ≤ r → level ε g lam R (S.erase l) r ≤ B * (r / R) ^ p) : ∀ r, R ≤ r → level ε g lam R S r ≤ L * B * (r / R) ^ P := by
    have hB0 : 0 < B := hAG.trans_le hB
    refine le_barrier (s := 448 * D * B) hR0 (by positivity) (by rw [hL]; linarith) (by positivity) hP hp ?_ fun r hr => level_deriv H hD hS hB0.le h hr
    exact (hstart S (card_pos.1 (by omega))).trans (hB.trans (le_mul_of_one_le_left hB0.le hL1))
  have h2 (S : Finset (Fin (2 * 2))) (hS : #S = 2) : ∀ r, R ≤ r → level ε g lam R S r ≤ L * (A₁ * G) * (r / R) ^ (15 / 4 : ℝ) := by
    refine step (p := 13 / 2) hS.ge le_rfl (by rw [hS]; norm_num) (by norm_num) fun l hl r hr => ?_
    obtain ⟨i, hi⟩ := card_eq_one.1 (show #(S.erase l) = 1 by rw [card_erase_of_mem hl, hS])
    rw [hi]
    exact h1 i r hr
  have h3 (S : Finset (Fin (2 * 2))) (hS : #S = 3) : ∀ r, R ≤ r → level ε g lam R S r ≤ L * (L * (A₁ * G)) * (r / R) ^ (2 : ℝ) :=
    step (p := 15 / 4) (by omega) (le_mul_of_one_le_left hAG.le hL1) (by rw [hS]; norm_num) (by norm_num) fun l hl => h2 _ (by rw [card_erase_of_mem hl, hS])
  have hA : A₁ * G ≤ L ^ 3 * A₁ * G := by
    rw [mul_assoc (L ^ 3)]
    exact le_mul_of_one_le_left hAG.le (one_le_pow₀ hL1)
  refine ⟨(hstart univ univ_nonempty).trans hA, fun r r' hr hrr => ?_⟩
  refine sub_le_of_decay hR0 (fun t ht => ?_) hr hrr (hAG.le.trans hA)
  obtain ⟨d, h4, h5⟩ := level_deriv (S := univ) H hD (by decide) (B := L * (L * (A₁ * G))) (p := 2) (by positivity)
    (fun l hl => h3 _ (by rw [card_erase_of_mem hl]; decide)) ht
  refine ⟨d, h4, h5.trans ?_⟩
  have ht0 : 0 < t := hR0.trans_le ht
  have h6 : (t / R) ^ ((2 : ℝ) - 3) = R / t := by rw [show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one, inv_div]
  have h7 : (4 - ((#(univ : Finset (Fin (2 * 2))) : ℕ) : ℝ)) = 0 := by rw [card_univ, Fintype.card_fin]; norm_num
  rw [h6, h7, mul_zero, zero_mul, zero_add]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hR0.le ht0.le)
  have h8 : 448 * D ≤ L := by rw [hL]; linarith
  calc 448 * D * (L * (L * (A₁ * G))) ≤ L * (L * (L * (A₁ * G))) := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.BlockSpin
