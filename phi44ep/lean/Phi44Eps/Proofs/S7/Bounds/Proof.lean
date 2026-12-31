module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S7.Bounds.Moments
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S7.Bounds.Sextic
import Phi44Eps.Proofs.S7.Loops.Proof

/-!
# Lemma 7.11: Bounds by the present coupling

Paper `paper/phi44eps.tex`, lines 2149–2235. The number `θ₀` comes from the bound of the loops. The moments of `P_R` and `μ_{n,R}` and the norms of `E_{4,R}` and `E_{6,R}` are bounded in the other files of
this folder; here the bounds on the lattice are written as integrals against the measures of the core.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Present

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem profile_integral (hR : 0 < R) {k : ℕ} {C : ℝ} (h : siteMoment (profileWeight ε g lam R) k ≤ ENNReal.ofReal (C * R ^ k)) :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ k) ∂runningProfile ε g lam R ≤ ENNReal.ofReal C := by
  rw [lintegral_runningProfile]
  have h1 (x : Site) : ENNReal.ofReal (profileWeight ε g lam R x) * ENNReal.ofReal (‖scaledSite R x‖ ^ k) =
      ENNReal.ofReal (R⁻¹ ^ k) * (ENNReal.ofReal (profileWeight ε g lam R x) * ENNReal.ofReal (siteNorm x ^ k)) := by
    rw [norm_scaled hR, mul_pow, ENNReal.ofReal_mul (by positivity)]
    ring
  rw [tsum_congr h1, ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [inv_pow]
  field_simp

private theorem shape_integral (hR : 0 < R) (hg : 0 < runningCoupling ε g lam R) {n k : ℕ} (hn : 1 ≤ n) {C₀ C : ℝ} (hC₀ : 0 < C₀) (hC : 0 < C)
    (h₀ : OrderBound ε g lam R n 0 (C₀ * (R ^ 0 * runningCoupling ε g lam R ^ (n - 1)))) (h : OrderBound ε g lam R n k (C * (R ^ k * runningCoupling ε g lam R ^ (n - 1)))) :
    ∫⁻ z, ENNReal.ofReal (1 + pairDistSum k z) ∂runningShape ε g lam R n ≤ ENNReal.ofReal ((C₀ + (2 * n) ^ 2 * C) * runningCoupling ε g lam R ^ (n - 1)) := by
  set γ := runningCoupling ε g lam R ^ (n - 1) with hγ
  have hγ0 : 0 < γ := pow_pos hg _
  have hm : 0 < 2 * n := by omega
  let i₀ : Fin (2 * n) := ⟨0, hm⟩
  let W (x : PinnedFamily Site (2 * n)) := ENNReal.ofReal (shapeWeight ε g lam R x.1)
  have hpair (k : ℕ) (i j : Fin (2 * n)) : ∑' x : PinnedFamily Site (2 * n), W x * ENNReal.ofReal (siteNorm (x.1 i - x.1 j) ^ k) = pairSum (shapeWeight ε g lam R) i₀ k i j :=
    tsum_pinned hm fun x : Fin (2 * n) → Site => ENNReal.ofReal (shapeWeight ε g lam R x) * ENNReal.ofReal (siteNorm (x i - x j) ^ k)
  have hmass : ∑' x, W x ≤ ENNReal.ofReal (C₀ * γ) := by
    have h1 := h₀ (Fin (2 * n)) (by simp) i₀ i₀ i₀
    rw [← hpair] at h1
    simpa only [pow_zero, one_mul, ENNReal.ofReal_one, mul_one] using h1
  have hpt (x : PinnedFamily Site (2 * n)) : W x * ENNReal.ofReal (1 + pairDistSum k fun i => scaledSite R (x.1 i)) ≤
      W x + ENNReal.ofReal (R⁻¹ ^ k) * ∑ i, ∑ j, W x * ENNReal.ofReal (siteNorm (x.1 i - x.1 j) ^ k) := by
    have h1 : pairDistSum k (fun i => scaledSite R (x.1 i)) ≤ R⁻¹ ^ k * ∑ i, ∑ j, siteNorm (x.1 i - x.1 j) ^ k := by
      rw [pairDistSum, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => pow_nonneg (norm_nonneg _) k).trans_eq (sum_congr rfl fun j _ => ?_)
      have h2 : scaledSite R (x.1 i) - scaledSite R (x.1 j) = scaledSite R (x.1 i - x.1 j) := by rw [sub_eq_iff_eq_add, ← scaled_add, sub_add_cancel]
      rw [h2, norm_scaled hR, mul_pow]
    have h3 (i j : Fin (2 * n)) : 0 ≤ siteNorm (x.1 i - x.1 j) ^ k := pow_nonneg (siteNorm_nonneg _) k
    have h4 : ENNReal.ofReal (∑ i, ∑ j, siteNorm (x.1 i - x.1 j) ^ k) = ∑ i, ∑ j, ENNReal.ofReal (siteNorm (x.1 i - x.1 j) ^ k) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sum_nonneg fun j _ => h3 i j]
      exact sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun j _ => h3 i j
    refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (add_le_add le_rfl h1))).trans_eq ?_
    rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ => h3 i j)), ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity), h4,
      mul_add, mul_one, mul_left_comm, mul_sum]
    simp only [mul_sum]
  rw [lintegral_runningShape]
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  have h5 (i : Fin (2 * n)) : ∑' x, ∑ j, W x * ENNReal.ofReal (siteNorm (x.1 i - x.1 j) ^ k) ≤ ((2 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C * (R ^ k * γ)) := by
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine (sum_le_card_nsmul univ _ _ fun j _ => (hpair k i j).trans_le (h (Fin (2 * n)) (by simp) i₀ i j)).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (add_le_add hmass (mul_le_mul' le_rfl (sum_le_card_nsmul univ _ _ fun i _ => h5 i))).trans_eq ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [inv_pow]
  push_cast
  field_simp

end Present

open Present

/-- **Lemma 7.11** (`l.flow.bounds`, line 2152), bounds by the present coupling, with (e.flow.theta), line 2149. -/
public theorem boundsByCoupling : Phi44Eps.BoundsByCoupling.Stmt := by
  obtain ⟨L, hL⟩ := loopBounds
  have hL0 : 0 < 100 * (|L| + 1) := by positivity
  set θ : ℝ := min 1 (1 / (100 * (|L| + 1))) with hθdef
  have hθ : SmallLoops θ := by
    refine ⟨min_le_left _ _, fun ε g lam R hp hR hχ hy hg => ?_⟩
    obtain ⟨hs, -, h, -⟩ := hL ε g lam R hp hR hχ hy
    have h1 := hg.trans (min_le_right _ _)
    rw [le_div_iff₀ hL0] at h1
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self L) hs.coupling_pos.le
    linarith [hs.coupling_pos]
  refine ⟨θ, lt_min one_pos (by positivity), hθ.le_one, hθ.massLoop_le, fun r₀ h1 => ?_⟩
  choose P hP hprof using fun k => exists_profile_moment hθ h1 k
  choose M hM hmom using fun n k => exists_order_bound hθ h1 n k
  obtain ⟨K₄, hK₄, h4⟩ := exists_quartic_remainder hθ h1
  obtain ⟨K₆, hK₆, h6⟩ := exists_sextic_remainder hθ h1
  let D (n k : ℕ) : ℝ := M n 0 + (2 * n) ^ 2 * M n k
  have hD (n k : ℕ) : 0 ≤ D n k := by have := hM n 0; have := hM n k; positivity
  have hP2 := (hP 2).le
  have hD2 := hD 2 2
  have hD3 := hD 3 2
  refine ⟨P 2 + D 2 2 + D 3 2 + K₄ + K₆, P, D, fun ε g lam R₁ hp hr hstrip hsmall => ?_⟩
  have hh : InRange θ r₀ ε g lam R₁ := ⟨hp, hstrip, hsmall⟩
  have hmem : R₁ ∈ Set.Icc r₀ R₁ := ⟨hr, le_rfl⟩
  obtain ⟨hR1, -, -, -, hg, -⟩ := hh.at hθ h1 hmem
  have hR0 : 0 < R₁ := one_pos.trans_le hR1
  have hshape (n k : ℕ) (hn : 2 ≤ n) : ∫⁻ z, ENNReal.ofReal (1 + pairDistSum k z) ∂runningShape ε g lam R₁ n ≤ ENNReal.ofReal (D n k * runningCoupling ε g lam R₁ ^ (n - 1)) :=
    shape_integral hR0 hg (by omega) (hM n 0) (hM n k) (hmom n 0 n hn le_rfl hh R₁ hmem) (hmom n k n hn le_rfl hh R₁ hmem)
  have hprofile (k : ℕ) := profile_integral hR0 (hprof k hh R₁ hmem)
  have hscale {a : ℝ} (ha : a ≤ P 2 + D 2 2 + D 3 2 + K₄ + K₆) (j : ℕ) :
      ENNReal.ofReal (a * runningCoupling ε g lam R₁ ^ j) ≤ ENNReal.ofReal ((P 2 + D 2 2 + D 3 2 + K₄ + K₆) * runningCoupling ε g lam R₁ ^ j) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha (pow_nonneg hg.le j))
  refine ⟨⟨(hprofile 2).trans (ENNReal.ofReal_le_ofReal (by linarith)), ?_, ?_, ?_, ?_⟩, hprofile, hshape⟩
  · have h2 := (hshape 2 2 le_rfl).trans (hscale (by linarith) _)
    rw [show 2 - 1 = 1 from rfl, pow_one] at h2
    exact (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)).trans h2
  · exact (hshape 3 2 (by norm_num)).trans (hscale (by linarith) _)
  · exact (h4 hh R₁ hmem).trans (hscale (by linarith) _)
  · exact (h6 hh R₁ hmem).trans (hscale (by linarith) _)

end Phi44Eps.Proofs
