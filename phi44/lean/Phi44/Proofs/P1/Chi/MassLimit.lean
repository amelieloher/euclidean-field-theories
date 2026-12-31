module

public import Phi44.Proofs.P1.Chi.Geometric
public import Phi44.Proofs.P1.Chi.Telescope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The asymptotic stop mass after taking the depth limit

The finite-volume telescope (paper lines 3012–3019) divides by
`q^n n^(1/3)`. The truncated geometric term vanishes in the depth limit,
before the first stop level tends to infinity as in lines 3024–3027.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- The scale of the derivative at a stop, with (q=b^{-2}). -/
@[expose] public noncomputable def chi_stop_scale (q : ℝ) (n : ℕ) : ℝ :=
  q ^ n * (n : ℝ) ^ (1 / 3 : ℝ)

private theorem chi_scale_shift {q : ℝ} (n j : ℕ) (hn : 0 < n) :
    chi_stop_scale q (n + j) = chi_stop_scale q n * q ^ j * (((n + j : ℕ) : ℝ) / n) ^ (1 / 3 : ℝ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold chi_stop_scale
  rw [Real.div_rpow (by positivity) hn'.le, pow_add]
  field_simp [(Real.rpow_pos_of_pos hn' (1 / 3 : ℝ)).ne']

/-- Uniform convergence of the rescaled stop masses from uniform derivative
and jump estimates. The depth limit is taken separately for each fixed
level and terminal mass. -/
public theorem chi_rescaled_stop_mass_limit {q θ A lamc : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hθ : 0 < θ) (hA : 0 < A)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {F : ℕ → ℕ → ℝ → ℝ} {Λ : ℕ → ℝ → ℝ}
    (hF : ∀ d j, 1 ≤ j → j ≤ M d → ContDiffOn ℝ 1 (F d j) (Set.Icc (q * θ) θ))
    (hlim : ∀ n ≥ 1, ∀ x ∈ Set.Icc (q * θ) θ, Tendsto (fun d => F d n x) atTop (𝓝 (Λ n x)))
    (hTune : Tendsto (fun d => F d (M d) θ) atTop (𝓝 lamc))
    (hDer : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ d in atTop, ∀ j ∈ Finset.Icc n (M d),
      ∀ x ∈ Set.Icc (q * θ) θ,
        |derivWithin (F d j) (Set.Icc (q * θ) θ) x - A * chi_stop_scale q j| ≤ ε * chi_stop_scale q j)
    (hGap : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ d in atTop, ∀ j ∈ Finset.Ico n (M d),
      |F d j (q * θ) - F d (j + 1) θ| ≤ ε * chi_stop_scale q j) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (q * θ) θ,
      |(Λ n x - lamc) / chi_stop_scale q n - A * x| < ε := by
  let u := chi_stop_scale q
  have hu (n : ℕ) (hn : 0 < n) : 0 < u n :=
    mul_pos (pow_pos hq _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hu₀ (n : ℕ) : 0 ≤ u n := mul_nonneg (pow_nonneg hq.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hθq : q * θ < θ := mul_lt_of_lt_one_left hθ hq₁
  obtain ⟨B, hB₀, hB⟩ := chi_geometric_tail_bound hq hq₁
  obtain ⟨G, hG₀, hG⟩ := chi_geometric_telescope hq hq₁ hθ.le
  let H := θ * (1 + B) + B + 1
  have hH : 0 < H := by dsimp [H]; positivity
  intro ε hε
  let δ := ε / (2 * H)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hεH : δ * (θ * (1 + B) + B) < ε / 2 := by
    have heq : δ * H = ε / 2 := by dsimp [δ]; field_simp
    have hh : θ * (1 + B) + B < H := lt_add_one _
    exact (mul_lt_mul_of_pos_left hh hδ).trans_eq heq
  have hErr : Tendsto (fun n : ℕ => A * G / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (A * G)
  filter_upwards [hDer δ hδ, hGap δ hδ, hErr.eventually_lt_const (half_pos hε),
    eventually_gt_atTop (0 : ℕ)] with n hd hj hErrN hn x hx
  have hxspan : x - q * θ ≤ θ := by
    have hqθ := mul_nonneg hq.le hθ.le
    linarith only [hx.2, hqθ]
  have hspan : θ - q * θ ≤ θ := sub_le_self _ (mul_nonneg hq.le hθ.le)
  have hNorm := hu n hn
  have htrunc : Tendsto (fun d => q ^ (M d - n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).comp
      ((tendsto_sub_atTop_nat n).comp hM)
  have hL := (((hlim n hn x hx).sub hTune).div_const (u n)).sub
    ((htrunc.const_mul θ).const_sub x |>.const_mul A)
  rw [mul_zero, sub_zero] at hL
  have hbound : |(Λ n x - lamc) / u n - A * x| ≤ δ * (θ * (1 + B) + B) + A * G / n := by
    apply le_of_tendsto hL.abs
    filter_upwards [hd, hj, tendsto_atTop.1 hM (n + 1)] with d hD hJ hMd
    let k := M d - n - 1
    have hk : n + k + 1 = M d := by dsimp [k]; omega
    have hk' : k + 1 = M d - n := by dsimp [k]; omega
    have hT := chi_stop_telescope_error (F d) n k (fun j => A * u j) (fun j => δ * u j)
      (fun j => δ * u j) (fun j hj => hF d j
        (Nat.succ_le_of_lt hn |>.trans (Finset.mem_Icc.mp hj).1) ((Finset.mem_Icc.mp hj).2.trans (by omega)))
      hθq hx (fun j hj y hy => hD j
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (by omega)⟩) y hy)
      (fun j hj => hJ (n + j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    rw [hk] at hT
    let W (j : ℕ) := q ^ (j + 1) * (((n + (j + 1) : ℕ) : ℝ) / n) ^ (1 / 3 : ℝ)
    let T := x - q * θ + (θ - q * θ) * ∑ j ∈ Finset.range k, W j
    have hmodel : (x - q * θ) * (A * u n) +
        (θ - q * θ) * ∑ j ∈ Finset.range k, A * u (n + j + 1) = u n * (A * T) := by
      have hShift (j : ℕ) : u (n + j + 1) = u n * W j := by
        dsimp only [W, u]
        rw [Nat.add_assoc, chi_scale_shift n (j + 1) hn, mul_assoc]
      simp_rw [hShift, T, ← mul_assoc A, ← Finset.mul_sum]
      ring
    rw [hmodel] at hT
    have hTail : ∑ j ∈ Finset.range (k + 1), u (n + j) ≤ u n * B := hB n hn (k + 1)
    have hTail' : ∑ j ∈ Finset.range k, u (n + j + 1) ≤ u n * B := by
      have hh := hTail
      rw [Finset.sum_range_succ'] at hh
      simp only [← Nat.add_assoc, Nat.add_zero] at hh
      exact (le_add_of_nonneg_right (hu₀ n)).trans hh
    have hTE : |F d n x - F d (M d) θ - u n * (A * T)| ≤
        u n * (δ * (θ * (1 + B) + B)) := by
      refine hT.trans ?_
      simp only [← Finset.mul_sum]
      have h₀ := mul_le_mul_of_nonneg_left hxspan (mul_nonneg hδ.le hNorm.le)
      have h₁ := mul_le_mul hspan (mul_le_mul_of_nonneg_left hTail' hδ.le)
        (mul_nonneg hδ.le (Finset.sum_nonneg fun _ _ => hu₀ _)) hθ.le
      have h₂ := mul_le_mul_of_nonneg_left hTail hδ.le
      linarith only [h₀, h₁, h₂]
    have hTE' : |(F d n x - F d (M d) θ) / u n - A * T| ≤
        δ * (θ * (1 + B) + B) := by
      rw [← mul_div_cancel_left₀ (A * T) hNorm.ne', ← sub_div, abs_div, abs_of_pos hNorm, div_le_iff₀ hNorm]
      exact hTE.trans_eq (mul_comm _ _)
    have hGe : |A * T - A * (x - θ * q ^ (M d - n))| ≤ A * G / n := by
      rw [← mul_sub, abs_mul, abs_of_pos hA, ← hk', mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hG n hn k x) hA.le
    exact (abs_sub_le _ (A * T) _).trans (add_le_add hTE' hGe)
  exact hbound.trans_lt (by linarith only [hεH, hErrN])

end Phi44.Proofs
