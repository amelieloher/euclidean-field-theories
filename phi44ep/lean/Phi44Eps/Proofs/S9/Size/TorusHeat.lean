module

public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Proofs.S9.Size.HeatBounds
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S20.Kernels.Heat
import Phi44Eps.Proofs.S20.Kernels.Periodic

/-!
# The heat kernels of the tori

The bounds `HeatBounds` for the heat kernels of all tori, with the same constants (`exists_torusBounds`). They are `heatPower_le` and `wsum_heat_le` of Section 20. For lengths larger than the side `N` the kernel is at most its supremum at
the time `N²`, and all distances are at most `2N`.
-/

public section

open scoped ENNReal

namespace Phi44Eps.Proofs.ObsSize

section

variable {N : ℕ}

theorem torusNorm_neg [NeZero N] (x : TorusSite N) : torusNorm (-x) = torusNorm x := by
  have h (x : TorusSite N) : torusNorm (-x) ≤ torusNorm x := by
    have h1 : torusProj N (-torusRep x) = -x := by
      have h2 := torusProj_torusRep x
      funext i
      have h3 := congrFun h2 i
      simp only [torusProj, Pi.neg_apply, Int.cast_neg] at h3 ⊢
      rw [h3]
    have h4 := LowerKernel.torusNorm_torusProj_le (N := N) (-torusRep x)
    rw [h1] at h4
    refine h4.trans (le_of_eq ?_)
    rw [torusNorm, siteNorm_eq, siteNorm_eq]
    simp
  refine le_antisymm (h x) ?_
  have := h (-x)
  rwa [neg_neg] at this

variable [NeZero N]

theorem torusFamily : HeatFamily (torusHeatKernel N) where
  cont x := by
    unfold torusHeatKernel torusLaplaceKernel
    fun_prop
  nonneg _ ht x := Kernels.torusHeatKernel_nonneg N ht x
  hasSum_one t _ := Kernels.sum_torusHeatKernel N t ▸ hasSum_fintype _
  conv s t _ _ x := Kernels.torusHeatKernel_mul N s t x ▸ hasSum_fintype _
  even _ x := (torusFourier N).2.2.2.2.2.1 _ x

private theorem torus_origin : heatKernel 1 0 ≤ torusHeatKernel N 1 0 := by
  have h := le_hasSum (Kernels.hasSum_torusHeatKernel N zero_le_one 0) 0 fun z _ => by
    split_ifs
    · exact Kernels.heatKernel_nonneg zero_le_one z
    · exact le_rfl
  rwa [ite_eq_left (by funext i; simp [torusProj])] at h

end

/-- **The heat kernels of the tori**, with absolute constants. -/
theorem exists_torusBounds : ∃ (c W : ℝ) (D : ℕ → ℝ), ∀ (N : ℕ) [NeZero N], HeatBounds (torusHeatKernel N) torusNorm (fun k => Pi.single k 1) c W D fun s => s ≤ N := by
  choose Cw hCw hw using LowerKernel.wsum_heat_le
  choose Ck hCk hk using fun k M => LowerKernel.heatPower_le 0 k M
  let D : ℕ → ℝ := fun M => Cw M + Ck 0 M + Ck 1 M + Ck 2 M + 81 * Ck 0 0
  have hle (k M : ℕ) (h : k ≤ 2) : Ck k M ≤ D M := by
    have h0 := hCw M; have h1 := hCk 0 M; have h2 := hCk 1 M; have h3 := hCk 2 M; have h4 := hCk 0 0
    simp only [D]
    interval_cases k <;> linarith
  refine ⟨heatKernel 1 0, Cw 1, D, fun N _ => ?_⟩
  have hdiff (M : ℕ) (dirs : List (Fin 3)) (s : ℝ) (hs : 1 ≤ s) (hsN : s ≤ N) (x : TorusSite N) :
      |gdiffs (fun k => Pi.single k 1) dirs (torusHeatKernel N (s ^ 2)) x| ≤ Ck dirs.length M * (s ^ (3 + dirs.length))⁻¹ * ((1 + torusNorm x / s) ^ M)⁻¹ := by
    have h := hk dirs.length M N s hs hsN dirs rfl x
    simp only [pow_zero, one_mul, LowerKernel.torusHeat_eq] at h
    exact h
  have hw1 (s : ℝ) (hs : 1 ≤ s) (x : TorusSite N) : 0 < 1 + torusNorm x / s := by have := div_nonneg (LowerKernel.torusNorm_nonneg x) (by linarith : (0 : ℝ) ≤ s); linarith
  have hD0 (M : ℕ) : 0 ≤ D M := (hCk 0 M).le.trans (hle 0 M (by omega))
  exact {
    family := torusFamily
    dist_nonneg := LowerKernel.torusNorm_nonneg
    dist_step := fun k x => by
      have h := LowerKernel.torusNorm_add_le (x + Pi.single k 1) (-Pi.single k 1)
      rw [add_neg_cancel_right, torusNorm_neg] at h
      linarith [LowerKernel.torusNorm_single_le (N := N) k]
    const_nonneg := hD0
    origin_pos := Kernels.heatKernel_pos one_pos 0
    origin := torus_origin
    length_mono := fun s r h h' => h.trans h'
    weight := fun M s hs x => by
      have h1 := hw M N s hs
      have h2 : |torusHeatKernel N (s ^ 2) x| * (1 + torusNorm x / s) ^ M ≤ Cw M :=
        (Finset.single_le_sum (f := fun x => |torusHeatKernel N (s ^ 2) x| * LowerKernel.wt s x ^ M) (fun y _ => mul_nonneg (abs_nonneg _) (pow_nonneg (hw1 s hs y).le _)) (Finset.mem_univ x)).trans h1
      have h3 : Cw M ≤ D M := by
        have h1 := hCk 0 M; have h2 := hCk 1 M; have h3 := hCk 2 M; have h4 := hCk 0 0
        simp only [D]
        linarith
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (hw1 s hs x) M)]
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hw1 s hs x).le _)).trans (h2.trans h3)
    first := fun s hs => by
      have h1 := hw 1 N s hs
      rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (Kernels.torusHeatKernel_nonneg N (sq_nonneg s) x) (hw1 s hs x).le]
      refine ENNReal.ofReal_le_ofReal (le_trans (Finset.sum_le_sum fun x _ => ?_) h1)
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (hw1 s hs x).le
    differences := fun M dirs hd s hs hsN x => by
      have h1 := hw1 s hs x
      exact (hdiff M dirs s hs hsN x).trans (by have := hle dirs.length M hd; gcongr)
    far := fun r hr hrN s hs => by
      have hN : (1 : ℝ) ≤ N := hr.trans hrN
      have hsup (t : ℝ) (ht : 1 ≤ t) (htN : t ≤ N) (M : ℕ) (x : TorusSite N) : torusHeatKernel N (t ^ 2) x ≤ Ck 0 M * (t ^ 3)⁻¹ * ((1 + torusNorm x / t) ^ M)⁻¹ :=
        (le_abs_self _).trans (hdiff M [] t ht htN x)
      rcases le_or_gt s N with h | h
      · refine ⟨s, hs, fun x => (hsup s (hr.trans hs) h 4 x).trans ?_⟩
        have h1 := hw1 s (hr.trans hs) x
        have h2 := hle 0 4 (by omega)
        have h3 : 0 < s := by linarith
        gcongr
      · refine ⟨N, hrN, fun x => ?_⟩
        have hN0 : (0 : ℝ) < N := by linarith
        have h1 : torusHeatKernel N (s ^ 2) x ≤ Ck 0 0 * ((N : ℝ) ^ 3)⁻¹ := by
          have hst : 0 ≤ s ^ 2 - (N : ℝ) ^ 2 := by nlinarith
          have h2 := Kernels.torusHeatKernel_mul N (s ^ 2 - (N : ℝ) ^ 2) ((N : ℝ) ^ 2) x
          rw [sub_add_cancel] at h2
          rw [← h2]
          calc _ ≤ ∑ y, torusHeatKernel N (s ^ 2 - (N : ℝ) ^ 2) y * (Ck 0 0 * ((N : ℝ) ^ 3)⁻¹) := Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (by simpa only [pow_zero, inv_one, mul_one] using hsup N hN le_rfl 0 (x - y)) (Kernels.torusHeatKernel_nonneg N hst y)
            _ = _ := by rw [← Finset.sum_mul, Kernels.sum_torusHeatKernel, one_mul]
        have h3 := hw1 N hN x
        have h4 : (1 + torusNorm x / N) ^ 4 ≤ 81 := by
          have h5 : torusNorm x / N ≤ 2 := (div_le_iff₀ hN0).2 (LowerKernel.torusNorm_le_side x)
          calc _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ h3.le (by linarith) 4
            _ = 81 := by norm_num
        have h6 : 1 ≤ 81 * ((1 + torusNorm x / N) ^ 4)⁻¹ := by rwa [← div_eq_mul_inv, one_le_div (pow_pos h3 4)]
        have h7 : 81 * Ck 0 0 ≤ D 4 := by
          have h0 := hCw 4; have h1 := hCk 0 4; have h2 := hCk 1 4; have h3 := hCk 2 4
          simp only [D]
          linarith
        have h8 : 0 ≤ Ck 0 0 * ((N : ℝ) ^ 3)⁻¹ := mul_nonneg (hCk 0 0).le (by positivity)
        calc _ ≤ Ck 0 0 * ((N : ℝ) ^ 3)⁻¹ * (81 * ((1 + torusNorm x / N) ^ 4)⁻¹) := h1.trans (le_mul_of_one_le_right h8 h6)
          _ = 81 * Ck 0 0 * ((N : ℝ) ^ 3)⁻¹ * ((1 + torusNorm x / N) ^ 4)⁻¹ := by ring
          _ ≤ _ := by gcongr
    riemann := fun s hs => by
      rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => (inv_pos.2 (pow_pos (hw1 s hs x) 6)).le]
      exact ENNReal.ofReal_le_ofReal (LowerKernel.sum_inv_wt_le hs) }

/-- The distances from a site of a torus. -/
theorem torusView {N : ℕ} [NeZero N] (x : TorusSite N) {r B : ℝ} (hr : 1 ≤ r) (hB : 64 ≤ B) : IsView torusNorm (fun z : TorusSite N => torusNorm (z - x)) r B where
  dist_nonneg _ := LowerKernel.torusNorm_nonneg _
  triangle z w := by
    have h := LowerKernel.torusNorm_add_le (-(z - w)) (z - x)
    rwa [torusNorm_neg, show -(z - w) + (z - x) = w - x by abel] at h
  riemann := by
    have hw (x : TorusSite N) : 0 < 1 + torusNorm x / r := by have := div_nonneg (LowerKernel.torusNorm_nonneg x) (by linarith : (0 : ℝ) ≤ r); linarith
    have h1 : ∑' z : TorusSite N, ENNReal.ofReal ((1 + torusNorm (z - x) / r) ^ 6)⁻¹ = ∑' z, ENNReal.ofReal ((1 + torusNorm z / r) ^ 6)⁻¹ :=
      (Equiv.subRight x).tsum_eq fun z => ENNReal.ofReal ((1 + torusNorm z / r) ^ 6)⁻¹
    rw [h1, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => (inv_pos.2 (pow_pos (hw x) 6)).le]
    refine ENNReal.ofReal_le_ofReal ((LowerKernel.sum_inv_wt_le hr).trans ?_)
    gcongr

end Phi44Eps.Proofs.ObsSize
