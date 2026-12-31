module

public import Phi44Eps.Proofs.S20.Mixed.Quartic
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Covariance

/-!
# The coefficient `β_{s,t}` to second order

Paper `paper/phi44eps.tex`, line 9081, in the proof of Lemma 20.11: `β_{s,t}(x) = ½ 𝒱_s(𝒦ˣ;h_s,h_s) + O(Ξ^C e^{-(t-s)} ε² ρ_s(x)^{16})`, from (e.vol.source2), the property (e.lower.move) of the weight and the decay of `𝒦_{s,t}`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongWave

open MovingWeights LowerKernel

variable {S : StaticConstants} {G : GoodTorusConstants} {c C c₁ D : ℝ} {B : LowerBlock} {R : ℝ}

/-- The error of (e.vol.source2) at one site. -/
private noncomputable def rowError (B : LowerBlock) (s : ℝ) (k : B.Fld) (w y : TorusSite B.N) : ℝ :=
  fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) w y - fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len s) k) w y -
    1 / 2 * ∑ z, ∑ z', signedCumulant (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) ![w, y, z, z'] * k z * k z'

private theorem expand_eq (s t : ℝ) (k : B.Fld) (x : TorusSite B.N) :
    B.responseRow s t k x - 1 / 2 * quad B s (B.op (B.symKer s t)) x (fun z z' => k z * k z') = B.d s * ∑ w, B.op (B.symKer s t) (x - w) * ∑ y, rowError B s k w y := by
  have h1 : B.responseRow s t k x = B.d s * ∑ w, B.op (B.symKer s t) (x - w) * ∑ y, (fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) w y - fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len s) k) w y) := by
    simp only [LowerBlock.responseRow, Matrix.mul_apply, LowerBlock.mat, Matrix.circulant_apply, LowerBlock.theta]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have h2 : 1 / 2 * quad B s (B.op (B.symKer s t)) x (fun z z' => k z * k z') =
      B.d s * ∑ w, B.op (B.symKer s t) (x - w) * ∑ y, (1 / 2 * ∑ z, ∑ z', signedCumulant (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) ![w, y, z, z'] * k z * k z') := by
    rw [quad, mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun z' _ => by ring
  rw [h1, h2, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sub, ← sum_sub_distrib]
  rfl

/-- **The coefficient to second order** (line 9081). -/
theorem expand_le (hC : 0 < C) (h : Late S G c C c₁ D B R) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) (k : B.Fld) (x : TorusSite B.N) :
    |B.responseRow s t k x - 1 / 2 * quad B s (B.op (B.symKer s t)) x (fun z z' => k z * k z')| ≤ 64 * G.Ck 0 * C ^ 3 * (B.Ξ ^ D * Real.exp (-(2 * (t - s))) * B.ε ^ 2 * B.ρ s k x ^ 16) := by
  have hl := B.len_pos h.r_pos s
  have hsm : s ∈ Set.Icc (-1) B.last := ⟨by linarith, hst.trans ht⟩
  have hd := h.d_pos s
  have hG := G.Ck_pos 0
  have hg0 := (h.coupling_pos s hsm).le
  have hg := h.coupling_le s hsm
  have h0 := h.ε_pos
  have hslow := slowlyVarying_rho h.r_pos hl le_rfl k
  have hρ (w : TorusSite B.N) := hslow.pos w
  have hr : 0 < B.len s ^ alphaExp B.ε := Real.rpow_pos_of_pos hl _
  set a := G.Ck 0 * (C * B.ε) ^ 2 * B.len s ^ alphaExp B.ε with ha
  have ha0 : 0 ≤ a := by positivity
  have h1 (w : TorusSite B.N) : |∑ y, rowError B s k w y| ≤ a * B.ρ s k w ^ 16 := by
    have h2 := h.good.source_second _ (h.mem hsm) k w 0
    simp only [pow_zero, one_mul] at h2
    refine (abs_sum_le_sum_abs _ _).trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg0 hg 2) hG.le) hr.le) (pow_nonneg (hρ w).le 16)
  have h3 : ∑ w, |B.op (B.symKer s t) (x - w)| * wt (B.len s) (x - w) ^ 16 ≤ 64 * (B.Ξ ^ D * Real.exp (-(2 * (t - s)))) :=
    ((Equiv.subLeft x).sum_comp fun y => |B.op (B.symKer s t) y| * wt (B.len s) y ^ 16).trans_le (ker_weighted h hs hst ht (by norm_num))
  rw [expand_eq, abs_mul, abs_of_pos hd]
  have h4 : |∑ w, B.op (B.symKer s t) (x - w) * ∑ y, rowError B s k w y| ≤ (64 * (B.Ξ ^ D * Real.exp (-(2 * (t - s))))) * (a * B.ρ s k x ^ 16) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (mul_nonneg ha0 (pow_nonneg (hρ x).le 16)))
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h1 w).trans ?_) (abs_nonneg _)
    have h5 := hslow.pow_le 16 w x
    rw [wt_sub_comm] at h5
    calc a * B.ρ s k w ^ 16 ≤ a * (B.ρ s k x ^ 16 * wt (B.len s) (x - w) ^ 16) := mul_le_mul_of_nonneg_left h5 ha0
      _ = _ := by ring
  have h6 := h.mass_le s
  have hΞ : 0 < B.Ξ ^ D := Real.rpow_pos_of_pos (by linarith [h.two_le]) _
  have hρx := hρ x
  calc _ ≤ B.d s * ((64 * (B.Ξ ^ D * Real.exp (-(2 * (t - s))))) * (a * B.ρ s k x ^ 16)) := mul_le_mul_of_nonneg_left h4 hd.le
    _ = (B.d s * B.len s ^ alphaExp B.ε) * (64 * G.Ck 0 * C ^ 2 * (B.Ξ ^ D * Real.exp (-(2 * (t - s))) * B.ε ^ 2 * B.ρ s k x ^ 16)) := by rw [ha]; ring
    _ ≤ C * (64 * G.Ck 0 * C ^ 2 * (B.Ξ ^ D * Real.exp (-(2 * (t - s))) * B.ε ^ 2 * B.ρ s k x ^ 16)) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.LongWave
