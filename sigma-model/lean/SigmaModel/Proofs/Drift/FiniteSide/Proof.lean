module

public import SigmaModel.Statements.Drift.Ordinary
public import SigmaModel.Proofs.Drift.FiniteSide.DensityResponse
public import SigmaModel.Proofs.Drift.FiniteSide.KineticBound
public import SigmaModel.Proofs.Drift.FiniteSide.PolyBound
public import SigmaModel.Proofs.Drift.FiniteSide.SmoothBound

/-!
# Finite-side stiffness

`DriftFiniteSide.Stmt`, L2664–L2677. The literal density supplied by the
square prefix decomposes the stiffness into its kinetic, polynomial and
smooth responses. The finite-side tails are summed at the scale of the step.
-/

public section

namespace SigmaModel

namespace DriftFiniteSide

private theorem exp_side_le {c r w M : ℝ} (hc : 0 ≤ c) (hcr : c ≤ r)
    (hw : 0 ≤ w) (hM : 1 ≤ M) :
    Real.exp (-r * w) ≤ Real.exp (-(c * w / M)) := by
  have hcw : c * w / M ≤ c * w := div_le_self (mul_nonneg hc hw) hM
  have hrw := mul_le_mul_of_nonneg_right hcr hw
  apply Real.exp_le_exp.mpr
  linarith only [hcw, hrw]

private theorem kinetic_strength_tail {c B b h w R : ℝ}
    (hb : 0 ≤ b) (hbh : b ≤ 2 * h)
    (hh : h ≤ Real.exp (c / 2 * w))
    (hR : |R - 1| ≤ B * Real.exp (-c * w)) :
    |b * (R - 1)| ≤ 2 * B * Real.exp (-(c / 2) * w) := by
  rw [abs_mul, abs_of_nonneg hb]
  calc
    _ ≤ (2 * Real.exp (c / 2 * w)) * (B * Real.exp (-c * w)) :=
      mul_le_mul (hbh.trans (mul_le_mul_of_nonneg_left hh (by norm_num))) hR
        (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [show (2 * Real.exp (c / 2 * w)) * (B * Real.exp (-c * w)) =
        (2 * B) * (Real.exp (c / 2 * w) * Real.exp (-c * w)) by ring, ← Real.exp_add]
      congr 2
      ring

end DriftFiniteSide

open DriftFiniteSide in
theorem DriftFiniteSide.proof_of (hPrefix : SquarePrefix.Stmt) (hCov : Covariance.Stmt) :
    DriftFiniteSide.Stmt := by
  intro n hn φ hφ L _ hL _ K σ CL hCL hgrid hsym hS hcoef
  have hCLpos : 0 < CL := (by norm_num : (0 : ℝ) < 3).trans_le hCL
  obtain ⟨cK, BK, hcK, hBK, hkin⟩ := kinetic_response_side_bound hCov hφ hL hS
  obtain ⟨cP, BP, hcP, hBP, hpoly⟩ := barePoly_response_side_bound hCLpos hcoef
  let c := min (cK / 2) (min cP 2)
  have hc : 0 < c := lt_min (half_pos hcK) (lt_min hcP (by norm_num))
  have hc₁ : c ≤ cK / 2 := min_le_left _ _
  have hc₂ : c ≤ cP := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃ : c ≤ 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc, ?_⟩
  intro P D hP _
  obtain ⟨Hs, hHs, hscales⟩ := smooth_scales P D hP
  obtain ⟨Hk, _, habsorb⟩ := strength_factor_absorbed (half_pos hcK)
  let H₀ := max 4 (max Hs Hk)
  refine ⟨H₀, 2 * BK + BP + 180, hHs.trans_le ((le_max_left _ _).trans (le_max_right _ _)),
    by positivity, ?_⟩
  intro H β hH hβH
  dsimp only
  let N := gridTop n L H β
  let s : StepScales n := ⟨L, H, P, D, N⟩
  intro b Y hpre hrange j hj w _ hadmit e v h
  have hL₁ : 1 ≤ L := by omega
  have h4 : (4 : ℝ) ≤ H := (le_max_left _ _).trans hH
  have hβ : 0 < β := by linarith only [h4, hβH]
  have hh (i : ℕ) : H ≤ s.h i := stepH_ge hn hL₁ H (N - i)
  have hb (i : ℕ) (hi : i ≤ N) : 1 ≤ b i := by
    have hlow := (hrange i hi).1
    linarith only [hlow, hh i, h4]
  have hbp (i : ℕ) (hi : i < j) : 0 < b i := zero_lt_one.trans_le (hb i (hi.le.trans hj))
  have hsc (i : ℕ) : 4 ≤ s.M i ∧ 0 < s.u i ∧
      (s.M i : ℝ) ^ 6 * s.δ i / s.u i ^ 2 ≤ 64 :=
    hscales hn hL₁ ((le_max_left _ _).trans ((le_max_right _ _).trans hH)) (N - i)
  have hM (i : ℕ) : 1 ≤ s.M i := (by decide : 1 ≤ 4).trans (hsc i).1
  have hM' : (1 : ℝ) ≤ s.M j := by exact_mod_cast hM j
  have hjw : CL * s.M j ≤ (w : ℝ) := by simpa using hadmit j le_rfl
  have hM₄ : (4 : ℝ) ≤ s.M j := by exact_mod_cast (hsc j).1
  have hw' : (4 : ℝ) ≤ w := by nlinarith only [hM₄, hCL, hjw]
  have hw : 4 ≤ w := by exact_mod_cast hw'
  have hw₃ : 3 ≤ w := by omega
  have hδ : 0 ≤ s.δ j := by
    change 0 ≤ Real.log (s.h j) ^ D / s.h j ^ 3
    have hpos : 0 < s.h j := by linarith only [hh j, h4]
    exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hh j, h4])) _)
      (pow_nonneg hpos.le 3)
  have hlog : Real.log (s.h j) ^ 2 ≤ (w : ℝ) := by
    apply (Nat.le_ceil _ : Real.log (s.h j) ^ 2 ≤ (s.M j : ℝ)).trans
    exact (le_mul_of_one_le_left (by positivity) ((by norm_num : (1 : ℝ) ≤ 3).trans hCL)).trans hjw
  have hstrength := habsorb
    ((le_max_right _ _).trans ((le_max_right _ _).trans (hH.trans (hh j)))) hlog
  obtain ⟨F, W, hF, _, hA, _, hd⟩ :=
    hPrefix n hn φ hφ L hL K hgrid s CL β b Y j hCL hβ hbp (fun i _ => hM i) hj
      (hpre j hj) w hadmit
  have hD : (Y j).IsRegular K.sym 8 (s.M j) (s.u j) 64 (s.δ j) (s.ω j) :=
    (hpre j hj).1 j le_rfl
  rw [hsym] at hD hd
  have hsplit := square_density_response (by omega : 0 < n) φ β j b hw₃ hS
    Finset.univ (hcoef j) (zero_lt_one.trans_le (hb j hj)) (hsc j).2.1 hF hd h
  let R := angleResponse sqNorm (fun θ : Site w w → ℝ =>
    bareEnergy (Periods.square w w) K.geom j (fun z => tilt h (θ z)))
  let Q := angleResponse sqNorm (fun θ : Site w w → ℝ =>
    barePoly (Periods.square w w) Finset.univ (K.poly j) (b j) (fun z => tilt h (θ z)))
  let U := angleResponse sqNorm (smoothAnglesSum F h)
  have he : stiffnessSum h φ L w β j b - b j = b j * (R - 1) + Q + U := by
    rw [hsplit]
    change b j * R + Q + U - b j = _
    ring
  have hRf : |R - 1| ≤ BK * Real.exp (-cK * w) := by
    dsimp only [R]
    rw [angleResponse_eq_average]
    exact hkin w hw₃ j n e v h
  have hQf : |Q| ≤ BP * Real.exp (-cP * w) := hpoly w hw₃ j n (hb j hj) e v h
  have hUf : |U| ≤ 180 * Real.exp (-(2 * (w : ℝ) / (s.M j : ℝ))) :=
    smooth_response_side_bound hw (hM j) (hsc j).2.1 hδ (hsc j).2.2 hD hF hA h
  let tail := Real.exp (-(c * (w : ℝ) / (s.M j : ℝ)))
  have hRtail := (kinetic_strength_tail (zero_le_one.trans (hb j hj))
    (hrange j hj).2 hstrength hRf).trans (mul_le_mul_of_nonneg_left
      (exp_side_le hc.le hc₁ (Nat.cast_nonneg w) hM') (by positivity : 0 ≤ 2 * BK))
  have hQtail := hQf.trans (mul_le_mul_of_nonneg_left
    (exp_side_le hc.le hc₂ (Nat.cast_nonneg w) hM') hBP.le)
  have hUtail : |U| ≤ 180 * tail := by
    refine hUf.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    exact neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₃ (Nat.cast_nonneg w)) (by positivity))
  rw [he]
  change |b j * (R - 1) + Q + U| ≤ (2 * BK + BP + 180) * tail
  calc
    _ ≤ |b j * (R - 1)| + |Q| + |U| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2 * BK * tail + BP * tail + 180 * tail :=
      add_le_add (add_le_add hRtail hQtail) hUtail
    _ = _ := by ring

end SigmaModel
