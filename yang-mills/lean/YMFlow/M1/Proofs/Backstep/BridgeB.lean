module

public import YMFlow.M1.Proofs.Backstep.KBound
public import YMFlow.M1.Proofs.Backstep.Real
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Lib.Misc.PJ1
public import YMFlow.Lib.Misc.Misc01

/-!
# Backstep, helper: the means and covariances of the two Gaussian fields on `Ŷ`

`μ = 1_Ŷ J^Λ B`, `Γ = 1_Ŷ 1_Ŷ Γ^Λ δ` (torus, `K̃`) against `μ' = 1_Ŷ J B`, `Γ' = 1_Ŷ 1_Ŷ Γ δ` (`ℤ⁴`,
`K`): bounds and differences (Step 4 of the note, with Step 5 folded in).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open YMFlow

variable {N : ℕ}

/-- `J^Λ B` on the fine torus. -/
def JLT (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) (B : Field (Torus Lc) (Lie N)) :
    Field (Torus Lf) (Lie N) := fun e => ∑ f, jmapT p Lc Lf K e f • B f

/-- The mean `1_Ŷ J B` on `ℤ⁴`. -/
def meanZ (b R : ℕ) (μ : Field ℤ (Lie N)) : Field ℤ (Lie N) :=
  fun e => if Lib.Misc.HatLink b R e then μ e else 0

/-- The covariance `1_Ŷ 1_Ŷ Γ` on `ℤ⁴`. -/
def covZ (b R : ℕ) (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) :
    Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ :=
  fun q q' => if Lib.Misc.HatLink b R q.1 ∧ Lib.Misc.HatLink b R q'.1 then Γ q q' else 0

theorem pdist_le_of_hat {b R : ℕ} {x : Pt ℤ} (hx : Lib.Misc.InHat b R x) :
    (pdist x 0 : ℝ) ≤ b * R + b := by
  obtain ⟨k, hk⟩ := exists_coord_pdist x 0
  rw [hk]
  have h := hx k
  simp only [Pi.zero_apply, sub_zero]
  have : ((x k).natAbs : ℤ) ≤ (b : ℤ) * R + b := by
    rw [Int.natCast_natAbs, abs_le]; constructor <;> nlinarith
  exact_mod_cast this

theorem pdist_le_of_box {R : ℕ} {x : Pt ℤ} (hx : InCube 0 R x) : (pdist x 0 : ℝ) ≤ R := by
  obtain ⟨k, hk⟩ := exists_coord_pdist x 0
  rw [hk]
  have h := hx k
  simp only [Pi.zero_apply, sub_zero] at h ⊢
  have : ((x k).natAbs : ℤ) ≤ R := by rw [Int.natCast_natAbs]; exact h
  exact_mod_cast this

theorem norm_boxField_le {L : ℕ+} {R : ℕ} {B : Field (Torus L) (Lie N)} {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ f, ‖B f‖ ≤ r) (g : Link ℤ) : ‖Lib.Misc.boxField R B g‖ ≤ r := by
  by_cases h : InBox R g
  · rw [Lib.Misc.boxField_of B h]; exact hB _
  · rw [Lib.Misc.boxField_of_not B h, norm_zero]; exact hr

variable {p : BlockParams} {c C η ν' w : ℝ} {Kt Km : Kern} {Lc Lf : ℕ+} {R : ℕ}

theorem abs_jmapT_le (hVI : Fluctuation.PartVI p c C Kt) (hc : 0 < c) (hLf : (Lf : ℕ) = p.b * Lc)
    (e : Link (Torus Lf)) (f : Link (Torus Lc)) : |jmapT p Lc Lf Kt e f| ≤ C := by
  refine ((hVI Lc Lf hLf).2.2.2.2.2.2.2.2.2.1 e f).trans ?_
  have hC : 0 ≤ C := by
    have h0 := (hVI Lc Lf hLf).2.2.2.2.2.2.2.2.1 e e
    by_contra hneg
    have : C * Real.exp (-(c * (ldist e e : ℝ))) < 0 :=
      mul_neg_of_neg_of_pos (not_le.1 hneg) (Real.exp_pos _)
    linarith [abs_nonneg (gammaT p Lc Lf Kt e e)]
  have : Real.exp (-(c * (pdist e.1 (coarsePt hLf f.1) : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ pdist e.1 (coarsePt hLf f.1) := by positivity
    nlinarith)
  nlinarith

theorem mul_exp_neg_le {c C x : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hx : 0 ≤ x) :
    C * Real.exp (-(c * x)) ≤ C := by
  have : Real.exp (-(c * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  nlinarith

theorem abs_gammaT_le (hVI : Fluctuation.PartVI p c C Kt) (hc : 0 < c) (hLf : (Lf : ℕ) = p.b * Lc)
    (hC : 0 ≤ C) (e e' : Link (Torus Lf)) : |gammaT p Lc Lf Kt e e'| ≤ C :=
  ((hVI Lc Lf hLf).2.2.2.2.2.2.2.2.1 e e').trans (mul_exp_neg_le hc hC (by positivity))

theorem abs_jmap_le (hIm : Fluctuation.PartI p c C Km) (hc : 0 < c) (hC : 0 ≤ C) (e f : Link ℤ) :
    |Km.jmap p e f| ≤ C :=
  (hIm.2.2.2.2.1 e f).trans (mul_exp_neg_le hc hC (by positivity))

theorem abs_gamma_le (hIm : Fluctuation.PartI p c C Km) (hc : 0 < c) (hC : 0 ≤ C) (e f : Link ℤ) :
    |Km.gamma p e f| ≤ C :=
  (hIm.2.2.2.1 e f).trans (mul_exp_neg_le hc hC (by positivity))

/-- `|1_Ŷ J^Λ B| ≤ 4(2R+1)⁴ C r`. -/
theorem norm_meanX_le (hVI : Fluctuation.PartVI p c C Kt) (hc : 0 < c) (hLf : (Lf : ℕ) = p.b * Lc)
    (hC : 0 ≤ C) (hR : 2 * R + 1 < (Lc : ℕ)) {B : Field (Torus Lc) (Lie N)}
    (hB0 : ∀ f, ¬ LinkOfCubeT (0 : Pt (Torus Lc)) R f → B f = 0) {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ f, ‖B f‖ ≤ r) (e : Link ℤ) :
    ‖meanX (Lib.Misc.HatLink p.b R) (JLT p Lc Lf Kt B) e‖ ≤ 4 * (2 * R + 1) ^ 4 * C * r := by
  unfold meanX
  split_ifs
  · show ‖∑ f, jmapT p Lc Lf Kt (projLink Lf e) f • B f‖ ≤ _
    rw [Lib.Misc.jL_eq_box p Kt hR B hB0]
    exact Lib.Misc.norm_sum_box_le _ _ (fun g _ => abs_jmapT_le hVI hc hLf _ _)
      (norm_boxField_le hr hB) hC hr
  · rw [norm_zero]; positivity

/-- `|1_Ŷ J B| ≤ 4(2R+1)⁴ C r`. -/
theorem norm_act_le (hIm : Fluctuation.PartI p c C Km) (hc : 0 < c) (hC : 0 ≤ C)
    {Bz : Field ℤ (Lie N)} (hB0 : ∀ g, ¬ InBox R g → Bz g = 0) {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ g, ‖Bz g‖ ≤ r) (e : Link ℤ) :
    ‖(Km.jmap p).act Bz e‖ ≤ 4 * (2 * R + 1) ^ 4 * C * r := by
  rw [Lib.Misc.act_eq_box _ Bz hB0]
  exact Lib.Misc.norm_sum_box_le _ _ (fun g _ => abs_jmap_le hIm hc hC _ _) hB hC hr

/-- The difference of the means. -/
theorem norm_mean_sub_le (hc : 0 < c) (hb : 1 ≤ p.b) (hLf : (Lf : ℕ) = p.b * Lc)
    (hIt : Fluctuation.PartI p c C Kt) (hVI : Fluctuation.PartVI p c C Kt)
    (hV : Fluctuation.PartV p η ν' c C Kt) (hKm : InClass η ν' Km) (hw : 0 ≤ w)
    (hW : (Kt - Km).wnorm ν' ≤ ENNReal.ofReal w) (hR : 2 * R + 1 < (Lc : ℕ))
    {B : Field (Torus Lc) (Lie N)}
    (hB0 : ∀ f, ¬ LinkOfCubeT (0 : Pt (Torus Lc)) R f → B f = 0) {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ f, ‖B f‖ ≤ r) (e : Link ℤ) :
    ‖meanX (Lib.Misc.HatLink p.b R) (JLT p Lc Lf Kt B) e - meanZ p.b R ((Km.jmap p).act (Lib.Misc.boxField R B)) e‖ ≤
      4 * (2 * R + 1) ^ 4 * (C * Lib.Misc.Sp c *
        Real.exp (-(c * ((Lc : ℕ) - 1 - (2 * p.b * R + 2 * p.b)))) + C * w) * r := by
  have hC := C_nonneg_of_bound hIt.2.2.2.1
  unfold meanX meanZ
  split_ifs with he
  · show ‖∑ f, jmapT p Lc Lf Kt (projLink Lf e) f • B f - _‖ ≤ _
    rw [Lib.Misc.jL_eq_box p Kt hR B hB0, Lib.Misc.act_eq_box _ _ (fun g hg => Lib.Misc.boxField_of_not B hg),
      ← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    refine Lib.Misc.norm_sum_box_le _ _ (fun g hg => ?_) (norm_boxField_le hr hB)
      (by have := Lib.Misc.Sp_nonneg c; positivity) hr
    refine (jmapT_sub_le hc hb hLf hIt hVI hV hKm hw hW e g).trans (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by have := Lib.Misc.Sp_nonneg c; positivity)
    have h1 := pdist_le_of_hat he.1
    have h2 := pdist_le_of_box (Lib.Misc.mem_boxLinks.1 hg).1
    have hb' : (0 : ℝ) ≤ p.b := by positivity
    have h3 : (p.b : ℝ) * pdist g.1 0 ≤ p.b * R := mul_le_mul_of_nonneg_left h2 hb'
    nlinarith
  · rw [sub_zero, norm_zero]
    have := Lib.Misc.Sp_nonneg c
    positivity

/-- The bounds of the covariances. -/
theorem abs_covX_le (hVI : Fluctuation.PartVI p c C Kt) (hc : 0 < c) (hLf : (Lf : ℕ) = p.b * Lc)
    (hC : 0 ≤ C) (q q' : Link ℤ × LieIdx N) :
    |covX (N := N) (Lib.Misc.HatLink p.b R) (gammaT p Lc Lf Kt) q q'| ≤ C := by
  unfold covX covMatT
  split_ifs
  · exact abs_gammaT_le hVI hc hLf hC _ _
  · rw [abs_zero]; exact hC
  · rw [abs_zero]; exact hC

theorem abs_covZ_le (hIm : Fluctuation.PartI p c C Km) (hc : 0 < c) (hC : 0 ≤ C)
    (q q' : Link ℤ × LieIdx N) : |covZ (N := N) p.b R (scalarCov (Km.gamma p)) q q'| ≤ C := by
  unfold covZ scalarCov
  split_ifs
  · exact abs_gamma_le hIm hc hC _ _
  · rw [abs_zero]; exact hC
  · rw [abs_zero]; exact hC

theorem abs_scalarCov_le (hIm : Fluctuation.PartI p c C Km) (hc : 0 < c) (hC : 0 ≤ C)
    (q q' : Link ℤ × LieIdx N) : |scalarCov (N := N) (Km.gamma p) q q'| ≤ C := by
  unfold scalarCov
  split_ifs
  · exact abs_gamma_le hIm hc hC _ _
  · rw [abs_zero]; exact hC

/-- The difference of the covariances. -/
theorem abs_cov_sub_le (hc : 0 < c) (hb : 1 ≤ p.b) (hLf : (Lf : ℕ) = p.b * Lc)
    (hIt : Fluctuation.PartI p c C Kt) (hVI : Fluctuation.PartVI p c C Kt)
    (hV : Fluctuation.PartV p η ν' c C Kt) (hKm : InClass η ν' Km) (hw : 0 ≤ w)
    (hW : (Kt - Km).wnorm ν' ≤ ENNReal.ofReal w) (q q' : Link ℤ × LieIdx N) :
    |covX (N := N) (Lib.Misc.HatLink p.b R) (gammaT p Lc Lf Kt) q q' -
        covZ (N := N) p.b R (scalarCov (Km.gamma p)) q q'| ≤
      C * Lib.Misc.Sp c * Real.exp (-(c * ((Lc : ℕ) - 1 - (2 * p.b * R + 2 * p.b)))) + C * w := by
  have hC := C_nonneg_of_bound hIt.2.2.2.1
  have hS := Lib.Misc.Sp_nonneg c
  unfold covX covZ covMatT scalarCov
  split_ifs with h1 h2
  · refine (gammaT_sub_le hc hLf hIt hVI hV hKm hw hW q.1 q'.1).trans (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have e1 := pdist_le_of_hat h1.1.1
    have e2 := pdist_le_of_hat h1.2.1
    have hL : ((Lc : ℕ) : ℝ) ≤ (Lf : ℕ) := by
      rw [hLf]; push_cast
      have : (1 : ℝ) ≤ p.b := by exact_mod_cast hb
      have : (0 : ℝ) ≤ (Lc : ℕ) := by positivity
      nlinarith
    nlinarith
  · rw [sub_zero, abs_zero]; positivity
  · rw [sub_zero, abs_zero]; positivity

end YMFlow.M1.Backstep
