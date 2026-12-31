module

public import SigmaModel.Statements.Del.Refinement
public import SigmaModel.Proofs.Del.CompactProfile.Reference
public import SigmaModel.Proofs.Del.SmoothIncrement.Remainder
public import SigmaModel.Proofs.Del.SmoothIncrement.Strip
public import SigmaModel.Proofs.Del.SmoothIncrement.Fold
public import SigmaModel.Proofs.Del.SmoothIncrement.Density
import Mathlib.Topology.Order.LeftRightNhds

/-!
# DelSmoothIncrement
P2:L4476–4488 and P2:L4507. The compact remainder and the strip correction
vanish uniformly. Sampling the homogeneous quadratic increment gives the
difference of the continuum half Dirichlet energies.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open Compact Del Stiff Sampling MeasureTheory Filter SigmaModel.Pred

noncomputable section

private theorem combined_kernel_decay {R L : ℕ} [NeZero R] {J a α A E cK : ℝ}
    (hα : 0 ≤ α) (hA : 0 ≤ A) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    {K K₀ : Matrix (Site R R) (Site R R) ℝ} (hs : StripBound L α A E cK K K₀)
    (hK₀ : ∀ x y, |K₀ x y| ≤ J * Real.exp (-a * siteDist x y)) (x y : Site R R) :
    |K x y| ≤ (J + A / L * (1 + E)) * Real.exp (-2 * (min a cK / 2) * siteDist x y) := by
  have hd : (0 : ℝ) ≤ siteDist x y := by positivity
  have ht : stripWeight L α E x ≤ 1 + E := by
    have h₁ : Real.exp (-α * cutDistance x / L) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity))
    have h₂ : Real.exp (-α * cutDistance x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    unfold stripWeight
    linarith [mul_le_mul_of_nonneg_left h₂ hE]
  have hdiff := (hs x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (show 0 ≤ A / (L : ℝ) by positivity)) (Real.exp_nonneg _))
  have h₁ : Real.exp (-cK * siteDist x y) ≤
      Real.exp (-2 * (min a cK / 2) * siteDist x y) := by
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right a cK) hd]
  have h₂ : Real.exp (-a * siteDist x y) ≤
      Real.exp (-2 * (min a cK / 2) * siteDist x y) := by
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left a cK) hd]
  have he := abs_sub_le (K x y) (K₀ x y) 0
  simp only [sub_zero] at he
  refine he.trans ((add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    ((hK₀ x y).trans (mul_le_mul_of_nonneg_left h₂ hJ))).trans_eq ?_)
  ring

private theorem penalty_small {R : ℕ} [NeZero R] {rad h B : ℝ} {o : Site R R}
    {q q' : Spins R 3} {v w : JoinContField} (Q : SamplePair rad h B o v w q q')
    {t : Tests} (hδ : 0 < t.δ) (hBδ : B * h ≤ Real.sqrt t.δ) :
    t.V q' = t.V q := by
  refine penalty_eq_of_small_changed_bonds t hδ Q.agrees fun e he => ?_
  have hf := Q.window
  have hd : (siteDist e.1 e.tip : ℝ) ≤ 1 := by exact_mod_cast Bg.PathGeometry.dist_step_le e
  have he₁ : (siteDist e.1 o : ℝ) ≤ (siteDist e.1 e.tip : ℝ) + siteDist e.tip o := by
    exact_mod_cast Bg.PathGeometry.dist_triangle e.1 e.tip o
  have he₂ : (siteDist e.tip o : ℝ) ≤ (siteDist e.1 e.tip : ℝ) + siteDist e.1 o := by
    rw [Bg.PathGeometry.dist_comm e.1 e.tip]
    exact_mod_cast Bg.PathGeometry.dist_triangle e.tip e.1 o
  have hxy : h * (siteDist e.1 o : ℝ) ≤ 10 * (rad + 5) ∧
      h * (siteDist e.tip o : ℝ) ≤ 10 * (rad + 5) := by
    have hh := mul_le_mul_of_nonneg_left hd hf.spacing.le
    rcases he with he | he
    · have hb := hf.change_bound he
      have hh₂ := mul_le_mul_of_nonneg_left he₂ hf.spacing.le
      constructor <;> linarith [hf.radius, hf.spacing_le]
    · have hb := hf.change_bound he
      have hh₁ := mul_le_mul_of_nonneg_left he₁ hf.spacing.le
      constructor <;> linarith [hf.radius, hf.spacing_le]
  have h₁ := (Q.first.bond_bound hf Q.derivative_nonneg hxy.1 hxy.2).trans hBδ
  have h₂ := (Q.second.bond_bound hf Q.derivative_nonneg hxy.1 hxy.2).trans hBδ
  have hs := Real.sq_sqrt hδ.le
  have h₁' : chord q e ^ 2 ≤ t.δ := (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans_eq hs
  have h₂' : chord q' e ^ 2 ≤ t.δ := (pow_le_pow_left₀ (norm_nonneg _) h₂ 2).trans_eq hs
  exact ⟨by linarith only [h₁', hδ], by linarith only [h₂', hδ]⟩

private theorem budget_sum {U V J F T L Y eps : ℝ}
    (h : U = V - (J + F) / 4)
    (hV : |V| ≤ eps / 5) (hJ : |J - L| ≤ eps / 5) (hF : |F| ≤ eps / 5)
    (hL : |L + 4 * T| ≤ eps / 5) (hT : |T - Y| ≤ eps / 5) :
    |U - Y| ≤ eps := by
  simp only [abs_le] at *
  constructor <;> linarith [hV.1, hV.2, hJ.1, hJ.2, hF.1, hF.2, hL.1, hL.2, hT.1, hT.2]

end
end SigmaModel.DelSmoothIncrement

namespace SigmaModel

open Compact Del Stiff Sampling Filter SigmaModel.Pred
open DelSmoothIncrement

theorem DelSmoothIncrement.proof : DelSmoothIncrement.Stmt := by
  intro L r hr rad B hrad hB modulus hmod₀ hmod eps heps
  obtain ⟨_, hL, _, _, ht, hh, hCL, hcsp, hη, hα, hA, hE, hcK, hM, hM', _⟩ := hr
  obtain ⟨_, _, _, _, hτ, hτ1, _, _, _, _, _, _, _, hδ, _⟩ := ht
  have hBp : 0 < B := by linarith
  obtain ⟨M, J, a, hMp, hJ, ha, href⟩ := DelCompactProfileEnergy.reference_bounds r.F hh hCL
  let J' := J + r.A / L * (1 + r.E)
  let a' := min a r.cK / 2
  have hJ' : 0 < J' := by dsimp [J']; positivity
  have ha' : 0 < a' := half_pos (lt_min ha hcK)
  obtain ⟨Cr, hCr, hrem⟩ := remainder_increment_small hτ hτ1 hcsp hJ' ha' hη
    (show 0 < max (r.M 4) r.M' by positivity)
  obtain ⟨Cs, hCs, hstrip⟩ := strip_increment_small (L := L) (by omega) hα hA hE.le hcK
  let Cr' := Cr * ((4 * rad + 10) ^ 3 * B ^ 4 + 1)
  let Cs' := Cs * (B + 2) ^ 2 * (2 * rad + 3)
  let Cθ := (4 * rad + 11) ^ 2 * (4 * B) * M + (2 * rad + 7) ^ 2 * (4 * B)
  let CN := (4 * (B + 2) ^ 2 * (2 * rad + 3) ^ 2 + (4 * rad + 11) ^ 2 * (2 * B ^ 2)) * M
  let Cb := (4 * rad + 11) ^ 2 * (8 * M * B ^ 2)
  have hrad₀ : 0 < rad := by linarith
  have hCr' : 0 < Cr' := by dsimp [Cr']; positivity
  have hCs' : 0 < Cs' := by dsimp [Cs']; positivity
  have hCθ : 0 < Cθ := by dsimp [Cθ]; positivity
  have hCN : 0 < CN := by dsimp [CN]; positivity
  have hCb : 0 < Cb := by dsimp [Cb]; positivity
  let θ := eps / (10 * Cθ)
  let N := max 2 (10 * CN / eps)
  let b₀ := max 1 (5 * Cb / eps)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hN₂ : 2 ≤ N := le_max_left _ _
  have hN : 0 < N := by linarith
  have hθbudget : Cθ * θ = eps / 10 := by dsimp [θ]; field_simp
  have hNbudget : CN / N ≤ eps / 10 := by
    have hb := (div_le_iff₀ heps).mp (le_max_right 2 (10 * CN / eps))
    exact (div_le_iff₀ hN).mpr (by linarith)
  have hsmall : {s | modulus s < θ} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    hmod (gt_mem_nhds hθ)
  obtain ⟨d, hd, hdmod⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  have hdpos : 0 < d := hd
  let h₀ := min 1 (min (r.t.τ / (6 * B)) (min (Real.sqrt r.t.δ / B)
    (min (1 / (2 * (r.s₀ : ℝ) + 4)) (min (1 / N) (min (d / (2 * N))
      (min (eps / (5 * Cr')) (eps / (5 * Cs'))))))))
  have hsqrt : 0 < Real.sqrt r.t.δ := Real.sqrt_pos.2 hδ
  refine ⟨h₀, b₀, by dsimp [h₀]; positivity, le_max_left _ _, ?_⟩
  intro H β R hs D hD i
  let _ := (r.schedule H β R).levelNeZero hs false i
  intro hb h hp hh₀ hside o v w hv hw he hdB hdmod' q q' hq hq' hagree hread
  change h ≤ h₀ at hh₀
  dsimp [h₀] at hh₀
  simp only [le_min_iff] at hh₀
  obtain ⟨hh₁, hhτ, hhδ, hhs, hhN, hhd, hhCr, hhCs⟩ := hh₀
  have hhN' : h * N ≤ 1 := (le_div_iff₀ hN).mp hhN
  have hdist : h * N < d := by
    have hmul := (le_div_iff₀ (show 0 < 2 * N by positivity)).mp hhd
    linarith [mul_pos hp hN]
  have hosc (x : E2) (hx : x ∈ joinContRegion (200 * (rad + 10)))
      (y : E2) (hy : y ∈ joinContRegion (200 * (rad + 10))) (hxy : ‖x - y‖ ≤ h * N) :
      ‖fderiv ℝ v x - fderiv ℝ v y‖ + ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ θ := by
    by_cases heq : x = y
    · simp [heq, hθ.le]
    · have hhpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      exact (hdmod' x hx y hy).trans (hdmod ⟨hhpos, hxy.trans_lt hdist⟩).le
  let U : Spins ((r.schedule H β R).sideAt false i) 3 → ℝ := (D.laws false).U i
  let K := D.K false i
  let K₀ := planeFold ((r.schedule H β R).sideAt false i) (convKer (D.κ i))
  let b := D.b i.val
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  have hb' : 0 < b := by linarith
  have hlevel := hD.2.1 i
  obtain ⟨_, _, hsum, hmom, hsecond, hK₀⟩ := href hb1 hlevel.2.2.1
  have hstrip' : StripBound L r.α r.A r.E r.cK K K₀ := hlevel.2.2.2.2.1
  have hK := combined_kernel_decay hα.le hA.le hE.le hJ.le hstrip' (hK₀ _)
  have Q : SamplePair rad h B o v w q q' :=
    ⟨⟨hrad, hp, hh₁, hside⟩, hBp.le, ⟨hv, fun x hx => (hdB x hx).1, fun x hx => (hread x hx).1⟩,
      ⟨hw, fun x hx => (hdB x hx).2, fun x hx => (hread x hx).2⟩, hagree, he⟩
  have hhτ' := (le_div_iff₀ (show 0 < 6 * B by positivity)).mp hhτ
  have hBs : B * h ≤ 1 / 2 := by linarith
  have hs' : 2 * r.s₀ + 4 ≤ Nat.ceil (rad / h) := by
    have hmul := (le_div_iff₀ (show 0 < 2 * (r.s₀ : ℝ) + 4 by positivity)).mp hhs
    have hle : 2 * (r.s₀ : ℝ) + 4 ≤ rad / h :=
      (le_div_iff₀ hp).mpr (by linarith)
    exact_mod_cast hle.trans (Nat.le_ceil _)
  have hV : |remainder K U q' - remainder K U q| ≤ eps / 5 :=
    (hrem (hlevel.1 false).1 hK (hlevel.1 false).2 Q.window hBp.le (by linarith) hBs
      hs' hq hq' hagree Q.first Q.second).trans
      (by have ht := (le_div_iff₀ (show 0 < 5 * Cr' by positivity)).mp hhCr; linarith)
  have hP := penalty_small Q hδ (by simpa [mul_comm] using (le_div_iff₀ hBp).mp hhδ)
  have hS := (hstrip hstrip' Q.window hBp.le hagree Q.first Q.second).trans
    (show Cs' * h ≤ eps / 5 from by
      have ht := (le_div_iff₀ (show 0 < 5 * Cs' by positivity)).mp hhCs
      linarith)
  have hJ := (Q.fold_linear_error hN hhN' hθ.le hosc hsum hmom).trans
    (show ((4 * rad + 11) ^ 2 * (4 * B * θ) +
        (4 * (B + 2) ^ 2 * (2 * rad + 3) ^ 2 + (4 * rad + 11) ^ 2 * (2 * B ^ 2)) / N) * M
      ≤ eps / 5 from by
        calc
          _ = (4 * rad + 11) ^ 2 * (4 * B) * M * θ + CN / N := by dsimp [CN]; ring
          _ ≤ Cθ * θ + CN / N := by
            have ht : 0 ≤ (2 * rad + 7) ^ 2 * (4 * B) * θ := by positivity
            dsimp [Cθ]
            nlinarith only [ht]
          _ ≤ eps / 5 := by linarith only [hθbudget, hNbudget])
  have hI := (Q.linear_moment_comparison (summable_momentWeight hsum) (div_nonneg hMp.le hb'.le)
    hsecond).trans (show (4 * rad + 11) ^ 2 * (8 * (M / b) * B ^ 2) ≤ eps / 5 from by
      have hc : Cb / b ≤ eps / 5 := by
        have ht := (div_le_iff₀ heps).mp ((le_max_right 1 (5 * Cb / eps)).trans hb)
        exact (div_le_iff₀ hb').mpr (by linarith)
      convert hc using 1
      dsimp [Cb]
      ring)
  have hT := (density_increment_riemann hrad hp hh₁ hBp.le hθ.le hv hw he hdB
    (fun x hx y hy hxy => hosc x hx y hy (hxy.trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hN₂ hp.le)))).trans
    (show (2 * rad + 7 * h) ^ 2 * (4 * B * θ) ≤ eps / 5 from by
      have hpow : (2 * rad + 7 * h) ^ 2 ≤ (2 * rad + 7) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have ht := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 4 * B * θ by positivity)
      have hnon : 0 ≤ (4 * rad + 11) ^ 2 * (4 * B) * M * θ := by positivity
      dsimp [Cθ] at hθbudget
      nlinarith only [ht, hnon, hθbudget, heps])
  refine budget_sum ?_ hV hJ hS (by simpa only [mul_assoc] using hI) hT
  change spinEnergy r.t U q' - spinEnergy r.t U q = _
  unfold spinEnergy
  rw [hP]
  have heq := quadratic_increment K q q'
  have hsplit :
      (∑ x, ∑ y, K x y * chordIncrement q q' x y) =
        (∑ x, ∑ y, K₀ x y * chordIncrement q q' x y) +
          ∑ x, ∑ y, (K x y - K₀ x y) * chordIncrement q q' x y := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsplit] at heq
  unfold remainder
  linarith

end SigmaModel
