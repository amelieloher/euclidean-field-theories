module

public import SigmaModel.Proofs.Replace.Compare.ForceControl
public import SigmaModel.Proofs.Replace.Compare.Defect
public import SigmaModel.Proofs.Replace.Compare.Poincare
public import SigmaModel.Proofs.Replace.Compare.Scaling
public import SigmaModel.Proofs.Replace.Growth.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # CompactReplaceCompare (P2:L1292–1318). -/

public section

open SigmaModel.Compact SigmaModel.Replace SigmaModel.Replace.Compare
open scoped Matrix

namespace SigmaModel

noncomputable section

private theorem norm_sum_bound {R : ℕ} [NeZero R] {P : Problem R}
    {l : ℝ} (H : LocalBox P l) (z : Site R R → Amb 3)
    (hz : ∀ x ∉ ball P.x (radius (l/2)), z x = 0) {j : ℝ} (hj : 1 ≤ j) :
    ∑ x, ‖z x‖ ≤ (2*l)^(3-2/j) * (∑ e : Bond R, ‖diff z e‖^j)^(1/j) := by
  have hl := H.largeRadius
  apply (square_poincare H.radius_side P.x z hz hj).trans
  have hj0 : 0 < j := by linarith
  have hpow : 0 ≤ 3-2/j := by
    have := (div_le_iff₀ hj0).mpr (show 2 ≤ 3*j by linarith)
    linarith
  gcongr
  linarith [H.radius_le, H.largeRadius]

private theorem defect_bound {rate : ℝ} {B : ℝ} (_hB : 0 < B)
    (hdef : ∀ R : ℕ, ∀ [NeZero R], ∀ D : Matrix (Site R R) (Site R R) ℝ,
      D.transpose = D → (∀ x, ∑ y, D x y = 0) →
      ∀ (A : Finset (Site R R)) (z q : Site R R → Amb 3) (b s : ℝ), 0 ≤ b → 0 ≤ s →
        (∀ x ∉ A, z x = 0) →
        (∀ x ∈ A, ∀ y, ‖q y-q x‖ ≤ b*siteDist x y) →
        (∑ x ∈ A, rowSq rate D x) ≤ s^2 →
        |matrixPair D z q| ≤ B*b*s*Real.sqrt (∑ e : Bond R, ‖diff z e‖^2))
    {R : ℕ} [NeZero R] {P : Problem R} {l c C eps : ℝ} (H : LocalBox P l)
    (hquad : P.Quadratic c C rate eps) (heps : 0 < eps)
    (z : Site R R → Amb 3) (hz : ∀ x ∉ ball P.x (radius (l/2)), z x = 0) :
    |matrixPair (P.K-P.Kbar) z (Replace.ambient P.q)| ≤
      (2*B)*eps*Real.sqrt l*P.u*Real.sqrt (∑ e : Bond R, ‖diff z e‖^2) := by
  have hu := H.u_pos
  have hl := H.largeRadius
  have hsym : (P.K-P.Kbar).transpose = P.K-P.Kbar := by
    rw [Matrix.transpose_sub,hquad.1.1,hquad.2.1.1]
  have hzero (x : Site R R) : ∑ y, (P.K-P.Kbar) x y = 0 := by
    simp [Finset.sum_sub_distrib, hquad.1.2.1, hquad.2.1.2.1]
  have hrows := hquad.2.2.1 P.x (radius (l/2)) H.radius_pos (by
    have hs := H.radius_side
    omega)
  have hrow : ∑ x ∈ ball P.x (radius (l/2)), rowSq rate (P.K-P.Kbar) x ≤
      (eps*Real.sqrt l)^2 := by
    unfold rowSq
    rw [mul_pow, Real.sq_sqrt (by linarith [H.largeRadius] : 0 ≤ l)]
    apply hrows.trans
    gcongr
    linarith [H.radius_le, H.largeRadius]
  calc
    _ ≤ B*(2*P.u)*(eps*Real.sqrt l)*Real.sqrt (∑ e : Bond R, ‖diff z e‖^2) :=
      hdef R (P.K-P.Kbar) hsym hzero _ z (Replace.ambient P.q)
        (2*P.u) (eps*Real.sqrt l) (by positivity) (by positivity) hz
        (fun x hx y => H.chord_dist_bound hx y) hrow
    _ = _ := by ring

private theorem test_inequality {R : ℕ} [NeZero R] {d : Tests} {c C rate a G D F u l eps : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hlam : 0 ≤ lambda d) (hg : GradientBounds d c a G)
    {K Kbar : Matrix (Site R R) (Site R R) ℝ}
    (hK : IsQuadratic c C rate K) (hKbar : IsQuadratic c C rate Kbar)
    (q v : Site R R → Amb 3)
    (heuler : fderiv ℝ (objective d c Kbar) v (q-v) = 0)
    (hd : |matrixPair (K-Kbar) (q-v) q| ≤
      D*eps*Real.sqrt l*u*Real.sqrt (∑ e : Bond R, ‖diff (q-v) e‖^2))
    (hf : |fderiv ℝ (objective d c K) q (q-v)| ≤
      F*scale (lambda d) u*u^2*∑ x, ‖(q-v) x‖) :
    a*energy (lambda d) (q-v) Finset.univ ≤
      D*eps*Real.sqrt l*u*Real.sqrt (∑ e : Bond R, ‖diff (q-v) e‖^2) +
      F*scale (lambda d) u*u^2*∑ x, ‖(q-v) x‖ := by
  have henergy := energy_le_fderiv hc ha hlam hg hKbar q v heuler
  have hdiff := objective_difference hK.1 hKbar.1
    (hg.smooth.differentiable (by norm_num)) q (q-v)
  rw [hdiff] at henergy
  apply henergy.trans
  rw [sub_eq_add_neg]
  apply (le_abs_self _).trans ((abs_add_le _ _).trans ?_)
  rw [abs_neg, add_comm]
  exact add_le_add hd hf

private theorem scale_field_comparison {a D F : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (hF : 0 ≤ F) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, ∀ [NeZero R], ∀ (P : Problem R) (l eps : ℝ),
      LocalBox P l → 0 ≤ eps → ∀ (z : Site R R → Amb 3),
      (∀ x ∉ ball P.x (radius (l/2)), z x = 0) →
      a*energy (lambda P.d) z Finset.univ ≤
        D*eps*Real.sqrt l*P.u*Real.sqrt (∑ e : Bond R, ‖diff z e‖^2) +
        F*scale (lambda P.d) P.u*P.u^2*∑ x, ‖z x‖ →
      energy (lambda P.d) z Finset.univ ≤ B*scale (lambda P.d) P.u*l^2*P.u^2*
        (eps^2/l+(l*P.u)^(5/3:ℝ)) := by
  obtain ⟨B,hB,hscale⟩ := scale_comparison ha hD hF
  refine ⟨B,hB,?_⟩
  intro R inst P l eps H heps z hz htest
  let E := energy (lambda P.d) z Finset.univ
  let S := ∑ e : Bond R, ‖diff z e‖^2
  let T := ∑ e : Bond R, ‖diff z e‖^(5/2:ℝ)
  let Z := ∑ x, ‖z x‖
  have hE : E = S + lambda P.d*T := by
    simp [E,S,T,energy,W,p,Finset.sum_add_distrib,Finset.mul_sum]
  have hS : 0 ≤ S := Finset.sum_nonneg fun e _ => sq_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun e _ => Real.rpow_nonneg (norm_nonneg _) _
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun x _ => norm_nonneg _
  have hlam := H.lam_pos
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hlu' : l*P.u ≤ 1 := (le_div_iff₀ H.u_pos).mp H.radiusBound
  have hS' : S ≤ E := by rw [hE]; linarith [mul_nonneg hlam.le hT]
  have hT' : lambda P.d*T ≤ E := by rw [hE]; linarith
  have hz2 : Z ≤ (2*l)^(3-2/(2:ℝ))*S^(1/(2:ℝ)) := by
    simpa only [Real.rpow_two, Z, S] using norm_sum_bound H z hz (by norm_num : (1:ℝ) ≤ 2)
  have hzp : Z ≤ (2*l)^(3-2/(5/2:ℝ))*T^(1/(5/2:ℝ)) :=
    norm_sum_bound H z hz (by norm_num)
  exact hscale E S T Z l P.u (lambda P.d) eps hE0 hS hT hZ (by linarith [H.largeRadius])
    H.u_pos hlu' hlam heps hS' hT' hz2 hzp htest

private theorem compare_of (hgrowth : CompactReplaceGrowth.Stmt)
    (hquartic : CompactQuarticJets.Stmt) : CompactReplaceCompare.Stmt := by
  intro c C rate hc hC hrate
  obtain ⟨a,G,ha,hG,hg⟩ := gradientBounds_of_growth hgrowth hc
  obtain ⟨D,hD,hdef⟩ := sparse_pair_bound hrate
  obtain ⟨F,hF,hforce⟩ := local_force_bound hc hC hrate hG hg hquartic
  obtain ⟨B,hB,hscale⟩ := scale_field_comparison ha (show 0 ≤ 2*D by positivity) hF.le
  refine ⟨B,hB,?_⟩
  intro CL cr agr hCL hcr hagr
  obtain ⟨τ₀,u₀,hτ,hu,hu1,hf⟩ := hforce CL cr agr hCL hcr hagr
  refine ⟨τ₀,u₀,hτ,hu,hu1,?_⟩
  intro eps heps R inst P hquad hreg hlocal hτ' hu' hstation l hl hlu v hv heuler
  let H : LocalBox P l := ⟨hlocal,hu'.trans hu1,hl,hlu⟩
  let q := Replace.ambient P.q
  let z := q-v
  have hz (x : Site R R) (hx : x ∉ ball P.x (radius (l/2))) : z x = 0 := by
    change q x-v x = 0
    rw [hv x hx]
    simp [q, Replace.ambient, SigmaModel.ambient]
  have hd := defect_bound hD hdef H hquad heps z hz
  have hforce := hf R P l H hquad.1 hreg hstation hτ' hu' z hz
  have htest := test_inequality hc ha H.lam_pos.le (hg P.d hlocal.1)
    hquad.1 hquad.2.1 q v (heuler z hz) hd hforce
  exact hscale R P l eps H heps.le z hz htest

theorem CompactReplaceCompare.proof : CompactReplaceCompare.Stmt :=
  compare_of CompactReplaceGrowth.proof CompactQuarticJets.proof

end
end SigmaModel
