module

public import SigmaModel.Proofs.Replace.Compare.Force
public import SigmaModel.Proofs.Compact.Quartic.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local force bound with uniform constants (P2:L1292–1300). -/

public section

open SigmaModel.Compact SigmaModel.Bg
open scoped Matrix

namespace SigmaModel.Replace.Compare

noncomputable section

variable {R : ℕ} [NeZero R]

private theorem unit_force {c a B C rate D CL cr : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hB : 0 < B) (hD : 0 < D)
    {P : Problem R} {l : ℝ} (H : LocalBox P l) (hK : IsQuadratic c C rate P.K)
    (hg : GradientBounds P.d c a B)
    (hm : ∀ x : Site R R, ∑ y, (siteDist x y : ℝ)^2 *
      Real.exp (-2*rate*siteDist x y) ≤ D) (hstation : P.Stationary)
    (hU : IsRegularEnergy P.d.τ CL cr P.U)
    {x : Site R R} (hx : x ∈ ball P.x (radius (l/2)))
    (hR : ∀ v : Amb 3, ‖v‖ ≤ 1 → |jet (remainder P.K P.U) P.q ![x] ![v]| ≤ P.u^2)
    (v : Amb 3) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (objective P.d c P.K) (Replace.ambient P.q) (Pi.single x v)| ≤
      (2+2*C*D+16*B)*scale (lambda P.d) P.u*P.u^2 := by
  let F := fderiv ℝ (objective P.d c P.K) (Replace.ambient P.q)
  let b := inner ℝ (P.q x : Amb 3) v
  let t := spinProj (P.q x) v
  have hv' : v = t+b • (P.q x : Amb 3) := by
    dsimp [t,b,spinProj]
    abel
  have hsingle : Pi.single x v = Pi.single x t +
      b • (Pi.single x (P.q x : Amb 3) : Site R R → Amb 3) := by
    rw [hv']
    simp [Pi.single_add, Pi.single_smul]
  have hchart : P.q ∈ chart P.d.τ := fun e =>
    (H.localData.2.1 e).trans (by linarith [H.tau_pos])
  have htan := tangent_force_eq (K := P.K) hU (hg.smooth.differentiable (by norm_num)) hchart x v
  have hstan := hstation x (H.mem_stationary hx) v hv
  have hrem := hR v hv
  have hδ8 : P.d.δ^8 ≤ P.u^2 := by
    apply (pow_le_pow_left₀ H.delta_pos.le H.localData.2.2.1 8).trans
    exact pow_le_pow_of_le_one H.u_pos.le H.small (by norm_num)
  have ht : |F (Pi.single x t)| ≤ 2*P.u^2 := by
    change |fderiv ℝ (objective P.d c P.K) (Replace.ambient P.q)
      (Pi.single x (spinProj (P.q x) v))| ≤ _
    rw [htan]
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith [hstan.trans hδ8, hrem]
  have hn := objective_normal_bound hc hC hB hD H hK hg hm hx
  have hb : |b| ≤ 1 := by
    dsimp [b]
    exact (abs_real_inner_le_norm _ _).trans (by simpa using hv)
  have hscale : 1 ≤ scale (lambda P.d) P.u := by
    unfold scale
    linarith [mul_nonneg H.lam_pos.le (Real.sqrt_nonneg P.u)]
  change |F (Pi.single x v)| ≤ _
  rw [hsingle, map_add, map_smul, smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hn' : |b| * |F (Pi.single x (P.q x : Amb 3))| ≤
      (2*C*D+16*B)*scale (lambda P.d) P.u*P.u^2 := by
    apply (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans
    simpa [F] using hn
  apply (add_le_add ht hn').trans
  have hh := mul_le_mul_of_nonneg_right hscale (by positivity : 0 ≤ 2*P.u^2)
  nlinarith

private theorem sum_single (z : Site R R → Amb 3) :
    ∑ x, Pi.single x (z x) = z := by
  classical
  funext y
  simp [Finset.sum_apply, Pi.single_apply]

/-- Turn the unit-vector estimate into a bound on the whole test field. -/
theorem force_sum_of_unit (F : (Site R R → Amb 3) →L[ℝ] ℝ) (A : Finset (Site R R))
    (z : Site R R → Amb 3) {B : ℝ} (_hB : 0 ≤ B)
    (hz : ∀ x ∉ A, z x = 0)
    (h : ∀ x ∈ A, ∀ v : Amb 3, ‖v‖ ≤ 1 → |F (Pi.single x v)| ≤ B) :
    |F z| ≤ B * ∑ x, ‖z x‖ := by
  classical
  have hbound (x : Site R R) : |F (Pi.single x (z x))| ≤ B*‖z x‖ := by
    by_cases hx : x ∈ A
    · by_cases hv : z x = 0
      · simp [hv]
      let v := ‖z x‖⁻¹ • z x
      have hn := norm_pos_iff.mpr hv
      have hv1 : ‖v‖ ≤ 1 := by
        simp [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), hn.ne']
      have hval : z x = ‖z x‖ • v := by
        simp [v, smul_smul, hn.ne']
      calc
        _ = ‖z x‖ * |F (Pi.single x v)| := by
          conv_lhs => rw [hval, Pi.single_smul, map_smul, smul_eq_mul, abs_mul,
            abs_of_nonneg (norm_nonneg _)]
        _ ≤ _ := by rw [mul_comm B]; gcongr; exact h x hx v hv1
    · simp [hz x hx]
  conv_lhs => rw [← sum_single z, map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => hbound x

/-- The constants in the bound on the force precede the regular-energy bounds. -/
theorem local_force_bound {c C rate a B : ℝ} (hc : 0 < c) (hC : 0 < C) (hrate : 0 < rate)
    (hB : 0 < B) (hg : ∀ d : Tests, d.Valid → GradientBounds d c a B)
    (hquartic : CompactQuarticJets.Stmt) :
    ∃ F : ℝ, 0 < F ∧ ∀ CL cr agr : ℝ, 0 < CL → 0 < cr → 0 < agr →
      ∃ τ₀ u₀ : ℝ, 0 < τ₀ ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ R : ℕ, ∀ [NeZero R], ∀ (P : Problem R) (l : ℝ), LocalBox P l →
        IsQuadratic c C rate P.K → P.Regular CL cr agr → P.Stationary →
        P.d.τ ≤ τ₀ → P.u ≤ u₀ →
        ∀ z : Site R R → Amb 3, (∀ x ∉ ball P.x (radius (l/2)), z x = 0) →
        |fderiv ℝ (objective P.d c P.K) (Replace.ambient P.q) z| ≤
          F*scale (lambda P.d) P.u*P.u^2*∑ x, ‖z x‖ := by
  obtain ⟨D,hD,hm⟩ := exp_second_moment (show 0 < 2*rate by positivity)
  let F := 2+2*C*D+16*B
  refine ⟨F,by dsimp [F]; positivity,?_⟩
  intro CL cr agr hCL hcr hagr
  obtain ⟨J,η,τ₀,hJ,hη,hτ,hτ1,hQ⟩ :=
    hquartic 3 (by norm_num) CL cr C rate hCL hcr hC hrate
  let u₀ := min 1 (1/(8*J))
  refine ⟨τ₀,u₀,hτ,lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
  intro R inst P l H hK hreg hstation hτ' hu z hz
  have hupos := H.u_pos
  have hlam := H.lam_pos
  have hR : 3 ≤ R := by
    have hs := H.side_large
    have hl := H.radiusBound
    have hlarge := H.largeRadius
    have hr : (3:ℝ) ≤ R := by
      simp only [div_eq_mul_inv, one_mul] at hs hl
      linarith
    exact_mod_cast hr
  have hchart : P.q ∈ chart P.d.τ := fun e =>
    (H.localData.2.1 e).trans (by linarith [H.tau_pos])
  have hqr := (hQ R hR P.d.τ H.tau_pos hτ' P.U P.K hreg.1 hreg.2.1 hK.2.2.2).2
  have huτ : 2*P.u ≤ P.d.τ := by linarith [H.u_lt_tau, H.tau_pos]
  have huJ : P.u * (8*J) ≤ 1 := by
    apply (le_div_iff₀ (by positivity : 0 < 8*J)).mp
    exact hu.trans (min_le_right _ _)
  have hshort (x : Site R R) (hx : x ∈ ball P.x (radius (l/2))) :
      ∀ e : Bond R, (bondDistance x e : ℝ) ≤ (2*P.u)^(-1/2:ℝ) → chord P.q e ≤ 2*P.u := by
    intro e he
    apply H.short_chord_near hx e
    apply he.trans
    have h₁ := Real.rpow_le_rpow_of_nonpos H.u_pos
      (show P.u ≤ 2*P.u by linarith [H.u_pos]) (by norm_num : (-1/2:ℝ) ≤ 0)
    have h₂ := Real.rpow_le_rpow_of_exponent_ge H.u_pos H.small
      (by norm_num : (-1:ℝ) ≤ -1/2)
    rw [Real.rpow_neg_one] at h₂
    exact h₁.trans (by simpa [one_div] using h₂)
  apply force_sum_of_unit _ _ z (by dsimp [F,scale]; positivity) hz
  intro x hx v hv
  refine unit_force hc hC hB hD H hK (hg P.d H.localData.1)
    (fun x => by simpa [neg_mul] using hm R x) hstation hreg.1 hx ?_ v hv
  intro w hw
  calc
    _ ≤ J*(2*P.u)^3 := hqr P.q hchart (2*P.u) (by positivity) huτ x w hw (hshort x hx)
    _ ≤ P.u^2 := by
      nlinarith [mul_le_mul_of_nonneg_right huJ (sq_nonneg P.u)]

end
end SigmaModel.Replace.Compare
