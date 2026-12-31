module

public import SigmaModel.Proofs.Replace.Caccioppoli.Patch
public import SigmaModel.Proofs.Replace.Caccioppoli.LocalAlgebra

/-! Local differentiated energy estimate (P2:L1332–1344). -/

public section

namespace SigmaModel.ReplaceCaccioppoli

open Compact Replace

noncomputable section

variable {R : ℕ} [NeZero R]

namespace Patch

variable (Q : Patch R)

@[expose] def active (j : Fin 2) : Finset (Site R R) :=
  Finset.univ.filter fun x => Q.η x ≠ 0 ∨ Q.η (x+step R R j) ≠ 0

@[expose] def principal (i j : Fin 2) (x : Site R R) : ℝ :=
  (Q.η x ^ 2 + Q.η (x+step R R j)^2) * Q.A i j x *
    ‖forward (Q.ξ i) j x‖^2

@[expose] def cost (i j : Fin 2) (x : Site R R) : ℝ :=
  (Q.η (x+step R R j)-Q.η x)^2 * Q.A i j x *
    (‖Q.ξ i x‖^2 + ‖Q.ξ i (x+step R R j)‖^2)

theorem principal_nonneg (i j : Fin 2) (x : Site R R) :
    0 ≤ Q.principal i j x := by
  unfold principal A
  have := scale_nonneg Q.lam_nonneg (t := ‖Q.ξ j x‖+‖Q.ξ j (x+step R R i)‖)
  positivity

theorem active_dist {x : Site R R} {j : Fin 2} (hx : x ∈ Q.active j) :
    (siteMaxDist Q.P.x x : ℝ) ≤ Q.l/4+1 := by
  rcases (Finset.mem_filter.mp hx).2 with h | h
  · linarith [Q.η_dist h]
  · have ht := ScreenChains.maxDist_triangle Q.P.x (x+step R R j) x
    rw [ScreenChains.maxDist_comm (x+step R R j) x] at ht
    have ht' : (siteMaxDist Q.P.x x : ℝ) ≤
        siteMaxDist Q.P.x (x+step R R j)+1 := by
      have hd := (CompactTransfer.maxDist_le_dist x _).trans
        (Bg.PathGeometry.dist_step_le (x,j))
      exact_mod_cast (ht.trans (Nat.add_le_add_left hd _))
    linarith [Q.η_dist h]

theorem active_sum_W (i j : Fin 2) :
    ∑ x ∈ Q.active j, W (lambda Q.P.d) ‖Q.ξ i x‖ ≤ Q.En := by
  simpa only [add_zero] using Q.sum_W_le (Q.active j) 0 i (fun x hx => by
    rw [add_zero]
    linarith [Q.active_dist hx, Q.hl])

theorem active_sum_W_shift (i j k : Fin 2) :
    ∑ x ∈ Q.active j, W (lambda Q.P.d) ‖Q.ξ i (x+step R R k)‖ ≤ Q.En := by
  apply Q.sum_W_le
  intro x hx
  have h := maxDist_step Q.P.x x k
  have h' : (siteMaxDist Q.P.x (x+step R R k) : ℝ) ≤ siteMaxDist Q.P.x x + 1 := by
    exact_mod_cast h
  linarith [Q.active_dist hx, Q.hl]

theorem cost_sum (i j : Fin 2) :
    ∑ x, Q.cost i j x ≤ 768 * Q.l⁻¹^2 * Q.En := by
  have hzero (x : Site R R) (hx : x ∉ Q.active j) : Q.cost i j x = 0 := by
    have hh : Q.η x = 0 ∧ Q.η (x+step R R j) = 0 := by
      simpa [active] using hx
    simp [cost, hh.1, hh.2]
  have hsum : ∑ x, Q.cost i j x = ∑ x ∈ Q.active j, Q.cost i j x := by
    exact (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hzero x hx)).symm
  rw [hsum]
  have hm (x : Site R R) :
      Q.cost i j x ≤ 64*Q.l⁻¹^2 *
        (4*W (lambda Q.P.d) ‖Q.ξ j x‖ +
         4*W (lambda Q.P.d) ‖Q.ξ j (x+step R R i)‖ +
         2*W (lambda Q.P.d) ‖Q.ξ i x‖ +
         2*W (lambda Q.P.d) ‖Q.ξ i (x+step R R j)‖) := by
    have h := Q.η_step_lip x j
    have hd : (Q.η (x+step R R j)-Q.η x)^2 ≤ 64*Q.l⁻¹^2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs, div_eq_mul_inv, mul_pow, show (8:ℝ)^2=64 by norm_num] at hh
    have hA : 0 ≤ Q.A i j x := scale_nonneg Q.lam_nonneg
    unfold cost
    calc
      _ ≤ 64*Q.l⁻¹^2 * (Q.A i j x *
          (‖Q.ξ i x‖^2+‖Q.ξ i (x+step R R j)‖^2)) := by
        rw [← mul_assoc]
        gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_add]
        have h₁ := weighted_mixed Q.lam_nonneg (norm_nonneg (Q.ξ j x))
          (norm_nonneg (Q.ξ j (x+step R R i))) (norm_nonneg (Q.ξ i x))
        have h₂ := weighted_mixed Q.lam_nonneg (norm_nonneg (Q.ξ j x))
          (norm_nonneg (Q.ξ j (x+step R R i))) (norm_nonneg (Q.ξ i (x+step R R j)))
        change Q.A i j x * _ ≤ _ at h₁ h₂
        linarith
  refine (Finset.sum_le_sum fun x _ => hm x).trans ?_
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h₁ := Q.active_sum_W j j
  have h₂ := Q.active_sum_W_shift j j i
  have h₃ := Q.active_sum_W i j
  have h₄ := Q.active_sum_W_shift i j j
  have hh : (4*(∑ x ∈ Q.active j, W (lambda Q.P.d) ‖Q.ξ j x‖) +
      4*(∑ x ∈ Q.active j, W (lambda Q.P.d) ‖Q.ξ j (x+step R R i)‖) +
      2*(∑ x ∈ Q.active j, W (lambda Q.P.d) ‖Q.ξ i x‖) +
      2*(∑ x ∈ Q.active j, W (lambda Q.P.d) ‖Q.ξ i (x+step R R j)‖)) ≤ 12*Q.En := by
    linarith
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 64*Q.l⁻¹^2)).trans_eq (by ring)

theorem local_lower (c a B : ℝ) (ha : 0 < a) (hB : 0 < B)
    (hXi : ContDiff ℝ 2 (Xi Q.P.d c))
    (hseg : ∀ v w h : Amb 3,
      let A := scale (lambda Q.P.d) (‖v‖+‖w‖)
      let T := ∫ t in (0:ℝ)..1, fderiv ℝ (gradient (Xi Q.P.d c)) ((1-t) • v+t • w) h
      a*A*‖h‖^2 ≤ inner ℝ h T ∧ ‖T‖ ≤ B*A*‖h‖)
    (i : Fin 2) :
    a/4 * (∑ x, ∑ j : Fin 2, Q.principal i j x) ≤
      (∑ x, ∑ j : Fin 2, inner ℝ (forward (Q.test i) j x)
        (forward (fun y => gradient (Xi Q.P.d c) (forward Q.v j y)) i x)) +
        (1536*B^2/a)*Q.l⁻¹^2*Q.En := by
  have hloc (x : Site R R) (j : Fin 2) :
      a/4 * Q.principal i j x ≤
        inner ℝ (forward (Q.test i) j x)
          (forward (fun y => gradient (Xi Q.P.d c) (forward Q.v j y)) i x) +
          (B^2/a)*Q.cost i j x := by
    let v := Q.ξ j x
    let w := Q.ξ j (x+step R R i)
    let T := gradient (Xi Q.P.d c) w-gradient (Xi Q.P.d c) v
    have hh := hseg v w (w-v)
    dsimp only at hh
    rw [← gradient_increment_eq_integral Q.P.d c hXi v w] at hh
    change a * Q.A i j x * ‖w-v‖^2 ≤ inner ℝ (w-v) T ∧
      ‖T‖ ≤ B * Q.A i j x * ‖w-v‖ at hh
    have hcomm : w-v = Q.ξ i (x+step R R j)-Q.ξ i x :=
      (forward_comm Q.v j i x)
    rw [hcomm] at hh
    have h := local_test_bound ha (scale_nonneg Q.lam_nonneg)
      (Q.η_bounds x).1 (Q.η_bounds (x+step R R j)).1
      (Q.ξ i x) (Q.ξ i (x+step R R j)) T hh.1 hh.2
    simpa only [principal, cost, test, forward, ξ, A, T, v, w, mul_assoc] using h
  have hf := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hloc x j))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hf
  refine hf.trans ?_
  apply add_le_add_right
  rw [Finset.sum_comm]
  have hsum : (∑ j : Fin 2, ∑ x, Q.cost i j x) ≤ 1536*Q.l⁻¹^2*Q.En := by
    calc
      _ ≤ ∑ _j : Fin 2, 768*Q.l⁻¹^2*Q.En := Finset.sum_le_sum fun j _ => Q.cost_sum i j
      _ = _ := by simp; ring
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ B^2/a)).trans_eq (by ring)

end Patch
end
end SigmaModel.ReplaceCaccioppoli
