module

public import SigmaModel.Proofs.Replace.Caccioppoli.LocalTerm

/-! One-sided cutoff product rule (P2:L1347–1351). -/

public section

namespace SigmaModel.ReplaceCaccioppoli

open Compact Replace

noncomputable section

variable {R : ℕ} [NeZero R]

namespace Patch

variable (Q : Patch R)

private theorem norm_add_sq (a b : Amb 3) :
    ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem product_pointwise (i j : Fin 2) (x : Site R R) :
    ‖forward (Q.weighted j) i x‖^2 ≤ 8*Q.principal i j x +
      2*(Q.η (x+step R R i)-Q.η x)^2 *
        W (lambda Q.P.d) ‖Q.ξ j (x+step R R i)‖ := by
  let v := Q.ξ j x
  let w := Q.ξ j (x+step R R i)
  let Z := weightedGradient (lambda Q.P.d)
  let r := Q.η x
  let s := Q.η (x+step R R i)
  have he : forward (Q.weighted j) i x = r • (Z w-Z v) + (s-r) • Z w := by
    simp only [forward, weighted, r, s, Z, v, w, smul_sub, sub_smul]
    abel
  rw [he]
  refine (norm_add_sq _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [weightedGradient_norm_sq Q.lam_nonneg]
  have hinc := weightedGradient_increment Q.lam_nonneg v w
  have hcomm : w-v = forward (Q.ξ i) j x := forward_comm Q.v j i x
  rw [hcomm] at hinc
  change ‖Z w-Z v‖^2 ≤ 4*Q.A i j x*‖forward (Q.ξ i) j x‖^2 at hinc
  have hs := mul_le_mul_of_nonneg_left hinc (sq_nonneg r)
  have hp : 8*r^2*Q.A i j x*‖forward (Q.ξ i) j x‖^2 ≤ 8*Q.principal i j x := by
    unfold principal
    simp only [← mul_assoc]
    change _ ≤ 8*(r^2+Q.η (x+step R R j)^2)*_ * _
    have hA : 0 ≤ Q.A i j x := scale_nonneg Q.lam_nonneg
    gcongr
    exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith only [hp, hs]

theorem product_error (i j : Fin 2) :
    ∑ x, (Q.η (x+step R R i)-Q.η x)^2 *
        W (lambda Q.P.d) ‖Q.ξ j (x+step R R i)‖ ≤ 64*Q.l⁻¹^2*Q.En := by
  let f (x : Site R R) := (Q.η (x+step R R i)-Q.η x)^2 *
        W (lambda Q.P.d) ‖Q.ξ j (x+step R R i)‖
  have hz (x) (hx : x ∉ Q.active i) : f x = 0 := by
    have hh : Q.η x = 0 ∧ Q.η (x+step R R i) = 0 := by simpa [active] using hx
    simp [f,hh.1,hh.2]
  change ∑ x, f x ≤ _
  rw [← Finset.sum_subset (Finset.subset_univ (Q.active i)) (fun x _ hx => hz x hx)]
  calc
    _ ≤ ∑ x ∈ Q.active i, 64*Q.l⁻¹^2 * W (lambda Q.P.d) ‖Q.ξ j (x+step R R i)‖ := by
      apply Finset.sum_le_sum
      intro x _
      unfold f
      apply mul_le_mul_of_nonneg_right _ (W_nonneg Q.lam_nonneg (norm_nonneg _))
      have hh := pow_le_pow_left₀ (abs_nonneg _) (Q.η_step_lip x i) 2
      rwa [sq_abs, div_eq_mul_inv, mul_pow, show (8:ℝ)^2=64 by norm_num] at hh
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Q.active_sum_W_shift j i i) (by positivity)

theorem product_sum (j : Fin 2) :
    ∑ e : Bond R, ‖diff (Q.weighted j) e‖^2 ≤
      8*(∑ i : Fin 2, ∑ x, ∑ k : Fin 2, Q.principal i k x) +
        256*Q.l⁻¹^2*Q.En := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h (i : Fin 2) : (∑ x, ‖diff (Q.weighted j) (x,i)‖^2) ≤
      8*(∑ x, ∑ k : Fin 2, Q.principal i k x)+128*Q.l⁻¹^2*Q.En := by
    simp only [← forward_diff]
    have hh := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => Q.product_pointwise i j x)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
    have hsum_eq : (∑ x, 2*(Q.η (x+step R R i)-Q.η x)^2 *
        W (lambda Q.P.d) ‖Q.ξ j (x+step R R i)‖) =
        2*(∑ x, (Q.η (x+step R R i)-Q.η x)^2 *
        W (lambda Q.P.d) ‖Q.ξ j (x+step R R i)‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hsum_eq] at hh
    have he := Q.product_error i j
    have hp : (∑ x, Q.principal i j x) ≤ ∑ x, ∑ k : Fin 2, Q.principal i k x :=
      Finset.sum_le_sum fun x _ => Finset.single_le_sum
        (fun k _ => Q.principal_nonneg i k x) (Finset.mem_univ j)
    linarith
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

theorem weighted_eq_localized (j : Fin 2) :
    Q.weighted j = localizedGradient (lambda Q.P.d) Q.l Q.P.x Q.v j := by
  funext x
  rw [weighted, η, ξ, forward_diff, localizedGradient]

end Patch
end
end SigmaModel.ReplaceCaccioppoli
