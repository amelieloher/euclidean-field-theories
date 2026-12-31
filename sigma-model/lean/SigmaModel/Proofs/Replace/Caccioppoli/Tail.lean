module

public import SigmaModel.Proofs.Replace.Caccioppoli.TailGeometry
public import SigmaModel.Proofs.Replace.Caccioppoli.Matrix
public import SigmaModel.Proofs.Replace.Caccioppoli.Rows

/-! Nonlocal commutator estimate, including the exterior tail (P2:L1325–1330). -/

public section

namespace SigmaModel.ReplaceCaccioppoli

open Compact Replace Bg.PathGeometry
open scoped Matrix

noncomputable section

variable {R : ℕ} [NeZero R]

namespace Patch

variable (Q : Patch R)

@[expose] def kernelCost (M : Matrix (Site R R) (Site R R) ℝ)
    (i : Fin 2) (x y : Site R R) : ℝ :=
  |M x y| * (Q.η x-Q.η y)^2 * ‖Q.ξ i y‖^2

theorem kernel_interior {rate C D : ℝ} (hr : 0 < rate) (hC : 0 < C) (hD : 0 < D)
    (M : Matrix (Site R R) (Site R R) ℝ)
    (hM : ∀ x y, |M x y| ≤ C * Real.exp (-2*rate*siteDist x y))
    (hmass : ∀ x : Site R R,
      ∑ y, (1+(siteDist x y : ℝ))^2 * Real.exp (-rate*siteDist x y) ≤ D)
    (i : Fin 2) :
    ∑ x, ∑ y ∈ Q.interior, Q.kernelCost M i x y ≤
      64*C*D*Q.l⁻¹^2*Q.En := by
  rw [Finset.sum_comm]
  have hrow (y : Site R R) :
      ∑ x, Q.kernelCost M i x y ≤ 64*C*D*Q.l⁻¹^2*‖Q.ξ i y‖^2 := by
    calc
      _ ≤ ∑ x, (64*C*Q.l⁻¹^2*‖Q.ξ i y‖^2) *
          ((1+(siteDist y x : ℝ))^2*Real.exp (-rate*siteDist y x)) := by
        apply Finset.sum_le_sum
        intro x _
        have hdist := Q.η_lip x y
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdist 2
        rw [sq_abs, div_eq_mul_inv, mul_pow, mul_pow, show (8:ℝ)^2 = 64 by norm_num] at hsq
        have hd : (siteDist x y : ℝ)^2 ≤ (1+(siteDist y x : ℝ))^2 := by
          rw [dist_comm x y]
          apply pow_le_pow_left₀ (by positivity)
          linarith
        have he : Real.exp (-2*rate*siteDist x y) ≤ Real.exp (-rate*siteDist y x) := by
          rw [dist_comm x y, Real.exp_le_exp]
          nlinarith [mul_nonneg hr.le (show 0 ≤ (siteDist y x : ℝ) by positivity)]
        unfold kernelCost
        calc
          _ ≤ (C*Real.exp (-2*rate*siteDist x y)) *
              (64*Q.l⁻¹^2*(siteDist x y : ℝ)^2) * ‖Q.ξ i y‖^2 := by
            gcongr
            exact hM x y
          _ ≤ (C*Real.exp (-rate*siteDist y x)) *
              (64*Q.l⁻¹^2*(1+(siteDist y x : ℝ))^2) * ‖Q.ξ i y‖^2 := by gcongr
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hmass y) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ y ∈ Q.interior, 64*C*D*Q.l⁻¹^2*‖Q.ξ i y‖^2 :=
      Finset.sum_le_sum fun y _ => hrow y
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Q.sum_norm_sq_le Q.interior i (fun _ hy => Q.interior_dist hy)) (by positivity)

theorem kernel_exterior {rate C D : ℝ} (hr : 0 < rate) (hC : 0 < C) (hD : 0 < D)
    (M : Matrix (Site R R) (Site R R) ℝ)
    (hM : ∀ x y, |M x y| ≤ C * Real.exp (-2*rate*siteDist x y))
    (hmass : ∀ x : Site R R,
      ∑ y, (1+(siteDist x y : ℝ))^2 * Real.exp (-rate*siteDist x y) ≤ D)
    (i : Fin 2) :
    ∑ x, ∑ y ∈ Finset.univ \ Q.interior, Q.kernelCost M i x y ≤
      4*C*D*(1+8/rate)^2*Q.P.u^2*Real.exp (-(rate/4)*Q.l) := by
  classical
  let ext := Finset.univ \ Q.interior
  have hzero (x : Site R R) (hx : x ∉ Q.support) :
      ∑ y ∈ ext, Q.kernelCost M i x y = 0 := by
    have hη : Q.η x = 0 := by simpa [support] using hx
    apply Finset.sum_eq_zero
    intro y hy
    have hy' := (Finset.mem_sdiff.mp hy).2
    simp [kernelCost, hη, Q.η_exterior hy']
  change ∑ x, ∑ y ∈ ext, Q.kernelCost M i x y ≤ _
  rw [← Finset.sum_subset (Finset.subset_univ Q.support) (fun x _ hx => hzero x hx)]
  have hrow (x : Site R R) (hx : x ∈ Q.support) :
      ∑ y ∈ ext, Q.kernelCost M i x y ≤
        4*C*D*Q.P.u^2*Real.exp (-(rate/2)*Q.l) := by
    calc
      _ ≤ ∑ y ∈ ext, (4*C*Q.P.u^2*Real.exp (-(rate/2)*Q.l)) *
          ((1+(siteDist x y : ℝ))^2*Real.exp (-rate*siteDist x y)) := by
        apply Finset.sum_le_sum
        intro y hy
        have hy' := (Finset.mem_sdiff.mp hy).2
        have hη := Q.η_exterior hy'
        have hgap := Q.exterior_gap hx hy'
        have hv := Q.exterior_chord_bound hx hy' i
        have hv2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
        have hcut := pow_le_pow_left₀ (Q.η_bounds x).1 (Q.η_bounds x).2 2
        rw [one_pow] at hcut
        have hexp : Real.exp (-2*rate*siteDist x y) ≤
            Real.exp (-(rate/2)*Q.l)*Real.exp (-rate*siteDist x y) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_left hgap hr.le]
        unfold kernelCost
        rw [hη, sub_zero]
        calc
          _ ≤ (C*Real.exp (-2*rate*siteDist x y))*1*
              (2*Q.P.u*(1+(siteDist x y : ℝ)))^2 := by
            gcongr
            exact hM x y
          _ ≤ (C*(Real.exp (-(rate/2)*Q.l)*Real.exp (-rate*siteDist x y)))*1*
              (2*Q.P.u*(1+(siteDist x y : ℝ)))^2 := by gcongr
          _ = _ := by ring
      _ ≤ ∑ y, (4*C*Q.P.u^2*Real.exp (-(rate/2)*Q.l)) *
          ((1+(siteDist x y : ℝ))^2*Real.exp (-rate*siteDist x y)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hmass x) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ x ∈ Q.support, 4*C*D*Q.P.u^2*Real.exp (-(rate/2)*Q.l) :=
      Finset.sum_le_sum hrow
    _ ≤ 4*C*D*Q.P.u^2*(Q.l^2*Real.exp (-(rate/2)*Q.l)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have h := Q.support_card
      have hn : 0 ≤ 4*C*D*Q.P.u^2*Real.exp (-(rate/2)*Q.l) := by positivity
      have hh := mul_le_mul_of_nonneg_right h hn
      exact hh.trans_eq (by ring)
    _ ≤ _ := by
      have he : Q.l^2*Real.exp (-(rate/2)*Q.l) ≤
          (1+8/rate)^2*Real.exp (-(rate/4)*Q.l) := by
        have h := poly_exp_bound (a := rate/2) (by positivity) Q.lpos.le
        calc
          _ ≤ (1+Q.l)^2*Real.exp (-(rate/2)*Q.l) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
            exact pow_le_pow_left₀ Q.lpos.le (by linarith) 2
          _ ≤ _ := by
            convert h using 1
            ring_nf
      exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*C*D*Q.P.u^2)).trans_eq
        (by ring)

theorem nonlocal_lower {c C rate D : ℝ} (hc : 0 < c) (hC : 0 < C) (hr : 0 < rate)
    (hD : 0 < D)
    (hK : IsQuadratic c C rate Q.P.Kbar)
    (hmass : ∀ x : Site R R,
      ∑ y, (1+(siteDist x y : ℝ))^2 * Real.exp (-rate*siteDist x y) ≤ D)
    (i : Fin 2) :
    -(64*(C+4*c*Real.exp (2*rate))*D*Q.l⁻¹^2*Q.En +
      4*(C+4*c*Real.exp (2*rate))*D*(1+8/rate)^2*Q.P.u^2*
        Real.exp (-(rate/4)*Q.l)) ≤
      form (Q.P.Kbar-c • lapMatrix R) (Q.ξ i) (Q.test i) := by
  let M := Q.P.Kbar-c • lapMatrix R
  let C' := C+4*c*Real.exp (2*rate)
  have hC' : 0 < C' := by unfold C'; positivity
  have hM : M.transpose = M := by
    simp [M, Matrix.transpose_sub, Matrix.transpose_smul, hK.1, lap_symm]
  have hdec := matrix_decay hc hr hK
  have hI := Q.kernel_interior hr hC' hD M hdec hmass i
  have hE := Q.kernel_exterior hr hC' hD M hdec hmass i
  have hs : (∑ x, ∑ y, Q.kernelCost M i x y) =
      (∑ x, ∑ y ∈ Q.interior, Q.kernelCost M i x y) +
      (∑ x, ∑ y ∈ Finset.univ \ Q.interior, Q.kernelCost M i x y) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
  have habs := commutator_abs_le hM Q.η (Q.ξ i)
  change _ ≤ ∑ x, ∑ y, Q.kernelCost M i x y at habs
  rw [hs] at habs
  have hnon := form_nonneg hc hK (fun x => Q.η x • Q.ξ i x)
  have hcomm := commutator hM Q.η (Q.ξ i)
  change form M (Q.ξ i) (Q.test i) = _ at hcomm
  have hneg := neg_abs_le (∑ x, ∑ y, M x y*(Q.η x-Q.η y)^2*inner ℝ (Q.ξ i x) (Q.ξ i y))
  have hnn : 0 ≤ 64*C'*D*Q.l⁻¹^2*Q.En +
      4*C'*D*(1+8/rate)^2*Q.P.u^2*Real.exp (-(rate/4)*Q.l) := by
    have := Q.En_nonneg
    positivity
  change -(64*C'*D*Q.l⁻¹^2*Q.En +
    4*C'*D*(1+8/rate)^2*Q.P.u^2*Real.exp (-(rate/4)*Q.l)) ≤
      form M (Q.ξ i) (Q.test i)
  change 0 ≤ form M (fun x => Q.η x • Q.ξ i x) (fun x => Q.η x • Q.ξ i x) at hnon
  linarith only [hI,hE,habs,hnon,hcomm,hneg,hnn]

end Patch
end
end SigmaModel.ReplaceCaccioppoli
