module

public import SigmaModel.Proofs.Step.LowExpansion.MatrixRead

/-! Finite matrix algebra for the two retained tangent terms (L2040–L2055). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical
open scoped Matrix

theorem finite_tangent_contract {J : Type} [Fintype J] (A : J → J → ℝ)
    (u : J → ℝ) (v : J → J → ℝ) :
    (∑ y, ∑ w, ∑ w', A w w' * u w * v y w') =
      ∑ w, u w * ∑ w', A w w' * ∑ y, v y w' := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w' _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem tangentTerm_contract {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    (H C N : Matrix J J ℝ) (T : J → Sph n) (z : J → Amb n)
    (ht : ∀ i, inner ℝ (T i : Amb n) (z i) = 0) (b : ℝ) (j : ℕ) (x : J) :
    tangentTerm b H C N T z j x =
      -(b/2) * ∑ w, (H x w * inner ℝ (T w : Amb n) (z x)) *
        ∑ w', ((-(C*N))^j*C) w w' * ∑ y, H y w' * inner ℝ (T w' : Amb n) (z y) := by
  have he (x w : J) :
      inner ℝ (H x w • tang (T x : Amb n) (T w : Amb n)) (z x) =
        H x w * inner ℝ (T w : Amb n) (z x) := by
    rw [tang,real_inner_smul_left,inner_sub_left,real_inner_smul_left,ht,mul_zero,sub_zero]
  unfold tangentTerm
  simp only [he]
  congr 1
  exact finite_tangent_contract (fun w w' => ((-(C*N))^j*C) w w')
    (fun w => H x w * inner ℝ (T w : Amb n) (z x))
    (fun y w' => H y w' * inner ℝ (T w' : Amb n) (z y))

namespace FormalInput

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : Leg X X' → Amb n) (t : ℝ)
  (S : Finset X) (U : X → ℝ → Amb n)

@[expose] noncomputable def tangentLow (x : X) (t : ℝ) : ℝ :=
  ∑' w, I.prec x w • (inner ℝ (pathRef I φ w t) (U x t) *
    ∑' z, I.ops.cov w z • pathMixed I φ U z t)

variable {I S} {o : X} {ρ : ℝ} (D : MatrixReadDomain I S o ρ)

include D in
theorem covMixed_read (w : S) (hw : I.fine.dist o w ≤ 3*ρ) :
    (∑ y : S, I.ops.cov w y • restrictedMixed I φ t S U y) =
      ∑' y, I.ops.cov w y • pathMixed I φ U y t := by
  rw [tsum_eq_subtype_sum S _ (fun y hy => by
    have hc : I.ops.cov w y = 0 := by
      by_contra hn
      apply hy
      exact D.region y ((Tools.dist_triangle I.fine o w y).trans
        (by linarith [D.cov w y hn,D.nonneg]))
    simp [hc])]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : I.ops.cov w y = 0
  · simp [hy]
  · rw [restrictedMixed_read φ t D U y ((Tools.dist_triangle I.fine o w y).trans
      (by linarith [D.cov w y hy]))]

include D in
theorem radialMixed_read (w : S) (hw : I.fine.dist o w ≤ ρ) :
    (∑ z : S, (restrictedC I S * restrictedN I φ t S) w z *
      ∑ y : S, I.ops.cov z y • restrictedMixed I φ t S U y) =
      ∑' z, pathCovRadial I φ w z t * ∑' y, I.ops.cov z y • pathMixed I φ U y t := by
  rw [tsum_eq_subtype_sum S _ (fun z hz => by
    have hc : pathCovRadial I φ w z t = 0 := by
      by_contra hn
      apply hz
      exact D.region z ((Tools.dist_triangle I.fine o w z).trans
        (by linarith [covRadial_near φ t D hn,D.nonneg]))
    simp [hc])]
  apply Finset.sum_congr rfl
  intro z _
  rw [covRadial_read φ t D w z (hw.trans (by linarith [D.nonneg]))]
  by_cases hz : pathCovRadial I φ w z t = 0
  · simp [hz]
  · rw [covMixed_read φ t U D z ((Tools.dist_triangle I.fine o w z).trans
      (by linarith [covRadial_near φ t D hz]))]

include D in
theorem tangentLow_read (x : S) (hx : (x : X) = o) :
    (∑ w : S, I.prec x w * inner ℝ (pathRef I φ w t) (U x t) *
      ∑ z : S, I.ops.cov w z * restrictedMixed I φ t S U z) =
      tangentLow I φ U o t := by
  unfold tangentLow
  rw [tsum_eq_subtype_sum S _ (fun w hw => by
    have hp : I.prec o w = 0 := by
      by_contra hn
      exact hw (D.region w ((D.prec o w hn).trans (by linarith [D.nonneg])))
    simp [hp])]
  apply Finset.sum_congr rfl
  intro w _
  simp only [hx,smul_eq_mul]
  by_cases hw : I.prec o w = 0
  · simp [hw]
  · have hd : I.fine.dist o w ≤ 3*ρ := (D.prec o w hw).trans (by linarith [D.nonneg])
    have hh := covMixed_read φ t U D w hd
    simp only [smul_eq_mul] at hh
    rw [hh]
    ring

include D in
theorem tangentHigh_read (x : S) (hx : (x : X) = o) :
    (∑ w : S, I.prec x w * inner ℝ (pathRef I φ w t) (U x t) *
      ∑ z : S, (restrictedC I S * restrictedN I φ t S) w z *
        ∑ y : S, I.ops.cov z y * restrictedMixed I φ t S U y) =
      tangentHigh I φ U o t := by
  unfold tangentHigh
  rw [tsum_eq_subtype_sum S _ (fun w hw => by
    have hp : I.prec o w = 0 := by
      by_contra hn
      exact hw (D.region w ((D.prec o w hn).trans (by linarith [D.nonneg])))
    simp [hp])]
  apply Finset.sum_congr rfl
  intro w _
  simp only [hx,smul_eq_mul]
  by_cases hw : I.prec o w = 0
  · simp [hw]
  · have hh := radialMixed_read φ t U D w (D.prec o w hw)
    simp only [smul_eq_mul] at hh
    rw [hh]
    ring

end FormalInput

end SigmaModel.LowExpansionAux
