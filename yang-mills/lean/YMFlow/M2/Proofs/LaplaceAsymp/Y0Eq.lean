module

public import YMFlow.M2.Proofs.LaplaceAsymp.Y0
import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor26
import YMFlow.Lib.Taylor.Taylor27
import YMFlow.Lib.Taylor.Taylor35

/-!
# `Y₀(A, B) = ½⟨A - JB, M(A - JB)⟩ + P₀(B)`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open Matrix
open scoped RealInnerProductSpace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem taylor2_phi (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+)
    (A : Field (Torus (K.fineSide Lc)) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    taylorCoeff 2 (fun s => torusPhi K W0 (expField (s • A)) (expField (s • B))) =
      (∑ e, ∑ e', perKern (K.fineSide Lc) (K.fineSide Lc) W0.kernel e e' * ⟪A e, A e'⟫ +
        ∑ f, ‖B f - ∑ e, TbT K.params Lc (K.fineSide Lc) f e • A e‖ ^ 2) / 2 := by
  have e1 : (fun s : ℝ => torusPhi K W0 (expField (s • A)) (expField (s • B))) =
      fun s => Lib.Taylor.Fphi K W0 Lc (s • (A, B)) := by
    funext s; rw [Lib.Taylor.torusPhi_eq_Fphi, Prod.smul_mk]
  rw [e1, Lib.Taylor.taylorCoeff_ray (Lib.Taylor.Fphi_contDiffAt K W0 Lc 2)]
  have e2 : (fun _ : Fin 2 => (A, B)) = ![(A, B), (A, B)] := by
    funext i; fin_cases i <;> rfl
  rw [e2, Fphi_hess]
  norm_num

theorem Y0_eq (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    (Lc : ℕ+)
    (hsq : ∀ (x : FreeT K.params.b (K.fineSide Lc) → ℝ) (B : Link (Torus Lc) → ℝ),
        x ⬝ᵥ (KMat K.params (K.fineSide Lc) (W 0).kernel *ᵥ x) +
          (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) ⬝ᵥ (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) =
        (x - jFieldT K.params Lc (K.fineSide Lc) (W 0).kernel B) ⬝ᵥ
            (stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel *ᵥ
              (x - jFieldT K.params Lc (K.fineSide Lc) (W 0).kernel B)) +
          B ⬝ᵥ (Matrix.of (primeT K.params Lc (K.fineSide Lc) (W 0).kernel) *ᵥ B))
    (A : Field (Torus (K.fineSide Lc)) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0)
    (B : Field (Torus Lc) (Lie N)) :
    torusYj K W H 0 A B =
      (1 / 2) * qForm (stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel)
          (A - torusJB K (W 0) (K.fineSide Lc) B) +
        torusPj K W H (K.fineSide Lc) 0 B := by
  unfold torusYj
  have hW : ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ 0 + 2),
      taylorCoeff (0 + 2 - 2 * (h : ℕ)) (fun s => (W h).onTorus (expField (s • A))) = 0 := by
    refine Finset.sum_eq_zero fun h hh => ?_
    have h1 := (Finset.mem_filter.1 hh).2
    rw [show 0 + 2 - 2 * (h : ℕ) = 0 by omega, Lib.Taylor.taylorCoeff_zero_eq]
    simp only [zero_smul]
    rw [Lib.Taylor.expField_zero, Lib.Taylor.onTorus_one]
  have hL : ∑ e : FreeT K.b (K.fineSide Lc),
      taylorCoeff 0 (fun s => Real.log (H.J (s • A e.1) / H.J 0)) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Lib.Taylor.taylorCoeff_zero_eq]
    simp [div_self (H.J_pos 0 (Metric.mem_ball_self H.r_pos)).ne']
  rw [hW, hL, zero_add, taylor2_phi, hess_square K (W 0).kernel Lc hsq A hA B]
  have hJB : torusJB K (W 0) (K.fineSide Lc) B =
      fun e => ∑ f, jmapT K.params Lc (K.fineSide Lc) (W 0).kernel e f • B f := rfl
  simp only [torusPj, torusKprime, if_true, hJB]
  ring

end YMFlow.M2.Proofs.LaplaceAsymp
