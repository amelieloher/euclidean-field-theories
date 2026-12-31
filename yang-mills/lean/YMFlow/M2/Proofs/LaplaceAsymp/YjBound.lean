module

public import YMFlow.M2.Proofs.LaplaceAsymp.YsExp
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.Taylor.Taylor35

/-!
# `Y_j(A, B)` is continuous and `|Y_j(A, B)| ≤ C (1 + ‖A‖ + ‖B‖)^{j+2}`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open Finset
open scoped Nat

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem pow_le_of_le_R {x R : ℝ} (hx : 0 ≤ x) (hxR : x ≤ R) (hR : 1 ≤ R) {k m : ℕ} (hk : k ≤ m) :
    x ^ k ≤ R ^ m :=
  (pow_le_pow_left₀ hx hxR k).trans (pow_le_pow_right₀ hR hk)

theorem torusYj_cont_bound (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      Continuous (fun p : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N) =>
        torusYj K W G j p.1 p.2) ∧
      ∀ (A : Field (Torus (K.fineSide Lc)) (Lie N)) (B : Field (Torus Lc) (Lie N)),
        |torusYj K W G j A B| ≤ C * (1 + ‖A‖ + ‖B‖) ^ (j + 2) := by
  obtain ⟨hFc, hFb⟩ := taylorCoeff_ray_bound (Lib.Taylor.Fphi_contDiffAt K (W 0) Lc (j + 2))
  have hWb : ∀ h : Fin (q + 1), Continuous (fun v : Field (Torus (K.fineSide Lc)) (Lie N) =>
      taylorCoeff (j + 2 - 2 * (h : ℕ)) (fun t => (W h).onTorus (expField (t • v)))) ∧
      ∀ v, |taylorCoeff (j + 2 - 2 * (h : ℕ)) (fun t => (W h).onTorus (expField (t • v)))| ≤
        ‖iteratedFDeriv ℝ (j + 2 - 2 * (h : ℕ)) (fun A : Field (Torus (K.fineSide Lc)) (Lie N) =>
          (W h).onTorus (expField A)) 0‖ / (j + 2 - 2 * (h : ℕ)).factorial * ‖v‖ ^ (j + 2 - 2 * (h : ℕ)) :=
    fun h => taylorCoeff_ray_bound (Lib.OneStep.psi_contDiffAt_zero (W h).toLocalTerms (K.fineSide Lc))
  obtain ⟨hLc, hLb⟩ := taylorCoeff_ray_bound (logJ_contDiffAt G (N := N) j)
  set CF := ‖iteratedFDeriv ℝ (j + 2) (Lib.Taylor.Fphi K (W 0) Lc) 0‖ / (j + 2).factorial
  set CW : Fin (q + 1) → ℝ := fun h => ‖iteratedFDeriv ℝ (j + 2 - 2 * (h : ℕ))
    (fun A : Field (Torus (K.fineSide Lc)) (Lie N) => (W h).onTorus (expField A)) 0‖ /
      (j + 2 - 2 * (h : ℕ)).factorial
  set CL := ‖iteratedFDeriv ℝ j (fun X : Lie N => Real.log (G.J X / G.J 0)) 0‖ / j.factorial
  have hCF : 0 ≤ CF := by positivity
  have hCW : ∀ h, 0 ≤ CW h := fun h => by positivity
  have hCL : 0 ≤ CL := by positivity
  refine ⟨CF + ∑ h, CW h + Fintype.card (FreeT K.b (K.fineSide Lc)) * CL,
    add_nonneg (add_nonneg hCF (sum_nonneg fun h _ => hCW h)) (mul_nonneg (Nat.cast_nonneg _) hCL),
    ?_, fun A B => ?_⟩
  · have e : (fun p : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N) =>
        torusYj K W G j p.1 p.2) = fun p =>
        taylorCoeff (j + 2) (fun t => Lib.Taylor.Fphi K (W 0) Lc (t • p)) +
        ∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2),
          taylorCoeff (j + 2 - 2 * (h : ℕ)) (fun t => (W h).onTorus (expField (t • p.1))) -
        ∑ e : FreeT K.b (K.fineSide Lc), taylorCoeff j (fun t => Real.log (G.J (t • p.1 e.1) / G.J 0)) := by
      funext p
      unfold torusYj
      congr 3
      funext t
      rw [Lib.Taylor.torusPhi_eq_Fphi]; rfl
    rw [e]
    refine (hFc.add (continuous_finsetSum _ fun h _ => (hWb h).1.comp continuous_fst)).sub
      (continuous_finsetSum _ fun e _ => hLc.comp ((continuous_apply e.1).comp continuous_fst))
  · set R := 1 + ‖A‖ + ‖B‖
    have hR : 1 ≤ R := by have := norm_nonneg A; have := norm_nonneg B; linarith
    have hAR : ‖A‖ ≤ R := by have := norm_nonneg B; linarith
    have hpR : ‖(A, B)‖ ≤ R := by
      rw [Prod.norm_def]; exact max_le hAR (by have := norm_nonneg A; linarith)
    have hR0 : 0 ≤ R ^ (j + 2) := by positivity
    have t1 : |taylorCoeff (j + 2) (fun t => torusPhi K (W 0) (expField (t • A)) (expField (t • B)))| ≤
        CF * R ^ (j + 2) := by
      have e : (fun t : ℝ => torusPhi K (W 0) (expField (t • A)) (expField (t • B))) =
          fun t => Lib.Taylor.Fphi K (W 0) Lc (t • (A, B)) := by
        funext t; rw [Lib.Taylor.torusPhi_eq_Fphi]; rfl
      rw [e]
      exact (hFb (A, B)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hpR _) hCF)
    have t2 : |∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2),
        taylorCoeff (j + 2 - 2 * (h : ℕ)) (fun t => (W h).onTorus (expField (t • A)))| ≤
        (∑ h, CW h) * R ^ (j + 2) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_mul]
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun h _ _ => abs_nonneg _).trans
        (sum_le_sum fun h _ => (((hWb h).2 A).trans (mul_le_mul_of_nonneg_left
          (pow_le_of_le_R (norm_nonneg _) hAR hR (Nat.sub_le _ _)) (hCW h))))
    have t3 : |∑ e : FreeT K.b (K.fineSide Lc),
        taylorCoeff j (fun t => Real.log (G.J (t • A e.1) / G.J 0))| ≤
        (Fintype.card (FreeT K.b (K.fineSide Lc)) * CL) * R ^ (j + 2) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ e : FreeT K.b (K.fineSide Lc),
            |taylorCoeff j (fun t => Real.log (G.J (t • A e.1) / G.J 0))| ≤
            ∑ _e : FreeT K.b (K.fineSide Lc), CL * R ^ (j + 2) :=
          sum_le_sum fun e _ => (hLb (A e.1)).trans (mul_le_mul_of_nonneg_left
            (pow_le_of_le_R (norm_nonneg _) ((norm_le_pi_norm A e.1).trans hAR) hR (by omega)) hCL)
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
    unfold torusYj
    calc _ ≤ |taylorCoeff (j + 2) (fun t => torusPhi K (W 0) (expField (t • A)) (expField (t • B)))| +
          |∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2),
            taylorCoeff (j + 2 - 2 * (h : ℕ)) (fun t => (W h).onTorus (expField (t • A)))| +
          |∑ e : FreeT K.b (K.fineSide Lc),
            taylorCoeff j (fun t => Real.log (G.J (t • A e.1) / G.J 0))| := by
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by nlinarith [t1, t2, t3]

end YMFlow.M2.Proofs.LaplaceAsymp
