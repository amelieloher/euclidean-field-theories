module

public import YMFlow.M2.Proofs.LaplaceAsymp.YsTaylor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor27
import YMFlow.Lib.Taylor.Taylor35

/-!
# x.laplaceasymp, helper: the expansion of `torusYs` with the coefficients `torusYj`

`|Y^s(A,B) - Σ_{j ≤ n} s^j Y_j(A,B)| ≤ C s^{n+1} (1 + |A| + |B|)^{n+3}` for `0 < s ≤ 1`, `s(|A| + |B|) ≤ ρ`
(`|·|` the largest norm of a component), for every chart `G` of Haar measure.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open Finset
open scoped Nat

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
  (W : Fin (q + 1) → LocalAction N c Cj) (G : HaarChart N) (Lc : ℕ+)

/-- `log(J(X)/J(0))` is smooth at `0`. -/
theorem logJ_contDiffAt (m : ℕ) : ContDiffAt ℝ m (fun X : Lie N => Real.log (G.J X / G.J 0)) 0 := by
  have h0 : (0 : Lie N) ∈ Metric.ball (0 : Lie N) G.r := Metric.mem_ball_self G.r_pos
  have hJ : ContDiffAt ℝ m G.J 0 :=
    ((G.J_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds h0))).of_le (by exact_mod_cast le_top)
  have hJ0 : 0 < G.J 0 := G.J_pos 0 h0
  refine (Real.contDiffAt_log.2 ?_).comp 0 (hJ.div_const _)
  exact (div_pos hJ0 hJ0).ne'

/-- The part of `Φ`: `s^{-2}Φ(exp(sA), exp(sB)) = Σ_{j ≤ n} s^j τ_{j+2} + O(s^{n+1})`. -/
theorem phi_part (n : ℕ) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∀ (A : Field (Torus (K.fineSide Lc)) (Lie N)) (B : Field (Torus Lc) (Lie N)), s * (‖A‖ + ‖B‖) ≤ ρ →
      |s⁻¹ ^ 2 * torusPhi K (W 0) (expField (s • A)) (expField (s • B)) -
          ∑ j ∈ range (n + 1), s ^ j *
            taylorCoeff (j + 2) (fun t => torusPhi K (W 0) (expField (t • A)) (expField (t • B)))| ≤
        C * s ^ (n + 1) * (1 + ‖A‖ + ‖B‖) ^ (n + 3) := by
  obtain ⟨ρ, hρ, C, hC, hT⟩ := ray_shift_taylor (fun m => Lib.Taylor.Fphi_contDiffAt K (W 0) Lc m) 0 (n + 2)
  refine ⟨ρ, hρ, C, hC, fun s hs hs1 A B hAB => ?_⟩
  set w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N) := (A, B)
  have hw : ‖w‖ ≤ ‖A‖ + ‖B‖ := by
    rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg B]) (by linarith [norm_nonneg A])
  have h1 := hT s hs hs1 w ((mul_le_mul_of_nonneg_left hw hs.le).trans hAB)
  have eF : ∀ t : ℝ, Lib.Taylor.Fphi K (W 0) Lc (t • w) =
      torusPhi K (W 0) (expField (t • A)) (expField (t • B)) := fun t => by
    rw [Lib.Taylor.torusPhi_eq_Fphi]; rfl
  simp only [pow_zero, one_mul, Nat.zero_le, if_true, Nat.sub_zero, eF] at h1
  have hτ0 : taylorCoeff 0 (fun t => torusPhi K (W 0) (expField (t • A)) (expField (t • B))) = 0 := by
    rw [Lib.Taylor.taylorCoeff_zero_eq, zero_smul, zero_smul, Lib.Taylor.torusPhi_eq_Fphi]
    exact Lib.Taylor.Fphi_zero K (W 0) Lc
  have hτ1 : taylorCoeff 1 (fun t => torusPhi K (W 0) (expField (t • A)) (expField (t • B))) = 0 := by
    have e : (fun t => torusPhi K (W 0) (expField (t • A)) (expField (t • B))) =
        fun t => Lib.Taylor.Fphi K (W 0) Lc (t • w) := funext fun t => (eF t).symm
    rw [e, Lib.Taylor.taylorCoeff_ray (Lib.Taylor.Fphi_contDiffAt K (W 0) Lc 1), iteratedFDeriv_one_apply,
      (Fphi_hasFDerivAt_zero K (W 0) Lc).fderiv]
    simp
  rw [sum_range_succ', sum_range_succ', hτ0, hτ1] at h1
  simp only [mul_zero, add_zero] at h1
  have e2 : ∑ j ∈ range (n + 1), s ^ (j + 1 + 1) *
      taylorCoeff (j + 1 + 1) (fun t => torusPhi K (W 0) (expField (t • A)) (expField (t • B))) =
      s ^ 2 * ∑ j ∈ range (n + 1), s ^ j *
        taylorCoeff (j + 2) (fun t => torusPhi K (W 0) (expField (t • A)) (expField (t • B))) := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; rw [pow_add, pow_add]; ring
  rw [e2] at h1
  have hs2 : (s⁻¹ ^ 2) * s ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs.ne', one_pow]
  have e3 : s⁻¹ ^ 2 * torusPhi K (W 0) (expField (s • A)) (expField (s • B)) -
      ∑ j ∈ range (n + 1), s ^ j *
        taylorCoeff (j + 2) (fun t => torusPhi K (W 0) (expField (t • A)) (expField (t • B))) =
      s⁻¹ ^ 2 * (torusPhi K (W 0) (expField (s • A)) (expField (s • B)) - s ^ 2 * ∑ j ∈ range (n + 1),
        s ^ j * taylorCoeff (j + 2) (fun t => torusPhi K (W 0) (expField (t • A)) (expField (t • B)))) := by
    rw [mul_sub, ← mul_assoc, hs2, one_mul]
  rw [e3, abs_mul, abs_of_pos (by positivity)]
  have hX : (1 + ‖w‖) ^ (n + 2 + 1) ≤ (1 + ‖A‖ + ‖B‖) ^ (n + 3) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc s⁻¹ ^ 2 * |_| ≤ s⁻¹ ^ 2 * (C * s ^ (n + 2 + 1) * (1 + ‖w‖) ^ (n + 2 + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C * s ^ (n + 1) * (1 + ‖w‖) ^ (n + 2 + 1) := by
        rw [show n + 2 + 1 = (n + 1) + 2 by ring, pow_add]
        calc s⁻¹ ^ 2 * (C * (s ^ (n + 1) * s ^ 2) * (1 + ‖w‖) ^ (n + 1 + 2)) =
            (s⁻¹ ^ 2 * s ^ 2) * (C * s ^ (n + 1) * (1 + ‖w‖) ^ (n + 1 + 2)) := by ring
          _ = _ := by rw [hs2, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)

/-- The reorganisation of `Σ_j s^j Y_j`. -/
theorem sum_torusYj_eq (n : ℕ) (s : ℝ) (A : Field (Torus (K.fineSide Lc)) (Lie N))
    (B : Field (Torus Lc) (Lie N)) :
    ∑ j ∈ range (n + 1), s ^ j * torusYj K W G j A B =
      ∑ j ∈ range (n + 1), s ^ j *
          taylorCoeff (j + 2) (fun t => torusPhi K (W 0) (expField (t • A)) (expField (t • B))) +
        ∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)), ∑ j ∈ range (n + 1),
          (if 2 * (h : ℕ) - 2 ≤ j then
            s ^ j * taylorCoeff (j - (2 * (h : ℕ) - 2)) (fun t => (W h).onTorus (expField (t • A)))
          else 0) -
        ∑ e : FreeT K.b (K.fineSide Lc), ∑ j ∈ range (n + 1),
          s ^ j * taylorCoeff j (fun t => Real.log (G.J (t • A e.1) / G.J 0)) := by
  unfold torusYj
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  congr 1
  · congr 1
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, ← filter_filter, sum_filter]
    refine sum_congr rfl fun h hh => ?_
    have h1 : 1 ≤ (h : ℕ) := (mem_filter.1 hh).2
    by_cases h2 : 2 * (h : ℕ) ≤ j + 2
    · have e : j - (2 * (h : ℕ) - 2) = j + 2 - 2 * (h : ℕ) := by
        generalize (h : ℕ) = k at h1 h2 ⊢
        omega
      have e' : 2 * (h : ℕ) - 2 ≤ j := by
        generalize (h : ℕ) = k at h1 h2 ⊢
        omega
      rw [if_pos h2, if_pos e', e]
    · have e : ¬ (2 * (h : ℕ) - 2 ≤ j) := by
        generalize (h : ℕ) = k at h1 h2 ⊢
        omega
      rw [if_neg h2, if_neg e]
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => mul_sum _ _ _

/-- **The expansion of `Y^s`.** -/
theorem ys_taylor (n : ℕ) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∀ (A : Field (Torus (K.fineSide Lc)) (Lie N)) (B : Field (Torus Lc) (Lie N)), s * (‖A‖ + ‖B‖) ≤ ρ →
      |torusYs K W G s A B - ∑ j ∈ range (n + 1), s ^ j * torusYj K W G j A B| ≤
        C * s ^ (n + 1) * (1 + ‖A‖ + ‖B‖) ^ (n + 3) := by
  obtain ⟨ρF, hρF, CF, hCF, hTF⟩ := phi_part K W Lc n
  have hW : ∀ h : Fin (q + 1), ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ v : Field (Torus (K.fineSide Lc)) (Lie N), s * ‖v‖ ≤ ρ →
        |s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField (s • v)) - ∑ j ∈ range (n + 1),
          (if 2 * (h : ℕ) - 2 ≤ j then s ^ j * taylorCoeff (j - (2 * (h : ℕ) - 2))
            (fun t => (W h).onTorus (expField (t • v))) else 0)| ≤
          C * s ^ (n + 1) * (1 + ‖v‖) ^ (n + 1) := fun h =>
    ray_shift_taylor (f := fun A : Field (Torus (K.fineSide Lc)) (Lie N) => (W h).onTorus (expField A))
      (fun m => Lib.OneStep.psi_contDiffAt_zero (W h).toLocalTerms (K.fineSide Lc) (n := m)) _ n
  choose ρW hρW CW hCW hTW using hW
  obtain ⟨ρL, hρL, CL, hCL, hTL⟩ := ray_shift_taylor (logJ_contDiffAt G) 0 n
  set ρ := min ρF (min ρL (univ.inf' univ_nonempty ρW)) with hρ
  have hρ0 : 0 < ρ := lt_min hρF (lt_min hρL ((lt_inf'_iff _).2 fun h _ => hρW h))
  set nF := Fintype.card (FreeT K.b (K.fineSide Lc))
  refine ⟨ρ, hρ0, CF + ∑ h, CW h + nF * CL,
    add_nonneg (add_nonneg hCF (sum_nonneg fun h _ => hCW h)) (mul_nonneg (Nat.cast_nonneg _) hCL),
    fun s hs hs1 A B hAB => ?_⟩
  have hX1 : 1 ≤ 1 + ‖A‖ + ‖B‖ := by linarith [norm_nonneg A, norm_nonneg B]
  set X := 1 + ‖A‖ + ‖B‖
  have hsn : 0 ≤ s ^ (n + 1) := by positivity
  have hsA : s * ‖A‖ ≤ ρ := (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg B]) hs.le).trans hAB
  -- the three parts
  have h1 := hTF s hs hs1 A B (hAB.trans (min_le_left _ _))
  have h2 : ∀ h : Fin (q + 1), |s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField (s • A)) -
      ∑ j ∈ range (n + 1), (if 2 * (h : ℕ) - 2 ≤ j then s ^ j * taylorCoeff (j - (2 * (h : ℕ) - 2))
        (fun t => (W h).onTorus (expField (t • A))) else 0)| ≤ CW h * s ^ (n + 1) * X ^ (n + 3) := by
    intro h
    refine (hTW h s hs hs1 A (hsA.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (inf'_le _ (mem_univ h)))))).trans ?_
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg B]) _).trans
      (pow_le_pow_right₀ hX1 (by omega))) (by have := hCW h; positivity)
  have h3 : ∀ e : FreeT K.b (K.fineSide Lc), |s ^ 0 * Real.log (G.J (s • A e.1) / G.J 0) -
      ∑ j ∈ range (n + 1), (if 0 ≤ j then s ^ j * taylorCoeff (j - 0)
        (fun t => Real.log (G.J (t • A e.1) / G.J 0)) else 0)| ≤ CL * s ^ (n + 1) * X ^ (n + 3) := by
    intro e
    have hAe : ‖A e.1‖ ≤ ‖A‖ := norm_le_pi_norm A e.1
    refine (hTL s hs hs1 (A e.1) ((mul_le_mul_of_nonneg_left hAe hs.le).trans
      (hsA.trans ((min_le_right _ _).trans (min_le_left _ _))))).trans ?_
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
      (by linarith [norm_nonneg B]) _).trans (pow_le_pow_right₀ hX1 (by omega))) (by positivity)
  simp only [pow_zero, one_mul, Nat.zero_le, if_true, Nat.sub_zero] at h3
  rw [sum_torusYj_eq]
  unfold torusYs
  set P := torusPhi K (W 0) (expField (s • A)) (expField (s • B))
  set TF := ∑ j ∈ range (n + 1), s ^ j *
    taylorCoeff (j + 2) (fun t => torusPhi K (W 0) (expField (t • A)) (expField (t • B)))
  have key : s⁻¹ ^ 2 * P + ∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
        s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField (s • A)) -
      ∑ e : FreeT K.b (K.fineSide Lc), Real.log (G.J (s • A e.1) / G.J 0) -
      (TF + ∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)), ∑ j ∈ range (n + 1),
          (if 2 * (h : ℕ) - 2 ≤ j then
            s ^ j * taylorCoeff (j - (2 * (h : ℕ) - 2)) (fun t => (W h).onTorus (expField (t • A)))
          else 0) -
        ∑ e : FreeT K.b (K.fineSide Lc), ∑ j ∈ range (n + 1),
          s ^ j * taylorCoeff j (fun t => Real.log (G.J (t • A e.1) / G.J 0))) =
      (s⁻¹ ^ 2 * P - TF) + ∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
        (s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField (s • A)) - ∑ j ∈ range (n + 1),
          (if 2 * (h : ℕ) - 2 ≤ j then
            s ^ j * taylorCoeff (j - (2 * (h : ℕ) - 2)) (fun t => (W h).onTorus (expField (t • A)))
          else 0)) -
      ∑ e : FreeT K.b (K.fineSide Lc), (Real.log (G.J (s • A e.1) / G.J 0) - ∑ j ∈ range (n + 1),
          s ^ j * taylorCoeff j (fun t => Real.log (G.J (t • A e.1) / G.J 0))) := by
    rw [sum_sub_distrib, sum_sub_distrib]; ring
  rw [key]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  have hW' : |∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
        (s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField (s • A)) - ∑ j ∈ range (n + 1),
          (if 2 * (h : ℕ) - 2 ≤ j then
            s ^ j * taylorCoeff (j - (2 * (h : ℕ) - 2)) (fun t => (W h).onTorus (expField (t • A)))
          else 0))| ≤ (∑ h, CW h) * s ^ (n + 1) * X ^ (n + 3) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun h _ => h2 h).trans ?_)
    rw [← sum_mul, ← sum_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hsn) (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun h _ _ => hCW h
  have hL' : |∑ e : FreeT K.b (K.fineSide Lc), (Real.log (G.J (s • A e.1) / G.J 0) -
      ∑ j ∈ range (n + 1), s ^ j * taylorCoeff j (fun t => Real.log (G.J (t • A e.1) / G.J 0)))| ≤
      nF * CL * s ^ (n + 1) * X ^ (n + 3) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => h3 e).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have := add_le_add (add_le_add h1 hW') hL'
  calc _ ≤ CF * s ^ (n + 1) * X ^ (n + 3) + (∑ h, CW h) * s ^ (n + 1) * X ^ (n + 3) +
        nF * CL * s ^ (n + 1) * X ^ (n + 3) := this
    _ = _ := by ring

end YMFlow.M2.Proofs.LaplaceAsymp
