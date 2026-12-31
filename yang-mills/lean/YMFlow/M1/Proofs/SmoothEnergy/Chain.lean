module

public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06

/-!
# SmoothEnergy: the logarithm of a product of exponentials, smooth near `0`

`Psi0 k y = log(exp(y_{k-1}) ⋯ exp(y_0))` (the map of `Mixed.logProd` with the scaling removed) is `C^∞`
near `y = 0` when `N ≥ 1` (`contDiffAt_Psi0`, from `LogRadius`), and `exp(Psi0 y) = ∏ exp(y_i)` near `0`.
-/

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ}

/-- `log(exp(y_{k-1}) ⋯ exp(y_0))`, the map `logProd` of Statement 2.9 without the scaling of `y_i = t_i X_i`. -/
noncomputable def Psi0 (k : ℕ) (y : Fin k → Lie N) : Lie N :=
  logSU (List.ofFn fun i : Fin k => expSU (y (Fin.rev i))).prod

/-- The matrix `exp(y_{k-1}) ⋯ exp(y_0)`. -/
noncomputable def Pm (k : ℕ) (y : Fin k → Lie N) : Lib.SUChart.Mat N :=
  (List.ofFn fun i : Fin k => NormedSpace.exp (Lib.SUChart.iota N (y (Fin.rev i)))).prod

theorem coe_prod_expSU (k : ℕ) (y : Fin k → Lie N) :
    (((List.ofFn fun i : Fin k => expSU (y (Fin.rev i))).prod : SU N) : Lib.SUChart.Mat N) = Pm k y := by
  have := map_list_prod (Submonoid.subtype (Matrix.specialUnitaryGroup (Fin N) ℂ))
    (List.ofFn fun i : Fin k => expSU (y (Fin.rev i)))
  rw [List.map_ofFn] at this
  exact this

theorem Pm_succ (k : ℕ) (y : Fin (k + 1) → Lie N) :
    Pm (k + 1) y = NormedSpace.exp (Lib.SUChart.iota N (y (Fin.last k))) * Pm k (fun i => y i.castSucc) := by
  unfold Pm
  rw [List.ofFn_succ]
  simp [Fin.rev_succ]

theorem contDiff_Pm (k : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (Pm (N := N) k) := by
  induction k with
  | zero =>
    have : Pm (N := N) 0 = fun _ => 1 := by funext y; simp [Pm]
    rw [this]; exact contDiff_const
  | succ k ih =>
    have h1 : ContDiff ℝ n (fun y : Fin (k + 1) → Lie N =>
        NormedSpace.exp (Lib.SUChart.iota N (y (Fin.last k)))) :=
      (Lib.SUChart.contDiff_exp_mat (n := n)).comp ((Lib.SUChart.iota N).contDiff.comp (contDiff_apply ℝ (Lie N) (Fin.last k)))
    have h2 : ContDiff ℝ n (fun y : Fin (k + 1) → Lie N => Pm k (fun i => y i.castSucc)) :=
      ih.comp (contDiff_pi.2 fun i => contDiff_apply ℝ (Lie N) i.castSucc)
    have : Pm (N := N) (k + 1) = fun y => NormedSpace.exp (Lib.SUChart.iota N (y (Fin.last k))) *
        Pm k (fun i => y i.castSucc) := by funext y; exact Pm_succ k y
    rw [this]
    exact h1.mul h2

theorem Pm_zero (k : ℕ) : Pm (N := N) k 0 = 1 := by
  simp [Pm, Lib.SUChart.iota_apply, Lib.SUChart.mat_zero]

/-- The clauses of `LogRadius` which are used. -/
theorem logmat_of_logRadius {c₁ : ℝ} (h : LogRadius N c₁) :
    ∃ L : Lib.SUChart.Mat N → Lib.SUChart.Mat N, 0 < c₁ ∧
      ∀ V : SU N, absSU V < c₁ → expSU (logSU V) = V ∧ L (V : Lib.SUChart.Mat N) = (logSU V).mat ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L (V : Lib.SUChart.Mat N) := by
  obtain ⟨h0, -, h2, -, L, -, -, h3⟩ := h
  exact ⟨L, h0, fun V hV => ⟨(h2 V hV).2.1, (h3 V hV).2.1, (h3 V hV).2.2⟩⟩

theorem eventually_abs_Pm_lt (hN : N ≠ 0) {c₁ : ℝ} (hc : 0 < c₁) (k : ℕ) :
    ∀ᶠ y in nhds (0 : Fin k → Lie N), Lib.Misc.absMat (Pm k y) < c₁ := by
  have hcont : Continuous fun y : Fin k → Lie N => Lib.Misc.absMat (Pm k y) :=
    Lib.Misc.continuous_absMat.comp (contDiff_Pm (n := 0) k).continuous
  have h0 : Lib.Misc.absMat (Pm (N := N) k 0) < c₁ := by rw [Pm_zero, Lib.Misc.absMat_one hN]; exact hc
  exact hcont.continuousAt.eventually_lt continuousAt_const h0

theorem Psi0_eq {c₁ : ℝ} (L : Lib.SUChart.Mat N → Lib.SUChart.Mat N)
    (hL : ∀ V : SU N, absSU V < c₁ → expSU (logSU V) = V ∧ L (V : Lib.SUChart.Mat N) = (logSU V).mat)
    (k : ℕ) (y : Fin k → Lie N) (hy : Lib.Misc.absMat (Pm k y) < c₁) :
    Psi0 k y = Lib.SUChart.skewL N (L (Pm k y)) := by
  have hV : absSU (List.ofFn fun i : Fin k => expSU (y (Fin.rev i))).prod < c₁ := by
    rw [Lib.Misc.absSU_eq, coe_prod_expSU]; exact hy
  have := (hL _ hV).2
  rw [coe_prod_expSU] at this
  rw [Psi0, ← coe_prod_expSU] at *
  rw [this]
  exact (Lib.SUChart.skewL_matL _).symm

theorem contDiffAt_Psi0 (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (k : ℕ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Psi0 (N := N) k) 0 := by
  obtain ⟨L, hc, hL⟩ := logmat_of_logRadius h
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L (Pm (N := N) k 0) := by
    rw [Pm_zero]
    have := (hL 1 (by rw [Lib.Misc.absSU_eq]; exact (by simpa using (Lib.Misc.absMat_one hN).symm ▸ hc))).2.2
    simpa using this
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => Lib.SUChart.skewL N (L (Pm k y))) 0 :=
    (Lib.SUChart.skewL N).contDiff.contDiffAt.comp (0 : Fin k → Lie N)
      (h1.comp (0 : Fin k → Lie N) (contDiff_Pm k).contDiffAt)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [eventually_abs_Pm_lt hN hc k] with y hy
  exact Psi0_eq L (fun V hV => ⟨(hL V hV).1, (hL V hV).2.1⟩) k y hy

theorem expSU_Psi0 (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (k : ℕ) :
    ∀ᶠ y in nhds (0 : Fin k → Lie N),
      expSU (Psi0 k y) = (List.ofFn fun i : Fin k => expSU (y (Fin.rev i))).prod := by
  obtain ⟨L, hc, hL⟩ := logmat_of_logRadius h
  filter_upwards [eventually_abs_Pm_lt hN hc k] with y hy
  have hV : absSU (List.ofFn fun i : Fin k => expSU (y (Fin.rev i))).prod < c₁ := by
    rw [Lib.Misc.absSU_eq, coe_prod_expSU]; exact hy
  exact (hL _ hV).1

theorem Psi0_zero {c₁ : ℝ} (h : LogRadius N c₁) (k : ℕ) : Psi0 (N := N) k 0 = 0 := by
  obtain ⟨h0, -, -, h3, -⟩ := h
  have h1 : (List.ofFn fun i : Fin k => expSU ((0 : Fin k → Lie N) (Fin.rev i))).prod = expSU 0 := by
    apply Subtype.ext
    rw [coe_prod_expSU, Pm_zero]
    show (1 : Lib.SUChart.Mat N) = NormedSpace.exp (0 : Lib.SUChart.Mat N)
    rw [NormedSpace.exp_zero]
  rw [Psi0, h1]
  have := h3 0 (by simpa using h0)
  simpa using this

end YMFlow.M1.SmoothEnergy
