module

public import YMFlow.M2.Proofs.PertConv.GoodLim
public import Mathlib.Analysis.SpecificLimits.Basic
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Torus.Torus01

/-!
# x.pertconv, helper: the linear recursion `Y_{m+1} = J_{s+m}^*Y_m + X_{m+1}`

Unrolled (08:366-372): `Y_m = Σ_{i+j=m} J_{s+i,j}^*X_i` by `J_{s+m}^*J_{s+i,j}^* = J_{s+i,j+1}^*`
(`pull_comp`), and `‖Y_m‖_{ν'} ≤ CB(1-e^{-c/2})^{-1} e^{-min(c/2,c₀)m}` when `‖X_i‖_ν ≤ Be^{-c₀i}` and
`‖J_{s+i,j}^*X_i‖_{ν'} ≤ Ce^{-cj}‖X_i‖_ν`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ}

attribute [local instance] Lib.Resolvent.normSMulCML

/-! ## Absolute convergence from column sums -/

theorem absConv_of_colB {l : ℕ} (hl : 0 < l) {A : Kern} {a' : ℝ} (hA' : Lib.Torus.ColB A a') {F : Form N l}
    (hF : F.wnorm 0 ≠ ⊤) : M2.ScalingAll.AbsConv A F := fun fs => by
  set B := (F.wnorm 0).toReal
  have hb : ∀ es, ‖F es‖ ≤ B := fun es => by
    have h := Lib.Misc.coef_le_of_wnorm hl (ν := 0) ENNReal.toReal_nonneg F (by rw [ENNReal.ofReal_toReal hF]) es
    simpa using h
  obtain ⟨hs, -⟩ := Lib.Gaussian.tsum_pi_prod_real l (fun s e => A e (fs s)) (fun s =>
    (hA' (fs s)).1.congr fun e => by rw [Real.norm_eq_abs]; rfl)
  refine Summable.of_nonneg_of_le (fun _ => Lib.Resolvent.cnorm_nonneg _) (fun es => ?_) (hs.mul_right B)
  refine (norm_smul_le (α := ℝ) (β := Lib.Misc.CM N l) _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hb es) (norm_nonneg _)

/-! ## Row and column sums of `J_{m,j}` -/

theorem jmulti_bounds {p : BlockParams} {a : ℝ} (hJ : ∀ m, Lib.Torus.RowB (Jseq p m) a ∧ Lib.Torus.ColB (Jseq p m) a)
    (i : ℕ) : ∀ j, Lib.Torus.RowB (Jmulti p i j) (a ^ j) ∧ Lib.Torus.ColB (Jmulti p i j) (a ^ j)
  | 0 => by rw [pow_zero]; exact ⟨Lib.Misc.rowB_idK, Lib.Misc.colB_idK⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := jmulti_bounds hJ i j
    refine ⟨?_, ?_⟩
    · rw [pow_succ]; exact Lib.Torus.RowB.comp h1 (hJ (i + j)).1
    · rw [pow_succ']; exact Lib.Torus.ColB.comp h2 (hJ (i + j)).2

theorem jmulti_step {l : ℕ} (hl : 0 < l) {p : BlockParams} {a : ℝ}
    (hJ : ∀ m, Lib.Torus.RowB (Jseq p m) a ∧ Lib.Torus.ColB (Jseq p m) a) (i j : ℕ) {X : Form N l} (hX : X.wnorm 0 ≠ ⊤) :
    formPullK (Jseq p (i + j)) (formPullK (Jmulti p i j) X) = formPullK (Jmulti p i (j + 1)) X :=
  Lib.Resolvent.pull_comp hl (jmulti_bounds hJ i j).1 (jmulti_bounds hJ i j).2 (hJ (i + j)).1 (hJ (i + j)).2 hX

/-! ## The unrolled recursion -/

theorem unroll {l : ℕ} (hl : 0 < l) {p : BlockParams} {a : ℝ}
    (hJ : ∀ m, Lib.Torus.RowB (Jseq p m) a ∧ Lib.Torus.ColB (Jseq p m) a) (s : ℕ) (X Y : ℕ → Form N l)
    (hX : ∀ i, (X i).wnorm 0 ≠ ⊤) (hfin : ∀ i j, (formPullK (Jmulti p (s + i) j) (X i)).wnorm 0 ≠ ⊤)
    (h0 : Y 0 = X 0) (hrec : ∀ m, Y (m + 1) = formPullK (Jseq p (s + m)) (Y m) + X (m + 1)) :
    ∀ m, Y m = ∑ x ∈ Finset.antidiagonal m, formPullK (Jmulti p (s + x.1) x.2) (X x.1) := by
  intro m
  induction m with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0]
    exact (Lib.Misc.pull_idK _).symm
  | succ m ih =>
    rw [hrec m, ih, Finset.Nat.sum_antidiagonal_succ']
    rw [(Lib.Resolvent.pull_sum (J := Jseq p (s + m)) (Finset.antidiagonal m)
      (fun x => formPullK (Jmulti p (s + x.1) x.2) (X x.1))
      fun x _ => absConv_of_colB hl (hJ (s + m)).2 (hfin x.1 x.2)).2]
    have e1 : formPullK (Jmulti p (s + (m + 1)) 0) (X (m + 1)) = X (m + 1) := Lib.Misc.pull_idK _
    rw [e1, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have e2 : s + m = (s + x.1) + x.2 := by omega
    rw [e2]
    exact jmulti_step hl hJ (s + x.1) x.2 (hX x.1)

/-! ## The bound -/

theorem wnorm_sum_le {l : ℕ} {ι : Type} (s : Finset ι) (F : ι → Form N l) (ν : ℝ) :
    (∑ i ∈ s, F i).wnorm ν ≤ ∑ i ∈ s, (F i).wnorm ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Lib.OneStep.wnorm_zero, le_refl]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (Lib.Taylor.wnorm_add_le _ _ ν).trans (add_le_add le_rfl ih)

theorem geom_exp_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.exp (-(c * k)) ≤ 1 / (1 - Real.exp (-c)) := by
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e : ∀ k : ℕ, Real.exp (-(c * k)) = Real.exp (-c) ^ k := fun k => by
    rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [e]
  rw [one_div, ← tsum_geometric_of_lt_one hr0 hr1]
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun k _ => pow_nonneg hr0 k

theorem antidiag_bound {c c₀ : ℝ} (hc : 0 < c) (hc₀ : 0 ≤ c₀) (m : ℕ) :
    ∑ x ∈ Finset.antidiagonal m, Real.exp (-(c * x.2)) * Real.exp (-(c₀ * x.1)) ≤
      Real.exp (-(min (c / 2) c₀ * m)) * (1 / (1 - Real.exp (-(c / 2)))) := by
  set d := min (c / 2) c₀
  have hd1 : d ≤ c / 2 := min_le_left _ _
  have hd2 : d ≤ c₀ := min_le_right _ _
  have hd0 : 0 ≤ d := le_min (by linarith) hc₀
  have hterm : ∀ x ∈ Finset.antidiagonal m, Real.exp (-(c * x.2)) * Real.exp (-(c₀ * x.1)) ≤
      Real.exp (-(d * m)) * Real.exp (-(c / 2 * x.2)) := fun x hx => by
    rw [Finset.mem_antidiagonal] at hx
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hm : (m : ℝ) = x.1 + x.2 := by rw [← hx]; push_cast; ring
    rw [hm]
    have h1 : (0 : ℝ) ≤ x.1 := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ x.2 := Nat.cast_nonneg _
    nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hs : ∑ x ∈ Finset.antidiagonal m, Real.exp (-(c / 2 * x.2)) =
      ∑ k ∈ Finset.range (m + 1), Real.exp (-(c / 2 * k)) := by
    have hsw := Finset.Nat.sum_antidiagonal_swap (n := m)
      (f := fun x : ℕ × ℕ => Real.exp (-(c / 2 * x.1)))
    simp only [Prod.fst_swap] at hsw
    rw [hsw]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => Real.exp (-(c / 2 * i))) m
  rw [hs]
  exact geom_exp_le (by linarith) (m + 1)

/-- **The solver.** -/
theorem solve_bound {l : ℕ} (hl : 0 < l) {p : BlockParams} {a : ℝ}
    (hJ : ∀ m, Lib.Torus.RowB (Jseq p m) a ∧ Lib.Torus.ColB (Jseq p m) a) (s : ℕ) (X Y : ℕ → Form N l)
    {ν ν' c C B c₀ : ℝ} (hν : 0 ≤ ν) (hν' : 0 ≤ ν') (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B) (hc₀ : 0 ≤ c₀)
    (hXb : ∀ i, (X i).wnorm ν ≤ ENNReal.ofReal (B * Real.exp (-(c₀ * i))))
    (hpull : ∀ i j, (formPullK (Jmulti p (s + i) j) (X i)).wnorm ν' ≤
      ENNReal.ofReal (C * Real.exp (-(c * j))) * (X i).wnorm ν)
    (h0 : Y 0 = X 0) (hrec : ∀ m, Y (m + 1) = formPullK (Jseq p (s + m)) (Y m) + X (m + 1)) (m : ℕ) :
    (Y m).wnorm ν' ≤ ENNReal.ofReal (C * B * (1 / (1 - Real.exp (-(c / 2)))) *
      Real.exp (-(min (c / 2) c₀ * m))) := by
  have hT : ∀ i j, (formPullK (Jmulti p (s + i) j) (X i)).wnorm ν' ≤
      ENNReal.ofReal (C * B * (Real.exp (-(c * j)) * Real.exp (-(c₀ * i)))) := fun i j => by
    refine (hpull i j).trans ?_
    calc ENNReal.ofReal (C * Real.exp (-(c * j))) * (X i).wnorm ν
        ≤ ENNReal.ofReal (C * Real.exp (-(c * j))) * ENNReal.ofReal (B * Real.exp (-(c₀ * i))) := by
          gcongr; exact hXb i
      _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_pos _).le)]
          congr 1; ring
  have hX0 : ∀ i, (X i).wnorm 0 ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Lib.OneStep.wnorm_mono_Actions _ hν).trans (hXb i))
  have hfin : ∀ i j, (formPullK (Jmulti p (s + i) j) (X i)).wnorm 0 ≠ ⊤ := fun i j =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Lib.OneStep.wnorm_mono_Actions _ hν').trans (hT i j))
  rw [unroll hl hJ s X Y hX0 hfin h0 hrec m]
  refine (wnorm_sum_le _ _ ν').trans ?_
  refine (Finset.sum_le_sum fun x _ => hT x.1 x.2).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  have := antidiag_bound hc hc₀ m
  have hCB : 0 ≤ C * B := mul_nonneg hC hB
  calc C * B * ∑ x ∈ Finset.antidiagonal m, Real.exp (-(c * x.2)) * Real.exp (-(c₀ * x.1))
      ≤ C * B * (Real.exp (-(min (c / 2) c₀ * m)) * (1 / (1 - Real.exp (-(c / 2))))) :=
        mul_le_mul_of_nonneg_left this hCB
    _ = _ := by ring

end YMFlow.M2.Proofs.PertConv
