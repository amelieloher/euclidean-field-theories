module

public import YMFlow.M1.Proofs.Pointwise.Series
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor02
import YMFlow.Lib.Torus.Torus06

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {c₁ : ℝ} {L : Lib.SUChart.Mat N → Lib.SUChart.Mat N}
variable {R : Type} [DecidableEq R]

theorem exp_matL_add_smul (X : Lie N) (s τ : ℝ) :
    NormedSpace.exp (Lib.SUChart.iota N ((s + τ) • X)) =
      NormedSpace.exp (Lib.SUChart.iota N (τ • X)) * NormedSpace.exp (Lib.SUChart.iota N (s • X)) := by
  have h := NormedSpace.exp_add_of_commute (((Commute.refl (Lib.SUChart.iota N X)).smul_left τ).smul_right s)
  simp only [map_smul]
  rw [add_comm s τ, add_smul]
  exact h

omit [DecidableEq R] in
theorem expMul_add_smul (s τ : ℝ) (A : Field R (Lie N)) (U : Field R (SU N)) :
    expMul ((s + τ) • A) U = expMul (τ • A) (expMul (s • A) U) := by
  funext e
  simp only [expMul, Pi.smul_apply]
  rw [← mul_assoc, ← Lib.Torus.expSU_add_smul]

/-- The restriction of a field of Lie algebra elements to the links of `X`. -/
def resA (X : Finset (Link R)) (A : Field R (Lie N)) : X → Lie N := fun e => A e

theorem curve_eq {X : Finset (Link R)} {f : Field R (SU N) → ℝ}
    (hf : DependsOn f (X : Set (Link R))) (U : Field R (SU N)) (A : Field R (Lie N)) (s : ℝ) :
    f (expMul (s • A) U) = chart f X U (s • resA X A) := by
  unfold chart
  refine hf _ _ fun e he => ?_
  have key : extendZero X (s • resA X A) e = s • A e := dif_pos he
  simp only [expMul, Pi.smul_apply, key]

omit [DecidableEq R] in
theorem norm_resA_le (X : Finset (Link R)) (A : Field R (Lie N)) :
    ‖resA X A‖ ^ 2 ≤ ∑ e ∈ X, ‖A e‖ ^ 2 := by
  have h0 : 0 ≤ ∑ e ∈ X, ‖A e‖ ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
  have : ‖resA X A‖ ≤ Real.sqrt (∑ e ∈ X, ‖A e‖ ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun e => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun e : Link R => ‖A e‖ ^ 2) (fun e _ => sq_nonneg _) e.2
  calc ‖resA X A‖ ^ 2 ≤ Real.sqrt (∑ e ∈ X, ‖A e‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := Real.sq_sqrt h0

omit [DecidableEq R] in
theorem norm_resA_le' (X : Finset (Link R)) (A : Field R (Lie N)) {a : ℝ} (hA : ∀ e, ‖A e‖ ≤ a) (ha : 0 ≤ a) :
    ‖resA X A‖ ≤ a :=
  (pi_norm_le_iff_of_nonneg ha).2 fun e => hA e

theorem iteratedDeriv_curve (hL : LogOK N c₁ L) (hN : N ≠ 0) {X : Finset (Link R)}
    {f : Field R (SU N) → ℝ} (hf : DependsOn f (X : Set (Link R))) {n : ℕ}
    (hCk : ∀ U, ContDiffAt ℝ n (chart f X U) 0) (U : Field R (SU N)) (A : Field R (Lie N))
    (s : ℝ) {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (fun t : ℝ => f (expMul (t • A) U)) s =
      iteratedFDeriv ℝ k (chart f X (expMul (s • A) U)) 0 (fun _ => resA X A) := by
  have e1 : (fun τ : ℝ => f (expMul ((s + τ) • A) U)) =
      chart f X (expMul (s • A) U) ∘ (ContinuousLinearMap.toSpanSingleton ℝ (resA X A)) := by
    funext τ
    rw [expMul_add_smul, curve_eq hf]
    rfl
  have e2 := iteratedDeriv_comp_const_add k (fun t : ℝ => f (expMul (t • A) U)) s
  have e3 := congrFun e2 0
  rw [add_zero] at e3
  rw [← e3]
  simp only [e1]
  rw [iteratedDeriv_eq_iteratedFDeriv, Lib.Taylor.iteratedFDeriv_comp_clm_at _
    ((contDiffAt_chart_ball hL hN hf hCk _ _).of_le (by exact_mod_cast hk)) le_rfl]
  simp

theorem contDiff_curve (hL : LogOK N c₁ L) (hN : N ≠ 0) {X : Finset (Link R)}
    {f : Field R (SU N) → ℝ} (hf : DependsOn f (X : Set (Link R))) {n : ℕ}
    (hCk : ∀ U, ContDiffAt ℝ n (chart f X U) 0) (U : Field R (SU N)) (A : Field R (Lie N)) :
    ContDiff ℝ n (fun t : ℝ => f (expMul (t • A) U)) := by
  have : (fun t : ℝ => f (expMul (t • A) U)) =
      chart f X U ∘ (ContinuousLinearMap.toSpanSingleton ℝ (resA X A)) := by
    funext t
    rw [curve_eq hf]
    rfl
  rw [this]
  exact (contDiff_chart hL hN hf hCk U).comp (ContinuousLinearMap.toSpanSingleton ℝ _).contDiff

theorem norm_iteratedDeriv_curve_le (hL : LogOK N c₁ L) (hN : N ≠ 0) {X : Finset (Link R)}
    {f : Field R (SU N) → ℝ} (hf : DependsOn f (X : Set (Link R))) {n : ℕ}
    (hCk : ∀ U, ContDiffAt ℝ n (chart f X U) 0) (U : Field R (SU N)) (A : Field R (Lie N))
    (s : ℝ) {k : ℕ} (hk : k ≤ n) {M : ℝ} (hM : ∀ U, ‖iteratedFDeriv ℝ k (chart f X U) 0‖ ≤ M) :
    |iteratedDeriv k (fun t : ℝ => f (expMul (t • A) U)) s| ≤ M * ‖resA X A‖ ^ k := by
  rw [iteratedDeriv_curve hL hN hf hCk U A s hk]
  refine ((iteratedFDeriv ℝ k (chart f X (expMul (s • A) U)) 0).le_opNorm _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (norm_nonneg _) _)

theorem ser_curve {I : Type} (hL : LogOK N c₁ L) (hN : N ≠ 0) (X : I → Finset (Link R))
    (F : I → Field R (SU N) → ℝ) (hDep : ∀ i, DependsOn (F i) (X i : Set (Link R)))
    (hCk : ∀ i U, ContDiffAt ℝ 2 (chart (F i) (X i) U) 0) (m : I → ℝ) (hm : Summable m)
    (hM : ∀ i U l, l ≤ 2 → ‖iteratedFDeriv ℝ l (chart (F i) (X i) U) 0‖ ≤ m i)
    (U : Field R (SU N)) (A : Field R (Lie N)) {a : ℝ} (hA : ∀ e, ‖A e‖ ≤ a) (ha : 0 ≤ a) :
    ContDiff ℝ 2 (fun t : ℝ => ∑' i, F i (expMul (t • A) U)) ∧ ∀ s : ℝ,
      iteratedDeriv 2 (fun t : ℝ => ∑' i, F i (expMul (t • A) U)) s =
        ∑' i, iteratedDeriv 2 (fun t : ℝ => F i (expMul (t • A) U)) s := by
  have hb : ∀ (k : ℕ) (i : I) (x : ℝ), k ≤ 2 →
      ‖iteratedFDeriv ℝ k (fun t : ℝ => F i (expMul (t • A) U)) x‖ ≤ m i * a ^ k := by
    intro k i x hk
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    refine (norm_iteratedDeriv_curve_le hL hN (hDep i) (hCk i) U A x hk (hM i · k hk)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_resA_le' _ _ hA ha) k) ((norm_nonneg _).trans (hM i U k hk))
  have hv : ∀ k : ℕ, (k : ℕ∞) ≤ 2 → Summable (fun i => m i * a ^ k) :=
    fun k _ => hm.mul_right _
  have hf : ∀ i, ContDiff ℝ 2 (fun t : ℝ => F i (expMul (t • A) U)) :=
    fun i => contDiff_curve hL hN (hDep i) (hCk i) U A
  refine ⟨contDiff_tsum (N := 2) hf hv (fun k i x hk => hb k i x (by exact_mod_cast hk)),
    fun s => ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_tsum_apply (N := 2) hf hv
    (fun k i x hk => hb k i x (by exact_mod_cast hk)) (by norm_num)]
  have hs : Summable fun i => iteratedFDeriv ℝ 2 (fun t : ℝ => F i (expMul (t • A) U)) s :=
    Summable.of_norm_bounded (hv 2 (by norm_num)) fun i => hb 2 i s le_rfl
  rw [ContinuousMultilinearMap.tsum_eval hs]
  rfl

end YMFlow.M1.Pointwise
