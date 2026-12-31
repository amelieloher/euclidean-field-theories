module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.PowerSeries.Basic
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Series.Series01

/-!
# YMFlow.Lib.Poly.Poly01

Library subject `Poly`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Backstep.Poly`
- `YMFlow.M1.Proofs.PolyLocal.Sums`
- `YMFlow.M1.Proofs.PolyLocal.Tree`
- `YMFlow.M1.Proofs.PolyLocal.Weight`
- `YMFlow.M2.Proofs.HeatGauss.PolyCalc`
- `YMFlow.M1.Proofs.PolyLocal.Eval`
- `YMFlow.M1.Proofs.PolyLocal.Term`
- `YMFlow.M1.Proofs.Scaling.Interp`
- `YMFlow.M2.Proofs.CritCoeff.Calc.BD`
- `YMFlow.M2.Proofs.PolyBridge.Lift`
- `YMFlow.M1.Proofs.PolyLocal.Bound`
- `YMFlow.M1.Proofs.Backstep.T4`
- `YMFlow.M1.Proofs.Fluctuation.Poly`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow MeasureTheory
open scoped ENNReal NNReal
variable {N d l : ℕ}

theorem nnnorm_cmm_zero :
    ‖(0 : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)‖₊ = 0 :=
  NNReal.eq (ContinuousMultilinearMap.opNorm_zero.trans NNReal.coe_zero.symm)

theorem tsum_pi_eq {α : Type} [AddCommMonoid α] [TopologicalSpace α] [T2Space α] (X : Finset (Link ℤ))
    (F : (Fin l → Link ℤ) → α) (hF : ∀ es, (∃ i, es i ∉ X) → F es = 0) :
    ∑' es, F es = ∑ es ∈ Fintype.piFinset (fun _ : Fin l => X), F es := by
  classical
  rw [tsum_eq_sum]
  intro es hes
  apply hF
  by_contra hcon
  push Not at hcon
  exact hes (Fintype.mem_piFinset.2 hcon)

/-- A polynomial at a field which vanishes off the finite set `S` is a finite sum. -/
theorem eval_eq_finite (P : Poly N d) (S : Finset (Link ℤ)) {A : Field ℤ (Lie N)}
    (hA : ∀ e, e ∉ S → A e = 0) :
    P.eval A = ∑ l ∈ Finset.range (d + 1), ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S),
      P.coef l es (fun i => A (es i)) := by
  unfold Poly.eval
  refine Finset.sum_congr rfl fun l _ => tsum_pi_eq S _ fun es ⟨i, hi⟩ => ?_
  exact (P.coef l es).map_coord_zero i (hA _ hi)

/-- Fields which agree on `X` have the same value for a polynomial whose forms vanish off `X`. -/
theorem eval_congr_on (P : Poly N d) (X : Set (Link ℤ))
    (hX : ∀ l es, (∃ i : Fin l, es i ∉ X) → P.coef l es = 0) {A A' : Field ℤ (Lie N)}
    (h : ∀ e ∈ X, A e = A' e) : P.eval A = P.eval A' := by
  unfold Poly.eval
  refine Finset.sum_congr rfl fun l _ => tsum_congr fun es => ?_
  by_cases hes : ∃ i : Fin l, es i ∉ X
  · rw [hX l es hes]; rfl
  · push Not at hes
    congr 1
    funext i
    exact h _ (hes i)

theorem summable_norm_coef {P : Poly N d} (hP : P.wnorm 0 ≠ ⊤) (l : ℕ) :
    Summable fun es : Fin l → Link ℤ => ‖P.coef l es‖ := by
  by_cases hl : l ≤ d
  · have hle : (∑' es : Fin l → Link ℤ, (‖P.coef l es‖₊ : ℝ≥0∞)) ≤ P.wnorm 0 := by
      unfold Poly.wnorm
      refine le_trans ?_ (Finset.single_le_sum (f := fun l => ∑' es : Fin l → Link ℤ,
        ENNReal.ofReal (Real.exp (0 * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞))
        (fun _ _ => zero_le) (Finset.mem_range.2 (by omega : l < d + 1)))
      simp
    have hne := ne_top_of_le_ne_top hP hle
    exact (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hne)).congr
      fun _ => coe_nnnorm _
  · have h0 : ∀ es, ‖P.coef l es‖ = 0 := fun es => by
      rw [P.coef_eq_zero l (by omega)]
      exact ContinuousMultilinearMap.opNorm_zero
    exact (summable_zero : Summable fun _ : Fin l → Link ℤ => (0 : ℝ)).congr fun es => (h0 es).symm

/-- `Σ_l Σ_es ‖P^{(l)}(es)‖ = ‖P‖°_0` (as a real number). -/
theorem sum_tsum_norm_coef {P : Poly N d} (hP : P.wnorm 0 ≠ ⊤) :
    ∑ l ∈ Finset.range (d + 1), ∑' es : Fin l → Link ℤ, ‖P.coef l es‖ = (P.wnorm 0).toReal := by
  have hw : P.wnorm 0 = ∑ l ∈ Finset.range (d + 1), ∑' es : Fin l → Link ℤ,
      (‖P.coef l es‖₊ : ℝ≥0∞) := by
    unfold Poly.wnorm
    simp
  rw [hw] at hP ⊢
  rw [ENNReal.toReal_sum fun l hl => ne_top_of_le_ne_top hP
    (Finset.single_le_sum (f := fun l => ∑' es : Fin l → Link ℤ, (‖P.coef l es‖₊ : ℝ≥0∞))
      (fun _ _ => zero_le) hl)]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hne : (∑' es : Fin l → Link ℤ, (‖P.coef l es‖₊ : ℝ≥0∞)) ≠ ⊤ := ne_top_of_le_ne_top hP
    (Finset.single_le_sum (f := fun l => ∑' es : Fin l → Link ℤ, (‖P.coef l es‖₊ : ℝ≥0∞))
      (fun _ _ => zero_le) hl)
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.coe_ne_top]
  rfl

/-- `|Σ_es F(es)[A,…,A]| ≤ M^l Σ_es ‖F(es)‖` for `|A| ≤ M`. -/
theorem abs_tsum_form_le {P : Poly N d} (hP : P.wnorm 0 ≠ ⊤) (l : ℕ) {A : Field ℤ (Lie N)} {M : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ M) :
    |∑' es : Fin l → Link ℤ, P.coef l es (fun i => A (es i))| ≤
      (∑' es : Fin l → Link ℤ, ‖P.coef l es‖) * M ^ l := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA ((0 : Pt ℤ), 0))
  have hs := summable_norm_coef hP l
  have hpt : ∀ es : Fin l → Link ℤ, ‖P.coef l es (fun i => A (es i))‖ ≤ ‖P.coef l es‖ * M ^ l :=
    fun es => by
      refine ((P.coef l es).le_opNorm _).trans ?_
      gcongr
      calc ∏ i, ‖A (es i)‖ ≤ ∏ _i : Fin l, M :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hA _)
        _ = M ^ l := by simp
  have hs2 : Summable fun es : Fin l → Link ℤ => ‖P.coef l es (fun i => A (es i))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hs.mul_right _)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs2).trans ?_
  rw [← tsum_mul_right]
  exact hs2.tsum_le_tsum hpt (hs.mul_right _)

/-- `|P(A)| ≤ ‖P‖°_0 (1 + M)^d` for `|A| ≤ M`. -/
theorem abs_eval_le {P : Poly N d} (hP : P.wnorm 0 ≠ ⊤) {A : Field ℤ (Lie N)} {M : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ M) : |P.eval A| ≤ (P.wnorm 0).toReal * (1 + M) ^ d := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA ((0 : Pt ℤ), 0))
  unfold Poly.eval
  rw [← sum_tsum_norm_coef hP, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  refine (abs_tsum_form_le hP l hA).trans ?_
  have hl' : l ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  have h0 : 0 ≤ ∑' es : Fin l → Link ℤ, ‖P.coef l es‖ := tsum_nonneg fun _ => ContinuousMultilinearMap.opNorm_nonneg _
  gcongr
  calc M ^ l ≤ (1 + M) ^ l := pow_le_pow_left₀ hM (by linarith) l
    _ ≤ (1 + M) ^ d := pow_le_pow_right₀ (by linarith) hl'

/-- The polynomial at `ϱB`: the form of degree `l` is multiplied by `ϱ^l`. -/
theorem eval_smul (P : Poly N d) (ϱ : ℝ) (A : Field ℤ (Lie N)) :
    P.eval (ϱ • A) = ∑ l ∈ Finset.range (d + 1),
      ϱ ^ l * ∑' es : Fin l → Link ℤ, P.coef l es (fun i => A (es i)) := by
  unfold Poly.eval
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun es => ?_
  simp only [Pi.smul_apply]
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  simp

/-- `|Q(ϱB) - Q(B)| ≤ (ϱ^d - 1) ‖Q - Q(0)‖°_0 (1 + M)^d` for `ϱ ≥ 1` and `|B| ≤ M`. -/
theorem abs_eval_smul_sub_le {P : Poly N d} (hP : P.wnorm 0 ≠ ⊤) {A : Field ℤ (Lie N)} {M ϱ : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ M) (hϱ : 1 ≤ ϱ) :
    |P.eval (ϱ • A) - P.eval A| ≤ (ϱ ^ d - 1) * (P.wnormNC 0).toReal * (1 + M) ^ d := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA ((0 : Pt ℤ), 0))
  have hA1 : P.eval A = ∑ l ∈ Finset.range (d + 1),
      1 ^ l * ∑' es : Fin l → Link ℤ, P.coef l es (fun i => A (es i)) := by
    rw [← eval_smul, one_smul]
  rw [eval_smul, hA1, ← Finset.sum_sub_distrib]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [pow_zero, one_pow, sub_self, zero_add]
  have hNC : P.wnormNC 0 = ∑ l ∈ Finset.Ico 1 (d + 1), ∑' es : Fin l → Link ℤ,
      (‖P.coef l es‖₊ : ℝ≥0∞) := by
    unfold Poly.wnormNC; simp
  have hle : P.wnormNC 0 ≤ P.wnorm 0 := by
    rw [hNC]
    unfold Poly.wnorm
    simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    rw [Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (by omega))
  have hNCt : P.wnormNC 0 ≠ ⊤ := ne_top_of_le_ne_top hP hle
  have hterm : ∀ l ∈ Finset.Ico 1 (d + 1),
      (∑' es : Fin l → Link ℤ, (‖P.coef l es‖₊ : ℝ≥0∞)) ≠ ⊤ := fun l hl =>
    ne_top_of_le_ne_top hNCt (by
      rw [hNC]
      exact Finset.single_le_sum (f := fun l => ∑' es : Fin l → Link ℤ, (‖P.coef l es‖₊ : ℝ≥0∞))
        (fun _ _ => zero_le) hl)
  have hreal : (P.wnormNC 0).toReal = ∑ l ∈ Finset.Ico 1 (d + 1),
      ∑' es : Fin l → Link ℤ, ‖P.coef l es‖ := by
    rw [hNC, ENNReal.toReal_sum hterm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.coe_ne_top]
    rfl
  rw [hreal, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  obtain ⟨hl1, hl2⟩ := Finset.mem_Ico.1 hl
  rw [one_mul, ← sub_one_mul, abs_mul]
  have h0 : 0 ≤ ∑' es : Fin l → Link ℤ, ‖P.coef l es‖ := tsum_nonneg fun _ => ContinuousMultilinearMap.opNorm_nonneg _
  have hϱl : |ϱ ^ l - 1| ≤ ϱ ^ d - 1 := by
    rw [abs_of_nonneg (by linarith [one_le_pow₀ (n := l) hϱ])]
    linarith [pow_le_pow_right₀ hϱ (Nat.lt_succ_iff.1 hl2)]
  calc |ϱ ^ l - 1| * |∑' es : Fin l → Link ℤ, P.coef l es (fun i => A (es i))|
      ≤ (ϱ ^ d - 1) * ((∑' es : Fin l → Link ℤ, ‖P.coef l es‖) * M ^ l) :=
        mul_le_mul hϱl (abs_tsum_form_le hP l hA) (abs_nonneg _)
          (by linarith [one_le_pow₀ (n := l) hϱ, pow_le_pow_right₀ hϱ (Nat.lt_succ_iff.1 hl2)])
    _ ≤ (ϱ ^ d - 1) * ((∑' es : Fin l → Link ℤ, ‖P.coef l es‖) * (1 + M) ^ d) := by
        have : M ^ l ≤ (1 + M) ^ d := (pow_le_pow_left₀ hM (by linarith) l).trans
          (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 hl2))
        have hd : 0 ≤ ϱ ^ d - 1 := by linarith [one_le_pow₀ (n := d) hϱ]
        gcongr
    _ = (ϱ ^ d - 1) * (∑' es : Fin l → Link ℤ, ‖P.coef l es‖) * (1 + M) ^ d := by ring

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open YMFlow
variable {N d l : ℕ}

theorem sum_piFinset_eq {α : Type} [AddCommMonoid α] (X : Finset (Link ℤ))
    (F : (Fin l → Link ℤ) → α) :
    ∑ es ∈ Fintype.piFinset (fun _ : Fin l => X), F es = ∑ es : Fin l → X, F (fun i => (es i).1) := by
  classical
  symm
  have hinj : Function.Injective (fun es : Fin l → X => fun i => (es i).1) := fun a b hab =>
    funext fun i => Subtype.ext (congrFun hab i)
  rw [← Finset.sum_image (f := F) (s := Finset.univ) (g := fun es : Fin l → X => fun i => (es i).1)
    (fun a _ b _ hab => hinj hab)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext es
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · rintro ⟨a, rfl⟩ i
    exact (a i).2
  · intro h
    exact ⟨fun i => ⟨es i, h i⟩, rfl⟩

theorem tsum_pi_eq_PolyLocal {α : Type} [AddCommMonoid α] [TopologicalSpace α] [T2Space α] (X : Finset (Link ℤ))
    (F : (Fin l → Link ℤ) → α) (hF : ∀ es, (∃ i, es i ∉ X) → F es = 0) :
    ∑' es, F es = ∑ es : Fin l → X, F (fun i => (es i).1) := by
  rw [tsum_eq_sum (s := Fintype.piFinset (fun _ : Fin l => X)), sum_piFinset_eq]
  intro es hes
  apply hF
  by_contra hcon
  push Not at hcon
  exact hes (Fintype.mem_piFinset.2 hcon)

/-- `‖P‖°_ν ≤ 1` for forms which vanish off `X`, as a finite real sum. -/
theorem wnorm_real {ν : ℝ} (P : Poly N d) (X : Finset (Link ℤ)) (hP : P.wnorm ν ≤ 1)
    (hX : ∀ l es, (∃ i : Fin l, es i ∉ X) → P.coef l es = 0) :
    ∑ l ∈ Finset.range (d + 1), ∑ es : Fin l → X,
      Real.exp (ν * tupleRadius (fun i => (es i).1)) * ‖P.coef l (fun i => (es i).1)‖ ≤ 1 := by
  unfold Poly.wnorm at hP
  have h1 : ∀ l ∈ Finset.range (d + 1), ∑' es : Fin l → Link ℤ,
      ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ENNReal) =
      ∑ es : Fin l → X, ENNReal.ofReal (Real.exp (ν * tupleRadius (fun i => (es i).1))) *
        (‖P.coef l (fun i => (es i).1)‖₊ : ENNReal) := fun l _ =>
    YMFlow.Lib.Poly.tsum_pi_eq_PolyLocal X _ fun es hes => by
      have h0 : ‖P.coef l es‖ = 0 := by
        rw [hX l es hes]; exact ContinuousMultilinearMap.opNorm_zero
      have h1 : ‖P.coef l es‖₊ = 0 := NNReal.eq (h0.trans NNReal.coe_zero.symm)
      rw [h1, ENNReal.coe_zero, mul_zero]
  replace hP := le_trans (le_of_eq (Finset.sum_congr rfl fun l hl => (h1 l hl).symm)) hP
  have h2 : ∀ l, ∀ es : Fin l → X, ENNReal.ofReal (Real.exp (ν * tupleRadius (fun i => (es i).1))) *
        (‖P.coef l (fun i => (es i).1)‖₊ : ENNReal) =
      ENNReal.ofReal (Real.exp (ν * tupleRadius (fun i => (es i).1)) *
        ‖P.coef l (fun i => (es i).1)‖) := fun l es => by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact congrArg _ (ENNReal.ofReal_coe_nnreal (p := ‖P.coef l (fun i => (es i).1)‖₊)).symm
  have h3 : ∀ l : ℕ, ∑ es : Fin l → X, ENNReal.ofReal (Real.exp (ν * tupleRadius (fun i => (es i).1)) *
        ‖P.coef l (fun i => (es i).1)‖) = ENNReal.ofReal (∑ es : Fin l → X,
        Real.exp (ν * tupleRadius (fun i => (es i).1)) * ‖P.coef l (fun i => (es i).1)‖) := fun l =>
    (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun es : Fin l → X =>
      Real.exp (ν * tupleRadius (fun i => (es i).1)) * ‖P.coef l (fun i => (es i).1)‖)
      fun es _ => mul_nonneg (Real.exp_pos _).le (ContinuousMultilinearMap.opNorm_nonneg _)).symm
  have key : ∑ l ∈ Finset.range (d + 1), ENNReal.ofReal (∑ es : Fin l → X,
      Real.exp (ν * tupleRadius (fun i => (es i).1)) * ‖P.coef l (fun i => (es i).1)‖) ≤ 1 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) hP
    rw [← h3 l]
    exact Finset.sum_congr rfl fun es _ => (h2 l es).symm
  rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.range (d + 1)) (f := fun l => ∑ es : Fin l → X,
      Real.exp (ν * tupleRadius (fun i => (es i).1)) * ‖P.coef l (fun i => (es i).1)‖)
    fun l _ => Finset.sum_nonneg fun es _ =>
      mul_nonneg (Real.exp_pos _).le (ContinuousMultilinearMap.opNorm_nonneg _)] at key
  exact ENNReal.ofReal_le_one.1 key

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open YMFlow

/-- The tree of `ℤ⁴` is periodic modulo a multiple of `b` (note:1773). -/
theorem inTree_liftLink_projLink {b : ℕ} {L : ℕ+} (hb : b ∣ (L : ℕ)) (e : Link ℤ) :
    inTree b (liftLink (projLink L e)) ↔ inTree b e := by
  have h : ∀ (x : Pt ℤ) (k : Dir),
      (liftPt (proj L x) k) % (b : ℤ) = x k % (b : ℤ) := fun x k => YMFlow.Lib.Graphs.lift_proj_emod hb (x k)
  unfold inTree
  simp only [liftLink, projLink]
  rw [h e.1 e.2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun l hl => by rw [← h e.1 l]; exact h2 l hl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun l hl => by rw [h e.1 l]; exact h2 l hl⟩

/-- The distance of a coordinate of the torus from `0` is at most that of any integer lift. -/
theorem cabs_intCast_le {L : ℕ+} (x : ℤ) :
    CoordAbs.cabs (x : Torus L) ≤ CoordAbs.cabs x := by
  show (ZMod.valMinAbs (x : ZMod (L : ℕ))).natAbs ≤ x.natAbs
  have h1 := ZMod.natAbs_valMinAbs_le (x : ZMod (L : ℕ))
  by_cases h : x.natAbs * 2 < (L : ℕ)
  · have : (x : ZMod (L : ℕ)).valMinAbs = x := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨rfl, ?_⟩
      constructor <;> omega
    rw [this]
  · omega

theorem pdist_proj_zero_le {L : ℕ+} (x : Pt ℤ) : pdist (proj L x) 0 ≤ pdist x 0 := by
  unfold pdist
  refine Finset.sup_mono_fun fun i _ => ?_
  simpa [proj] using cabs_intCast_le (L := L) (x i)

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MvPolynomial

/-- `Σ_{monomials s} w(s) |coefficient of s|`, the shape of the sum in `IsLocalAt`. -/
def wsum {σ : Type} (w : (σ →₀ ℕ) → ℝ) (p : MvPolynomial σ ℝ) : ℝ :=
  ∑ s ∈ p.support, w s * |p.coeff s|

theorem wsum_eq_sum {σ : Type} (w : (σ →₀ ℕ) → ℝ) (p : MvPolynomial σ ℝ) {T : Finset (σ →₀ ℕ)}
    (hT : p.support ⊆ T) : wsum w p = ∑ s ∈ T, w s * |p.coeff s| := by
  refine Finset.sum_subset hT fun s _ hs => ?_
  simp [MvPolynomial.notMem_support_iff.1 hs]

theorem wsum_zero {σ : Type} (w : (σ →₀ ℕ) → ℝ) : wsum w (0 : MvPolynomial σ ℝ) = 0 := by
  simp [wsum]

theorem wsum_sum_le {ι σ : Type} {w : (σ →₀ ℕ) → ℝ} (hw : ∀ s, 0 ≤ w s) (J : Finset ι)
    (g : ι → MvPolynomial σ ℝ) : wsum w (∑ j ∈ J, g j) ≤ ∑ j ∈ J, wsum w (g j) := by
  classical
  set T : Finset (σ →₀ ℕ) := J.biUnion fun j => (g j).support with hTdef
  have hsub : (∑ j ∈ J, g j).support ⊆ T := MvPolynomial.support_sum
  have hj : ∀ j ∈ J, wsum w (g j) = ∑ s ∈ T, w s * |(g j).coeff s| := fun j hj =>
    wsum_eq_sum w _ fun s hs => Finset.mem_biUnion.2 ⟨j, hj, hs⟩
  calc wsum w (∑ j ∈ J, g j) = ∑ s ∈ T, w s * |(∑ j ∈ J, g j).coeff s| := wsum_eq_sum w _ hsub
    _ ≤ ∑ s ∈ T, ∑ j ∈ J, w s * |(g j).coeff s| := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [MvPolynomial.coeff_sum, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hw s)
    _ = ∑ j ∈ J, ∑ s ∈ T, w s * |(g j).coeff s| := Finset.sum_comm
    _ = ∑ j ∈ J, wsum w (g j) := Finset.sum_congr rfl fun j hj' => (hj j hj').symm

theorem wsum_smul_le {σ : Type} {w : (σ →₀ ℕ) → ℝ} (hw : ∀ s, 0 ≤ w s) (c : ℝ)
    (p : MvPolynomial σ ℝ) : wsum w (c • p) ≤ |c| * wsum w p := by
  classical
  unfold wsum
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg MvPolynomial.support_smul
    fun s _ _ => mul_nonneg (hw s) (abs_nonneg _)) (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [MvPolynomial.coeff_smul, smul_eq_mul, abs_mul]
  ring

theorem wsum_monomial_le {σ : Type} {w : (σ →₀ ℕ) → ℝ} (s : σ →₀ ℕ) (a : ℝ) :
    wsum w (monomial s a) ≤ w s * |a| := by
  classical
  unfold wsum
  by_cases ha : a = 0
  · simp [ha]
  · rw [MvPolynomial.support_monomial, if_neg ha, Finset.sum_singleton, MvPolynomial.coeff_monomial,
      if_pos rfl]

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory ProbabilityTheory MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- A polynomial whose partial derivatives all vanish is a constant. -/
theorem eq_C_of_pderiv_eq_zero (p : MvPolynomial σ ℝ) (h : ∀ a, pderiv a p = 0) :
    p = C (coeff 0 p) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [coeff_C, if_neg (Ne.symm hm)]
    obtain ⟨a, ha⟩ : ∃ a, m a ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hm (Finsupp.ext hc)
    have hsplit : m = (m - Finsupp.single a 1) + Finsupp.single a 1 := by
      ext b
      by_cases hb : b = a
      · subst hb; simp; omega
      · simp [Ne.symm hb]
    have h1 := coeff_pderiv (i := a) p (m - Finsupp.single a 1)
    rw [h a, coeff_zero, ← hsplit] at h1
    have h2 : (((m - Finsupp.single a 1 : σ →₀ ℕ) a : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact (mul_eq_zero.1 h1.symm).resolve_right h2

/-- Two polynomials with the same partial derivatives differ by a constant. -/
theorem eval_sub_eq_of_pderiv_eq {p q : MvPolynomial σ ℝ} (h : ∀ a, pderiv a p = pderiv a q)
    (V W : σ → ℝ) : eval V p - eval W p = eval V q - eval W q := by
  have hc := eq_C_of_pderiv_eq_zero (p - q) fun a => by rw [map_sub, h a, sub_self]
  have hV := congrArg (eval V) hc
  have hW := congrArg (eval W) hc
  simp only [map_sub, eval_C] at hV hW
  linarith

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open YMFlow MvPolynomial
variable {N d l : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- The coefficients of a multilinear form on the basis vectors: `Σ_a |F(t_{a_1},…,t_{a_l})| ≤
dim^l ‖F‖`. -/
theorem sum_abs_basis_le (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    ∑ as : Fin l → LieIdx N, |F (fun i => lieBasis N (as i))| ≤
      (Module.finrank ℝ (Lie N) : ℝ) ^ l * ‖F‖ := by
  have h1 : ∀ as : Fin l → LieIdx N, |F (fun i => lieBasis N (as i))| ≤ ‖F‖ := fun as => by
    have := F.le_opNorm (fun i => lieBasis N (as i))
    simpa [(lieBasis N).norm_eq_one] using this
  refine (Finset.sum_le_sum fun as _ => h1 as).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
  simp

theorem eval_fineVar (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT b e → A e = 0) (e : Link ℤ) (a : LieIdx N) :
    MvPolynomial.eval (LocalVar.val A B) (fineVar b Lc Lf e a : MvPolynomial (LocalVar b Lc Lf N) ℝ) =
      inner ℝ (lieBasis N a) (A (projLink Lf e)) := by
  unfold fineVar
  split_ifs with h
  · simp [hA _ h]
  · simp [LocalVar.val]

/-- The value of the local polynomial at fine fields which vanish on the tree. -/
theorem localEval_toLocal (P : Poly N d) (X : Finset (Link ℤ)) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT b e → A e = 0) :
    localEval (P.toLocal b Lc Lf X) A B = ∑ l ∈ Finset.range (d + 1), ∑ es : Fin l → X,
      ∑ as : Fin l → LieIdx N, P.coef l (fun i => (es i).1) (fun i => lieBasis N (as i)) *
        ∏ i, inner ℝ (lieBasis N (as i)) (A (projLink Lf (es i).1)) := by
  simp only [localEval, Poly.toLocal, map_sum, map_mul, eval_C, map_prod, eval_fineVar A B hA]

theorem eval_periodic (P : Poly N d) (X : Finset (Link ℤ))
    (hX : ∀ l es, (∃ i : Fin l, es i ∉ X) → P.coef l es = 0) (A : Field (Torus Lf) (Lie N)) :
    P.eval (periodic Lf A) = ∑ l ∈ Finset.range (d + 1), ∑ es : Fin l → X,
      P.coef l (fun i => (es i).1) (fun i => A (projLink Lf (es i).1)) := by
  unfold Poly.eval
  refine Finset.sum_congr rfl fun l _ => ?_
  exact YMFlow.Lib.Poly.tsum_pi_eq_PolyLocal X _ fun es hes => by rw [hX l es hes]; rfl

theorem localEval_eq (P : Poly N d) (X : Finset (Link ℤ))
    (hX : ∀ l es, (∃ i : Fin l, es i ∉ X) → P.coef l es = 0) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT b e → A e = 0) :
    localEval (P.toLocal b Lc Lf X) A B = P.eval (periodic Lf A) := by
  rw [localEval_toLocal P X A B hA, eval_periodic P X hX]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun es _ => ?_
  rw [YMFlow.Lib.Gaussian.form_expand (P.coef l _) (fun i => A (projLink Lf (es i).1))]
  exact Finset.sum_congr rfl fun as _ => by rw [mul_comm]

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open YMFlow MvPolynomial
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+} {l : ℕ} {ν : ℝ}

/-- The weight `exp(ν r)` of a monomial, `r` its largest distance from `b𝒴 = {0}` (Definition 6.12). -/
noncomputable def weight (ν : ℝ) (h : (Lf : ℕ) = b * Lc) (s : LocalVar b Lc Lf N →₀ ℕ) : ℝ :=
  Real.exp (ν * ((s.support.sup fun v => LocalVar.dist h {0} v : ℕ) : ℝ))

theorem weight_nonneg (ν : ℝ) (h : (Lf : ℕ) = b * Lc) (s : LocalVar b Lc Lf N →₀ ℕ) :
    0 ≤ weight ν h s := (Real.exp_pos _).le

theorem dist_inl (h : (Lf : ℕ) = b * Lc) (p : FreeT b Lf × LieIdx N) :
    LocalVar.dist h {0} (Sum.inl p : LocalVar b Lc Lf N) = pdist p.1.1.1 0 := by
  simp only [LocalVar.dist, YMFlow.Lib.Graphs.coarsePt_zero h, Finset.image_singleton, Finset.min_singleton]
  rfl

/-- The product of the coordinate variables of a tuple of links outside the tree, as a monomial. -/
theorem prod_fineVar_of_free (es : Fin l → Link ℤ) (as : Fin l → LieIdx N)
    (hall : ∀ i, ¬ inTreeT b (projLink Lf (es i))) :
    (∏ i, fineVar b Lc Lf (es i) (as i) : MvPolynomial (LocalVar b Lc Lf N) ℝ) =
      monomial (∑ i, Finsupp.single (Sum.inl (⟨projLink Lf (es i), hall i⟩, as i) :
        LocalVar b Lc Lf N) 1) 1 := by
  rw [MvPolynomial.monomial_sum_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [fineVar, hall i, MvPolynomial.X, MvPolynomial.monomial]

theorem weight_le (hν : 0 ≤ ν) (h : (Lf : ℕ) = b * Lc) (es : Fin l → Link ℤ)
    (as : Fin l → LieIdx N) (hall : ∀ i, ¬ inTreeT b (projLink Lf (es i))) :
    weight ν h (∑ i, Finsupp.single (Sum.inl (⟨projLink Lf (es i), hall i⟩, as i) :
        LocalVar b Lc Lf N) 1) ≤ Real.exp (ν * tupleRadius es) := by
  unfold weight
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hν)
  refine Nat.cast_le.2 (Finset.sup_le fun u hu => ?_)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, u = Sum.inl (⟨projLink Lf (es i), hall i⟩, as i) := by
    by_contra hcon
    push Not at hcon
    have : (∑ i, Finsupp.single (Sum.inl (⟨projLink Lf (es i), hall i⟩, as i) :
        LocalVar b Lc Lf N) 1) u = 0 := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun i hi => Finsupp.single_eq_of_ne (hcon i hi)
    exact (Finsupp.mem_support_iff.1 hu) this
  subst hi
  rw [dist_inl]
  exact (pdist_proj_zero_le _).trans (Finset.le_sup (f := fun i => pdist (es i).1 0) (Finset.mem_univ i))

theorem wsum_term_le (hν : 0 ≤ ν) (h : (Lf : ℕ) = b * Lc) (es : Fin l → Link ℤ)
    (as : Fin l → LieIdx N) (a : ℝ) :
    wsum (weight ν h) (C a * ∏ i, fineVar b Lc Lf (es i) (as i) :
      MvPolynomial (LocalVar b Lc Lf N) ℝ) ≤ Real.exp (ν * tupleRadius es) * |a| := by
  by_cases hall : ∀ i, ¬ inTreeT b (projLink Lf (es i))
  · rw [prod_fineVar_of_free es as hall, MvPolynomial.C_mul_monomial, mul_one]
    exact (wsum_monomial_le _ _).trans
      (mul_le_mul_of_nonneg_right (weight_le hν h es as hall) (abs_nonneg _))
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [fineVar, hi]), mul_zero]
    rw [wsum_zero]
    exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

theorem totalDegree_fineVar_le (e : Link ℤ) (a : LieIdx N) :
    (fineVar b Lc Lf e a : MvPolynomial (LocalVar b Lc Lf N) ℝ).totalDegree ≤ 1 := by
  unfold fineVar
  split_ifs
  · simp
  · simp

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open scoped ENNReal
open YMFlow

theorem interp_real {x s0 S0 r ν θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hxs : x ≤ s0) (hxS : Real.exp (ν * r) * x ≤ S0) :
    Real.exp ((ν * θ / 2) * r) * x ≤
      s0 ^ (1 - θ) * S0 ^ θ * Real.exp (-((ν * θ / 2) * r)) := by
  have hs0 : 0 ≤ s0 := hx.trans hxs
  set y : ℝ := Real.exp (ν * r) * x with hy
  have hy0 : 0 ≤ y := by positivity
  have hxy : x = y * Real.exp (-(ν * r)) := by
    rw [hy, mul_assoc, mul_comm x, ← mul_assoc, ← Real.exp_add]
    simp
  have h1 : x ^ θ = y ^ θ * Real.exp (-(ν * r) * θ) := by
    conv_lhs => rw [hxy]
    rw [Real.mul_rpow hy0 (Real.exp_pos _).le, ← Real.exp_mul]
  have h2 : y ^ θ ≤ S0 ^ θ := Real.rpow_le_rpow hy0 hxS hθ0.le
  have h3 : x ^ (1 - θ) ≤ s0 ^ (1 - θ) := Real.rpow_le_rpow hx hxs (by linarith)
  have h4 : x = x ^ (1 - θ) * x ^ θ := by
    rw [← Real.rpow_add' hx (by linarith)]
    simp
  have h5 : x ≤ s0 ^ (1 - θ) * (S0 ^ θ * Real.exp (-(ν * r) * θ)) := by
    calc x = x ^ (1 - θ) * x ^ θ := h4
      _ ≤ s0 ^ (1 - θ) * (S0 ^ θ * Real.exp (-(ν * r) * θ)) := by
        rw [h1]
        exact mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
          (by positivity) (by positivity)
  calc Real.exp ((ν * θ / 2) * r) * x
      ≤ Real.exp ((ν * θ / 2) * r) * (s0 ^ (1 - θ) * (S0 ^ θ * Real.exp (-(ν * r) * θ))) :=
        mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    _ = s0 ^ (1 - θ) * S0 ^ θ * (Real.exp ((ν * θ / 2) * r) * Real.exp (-(ν * r) * θ)) := by ring
    _ = s0 ^ (1 - θ) * S0 ^ θ * Real.exp (-((ν * θ / 2) * r)) := by
        rw [← Real.exp_add]
        congr 2
        ring

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open scoped Topology
open Filter

/-- The constants of the interpolation. -/
def cL (M : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, δ => (8 / δ + |M| * δ / 2 + 1) * cL M n (δ / 2)

theorem cL_nonneg (M : ℝ) : ∀ n, ∀ δ : ℝ, 0 < δ → 0 ≤ cL M n δ
  | 0, _, _ => zero_le_one
  | n + 1, δ, hδ => by
    have := cL_nonneg M n (δ / 2) (half_pos hδ)
    unfold cL; positivity

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open Finset PowerSeries
variable {S : Type*} [CommRing S] [Algebra ℝ S]

/-- The series `Σ_{i≥1} y_i s^i`. -/
def ySer (y : ℕ → S) : PowerSeries S := PowerSeries.mk fun i => if i = 0 then 0 else y i

/-- The truncated exponential `Σ_{v ≤ K} (-Y)^v / v!`. -/
def eSer (y : ℕ → S) (K : ℕ) : PowerSeries S :=
  ∑ v ∈ range (K + 1), ((-1 : ℝ) ^ v / v.factorial) • ySer y ^ v

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open YMFlow MvPolynomial
variable {N d : ℕ} {b : ℕ} {Lc Lf : ℕ+} {ν : ℝ}

/-- The sum of `IsLocalAt` for `Poly.toLocal`, before the scalar and the norm of `P` (note:1775). -/
theorem wsum_toLocal_le (hν : 0 ≤ ν) (h : (Lf : ℕ) = b * Lc) (P : Poly N d) (X : Finset (Link ℤ)) :
    wsum (weight ν h) (P.toLocal b Lc Lf X) ≤ ∑ l ∈ Finset.range (d + 1), ∑ es : Fin l → X,
      Real.exp (ν * tupleRadius (fun i => (es i).1)) *
        ((Module.finrank ℝ (Lie N) : ℝ) ^ l * ‖P.coef l (fun i => (es i).1)‖) := by
  have hw := weight_nonneg (N := N) (b := b) (Lc := Lc) (Lf := Lf) ν h
  unfold Poly.toLocal
  refine (wsum_sum_le hw _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  refine (wsum_sum_le hw _ _).trans (Finset.sum_le_sum fun es _ => ?_)
  refine (wsum_sum_le hw _ _).trans ?_
  calc _ ≤ ∑ as : Fin l → LieIdx N, Real.exp (ν * tupleRadius (fun i => (es i).1)) *
        |P.coef l (fun i => (es i).1) (fun i => lieBasis N (as i))| :=
        Finset.sum_le_sum fun as _ => wsum_term_le hν h _ _ _
    _ = Real.exp (ν * tupleRadius (fun i => (es i).1)) *
        ∑ as : Fin l → LieIdx N, |P.coef l (fun i => (es i).1) (fun i => lieBasis N (as i))| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_abs_basis_le _) (Real.exp_pos _).le

theorem totalDegree_toLocal_le (P : Poly N d) (X : Finset (Link ℤ)) :
    (P.toLocal b Lc Lf X).totalDegree ≤ d := by
  unfold Poly.toLocal
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l hl => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun es _ => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun as _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin l, 1 := Finset.sum_le_sum fun i _ => totalDegree_fineVar_le _ _
    _ = l := by simp
    _ ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open scoped ENNReal
open MeasureTheory YMFlow
variable {N : ℕ}

theorem growsPoly_of_bound {A : Field ℤ (Lie N)} {M : ℝ} (h : ∀ e, ‖A e‖ ≤ M) : GrowsPoly A :=
  ⟨M, 0, fun e => by rw [pow_zero, mul_one]; exact h e⟩

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open YMFlow

theorem curl_grad' (φ : Pt ℤ → ℝ) (q : Plaq ℤ) : curl (grad φ) q = 0 := by
  unfold curl grad Link.tgt
  simp only
  rw [add_right_comm q.1 (unit q.2.1.1) (unit q.2.1.2)]
  ring

theorem memℓ2_finsupp (A : Link ℤ →₀ ℝ) : Memℓ2 ⇑A := by
  unfold Memℓ2
  exact summable_of_ne_finset_zero (s := A.support) fun e he => by
    rw [Finsupp.notMem_support_iff.1 he]; ring

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open scoped Topology
open Filter

/-- One step: `‖f‖ ≤ B e^{-a}` and `‖D²f‖ ≤ B M` on a ball of radius `δ` give `‖Df‖ ≤ B C e^{-a/2}` on half of it. -/
theorem landau {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {δ M a B : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hB : 0 ≤ B) {x₀ : E}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Metric.ball x₀ δ))
    (h0 : ∀ x ∈ Metric.ball x₀ δ, ‖f x‖ ≤ B * Real.exp (-a))
    (h2 : ∀ x ∈ Metric.ball x₀ δ, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B * |M|) :
    ∀ x ∈ Metric.ball x₀ (δ / 2), ‖fderiv ℝ f x‖ ≤ B * (8 / δ + |M| * δ / 2) * Real.exp (-(a / 2)) := by
  intro x hx
  set q := Real.exp (-(a / 2))
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hqq : Real.exp (-a) = q * q := by rw [← Real.exp_add]; congr 1; ring
  set η := δ / 2 * q
  have hη : 0 < η := by positivity
  have hηδ : η ≤ δ / 2 := mul_le_of_le_one_right (by positivity) hq1
  have hsub : Metric.ball x (δ / 2) ⊆ Metric.ball x₀ δ :=
    (Metric.ball_subset_ball' (by rw [Metric.mem_ball] at hx; linarith))
  have hxm : x ∈ Metric.ball x₀ δ := Metric.ball_subset_ball (by linarith) hx
  have hK : 0 ≤ B * (8 / δ + |M| * δ / 2) * q := mul_nonneg (mul_nonneg hB (by positivity)) hq.le
  refine ContinuousLinearMap.opNorm_le_of_shell' hη (c := (1 / 2 : ℝ)) hK (by norm_num) fun v hv1 hv2 => ?_
  have hv : x + v ∈ Metric.ball x (δ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv2.trans_le hηδ
  have h3 := YMFlow.Lib.Resolvent.taylor1_bound (x := x) (δ := δ / 2) (M := B * |M|) (fun z hz => (hf.contDiffAt
    (Metric.isOpen_ball.mem_nhds (hsub hz))).of_le (WithTop.coe_le_coe.2 le_top)) (fun z hz => h2 z (hsub hz)) hv
  rw [add_sub_cancel_left] at h3
  have h4 := h0 x hxm
  have h5 := h0 (x + v) (hsub hv)
  rw [hqq] at h4 h5
  have h6 : ‖fderiv ℝ f x v‖ ≤ B * (q * q) + B * (q * q) + B * |M| * ‖v‖ ^ 2 := by
    calc ‖fderiv ℝ f x v‖ = ‖f (x + v) - f x - (f (x + v) - f x - fderiv ℝ f x v)‖ := by congr 1; abel
      _ ≤ ‖f (x + v)‖ + ‖f x‖ + ‖f (x + v) - f x - fderiv ℝ f x v‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by linarith
  have h7 : η / 2 ≤ ‖v‖ := by
    have : η * ‖(1 / 2 : ℝ)‖ ≤ ‖v‖ := hv1
    rw [Real.norm_of_nonneg (by norm_num)] at this; linarith
  have h8 : B * |M| * ‖v‖ ^ 2 ≤ B * |M| * (δ / 2 * q) * ‖v‖ := by
    rw [sq, ← mul_assoc]
    gcongr
  have h9 : B * (q * q) + B * (q * q) ≤ B * (8 / δ) * q * ‖v‖ := by
    calc B * (q * q) + B * (q * q) = B * (8 / δ) * q * (δ / 2 * q / 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  calc ‖fderiv ℝ f x v‖ ≤ B * (8 / δ) * q * ‖v‖ + B * |M| * (δ / 2 * q) * ‖v‖ := h6.trans (add_le_add h9 h8)
    _ = _ := by ring

/-- The interpolation: a bound `B e^{-a}` for `f` and bounds `B M` for the derivatives of the orders `≤ n + 1` on a ball
give `B C e^{-a / 2^n}` for the derivative of order `n` in the centre. -/
theorem interp_CritCoeff {M : ℝ} : ∀ (n : ℕ) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {δ a B : ℝ}, 0 < δ → 0 ≤ a → 0 ≤ B → ∀ {x₀ : E},
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Metric.ball x₀ δ) →
    (∀ x ∈ Metric.ball x₀ δ, ‖f x‖ ≤ B * Real.exp (-a)) →
    (∀ k ≤ n + 1, ∀ x ∈ Metric.ball x₀ δ, ‖iteratedFDeriv ℝ k f x‖ ≤ B * |M|) →
    ‖iteratedFDeriv ℝ n f x₀‖ ≤ B * cL M n δ * Real.exp (-(a / 2 ^ n)) := by
  intro n
  induction n with
  | zero =>
    intro E F _ _ _ _ f δ a B hδ ha hB x₀ hf h0 hk
    rw [norm_iteratedFDeriv_zero, cL, mul_one, pow_zero, div_one]
    exact h0 x₀ (Metric.mem_ball_self hδ)
  | succ n ih =>
    intro E F _ _ _ _ f δ a B hδ ha hB x₀ hf h0 hk
    have h1 := landau (M := M) hδ ha hB hf h0 (hk 2 (by omega))
    have hsub : Metric.ball x₀ (δ / 2) ⊆ Metric.ball x₀ δ := Metric.ball_subset_ball (by linarith)
    set c := 8 / δ + |M| * δ / 2 + 1 with hc
    have hp : 0 ≤ 8 / δ + |M| * δ / 2 := by positivity
    have hBc : B ≤ B * c := le_mul_of_one_le_right hB (by linarith)
    rw [← norm_iteratedFDeriv_fderiv]
    have h3 := ih (f := fderiv ℝ f) (a := a / 2) (B := B * c) (half_pos hδ) (by linarith) (hB.trans hBc) (x₀ := x₀)
      ((hf.fderiv_of_isOpen Metric.isOpen_ball (by rw [← WithTop.coe_one, ← WithTop.coe_add, top_add])).mono hsub)
      (fun x hx => (h1 x hx).trans (by gcongr; linarith))
      (fun k hk' x hx => by
        rw [norm_iteratedFDeriv_fderiv]
        exact (hk (k + 1) (by omega) x (hsub hx)).trans (by gcongr))
    refine h3.trans (le_of_eq ?_)
    rw [cL, pow_succ', div_div, mul_assoc B c]

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open YMFlow MvPolynomial
variable {N d : ℕ} {b : ℕ} {Lc Lf : ℕ+} {ν : ℝ}

/-- The numerical bound `(N²-1)^{-d} (dim 𝔰𝔲(N))^l ≤ 1` for `l ≤ d` (note:1775, "there are
`(N²-1)^l ≤ (N²-1)^d` choices"). -/
theorem scale_bound (N d l : ℕ) (hl : l ≤ d) :
    |((((N : ℝ) ^ 2 - 1) ^ d)⁻¹)| * (Module.finrank ℝ (Lie N) : ℝ) ^ l ≤ 1 := by
  rw [YMFlow.Lib.SUChart.finrank_lie]
  rcases N with _ | _ | N
  · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    norm_num
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp
    · simp [zero_pow hl0.ne']
  · rcases Nat.eq_zero_or_pos d with rfl | hd0
    · have : l = 0 := by omega
      subst this; simp
    · simp [zero_pow hd0.ne']
  · have hq : (((N + 2 : ℕ) ^ 2 - 1 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
      simp
    rw [hq]
    have h3 : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
      nlinarith
    set q : ℝ := ((N + 2 : ℕ) : ℝ) ^ 2 - 1
    have hq0 : 0 < q := by linarith
    rw [abs_of_pos (inv_pos.2 (pow_pos hq0 d)), inv_mul_le_iff₀ (pow_pos hq0 d), mul_one]
    exact pow_le_pow_right₀ h3 hl

theorem isLocalAt_bound (hν : 0 ≤ ν) (h : (Lf : ℕ) = b * Lc) (P : Poly N d) (X : Finset (Link ℤ))
    (hP : P.wnorm ν ≤ 1) (hX : ∀ l es, (∃ i : Fin l, es i ∉ X) → P.coef l es = 0) :
    wsum (weight ν h) ((((N : ℝ) ^ 2 - 1) ^ d)⁻¹ • P.toLocal b Lc Lf X) ≤ 1 := by
  refine (wsum_smul_le (weight_nonneg ν h) _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (wsum_toLocal_le hν h P X) (abs_nonneg _)).trans ?_
  refine le_trans ?_ (wnorm_real P X hP hX)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun es _ => ?_
  have h1 := scale_bound N d l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
  have h2 : 0 ≤ Real.exp (ν * tupleRadius (fun i => (es i).1)) *
      ‖P.coef l (fun i => (es i).1)‖ :=
    mul_nonneg (Real.exp_pos _).le (ContinuousMultilinearMap.opNorm_nonneg _)
  calc _ = (|((((N : ℝ) ^ 2 - 1) ^ d)⁻¹)| * (Module.finrank ℝ (Lie N) : ℝ) ^ l) *
        (Real.exp (ν * tupleRadius (fun i => (es i).1)) * ‖P.coef l (fun i => (es i).1)‖) := by ring
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 h2
    _ = _ := one_mul _

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open scoped ENNReal
open YMFlow

theorem onorm_interp {N l : ℕ} (G : Form N l) {ν θ s0 S0 : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hS0 : 0 ≤ S0) (hG : ∀ fs, ‖G fs‖ ≤ s0) (hGo : G.onorm ν ≤ ENNReal.ofReal S0) :
    G.onorm (ν * θ / 2) ≤ ENNReal.ofReal (s0 ^ (1 - θ) * S0 ^ θ) *
      ∑' fs : Fin l → Link ℤ,
        ENNReal.ofReal (Real.exp (-((ν * θ / 2) * (tupleRadius fs : ℝ)))) := by
  unfold Form.onorm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun fs => ?_
  have hterm : ENNReal.ofReal (Real.exp (ν * (tupleRadius fs : ℝ))) * (‖G fs‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal S0 := by
    refine le_trans ?_ hGo
    exact ENNReal.le_tsum (f := fun es : Fin l → Link ℤ =>
      ENNReal.ofReal (Real.exp (ν * (tupleRadius es : ℝ))) * (‖G es‖₊ : ℝ≥0∞)) fs
  have hS : Real.exp (ν * (tupleRadius fs : ℝ)) * ‖G fs‖ ≤ S0 := by
    rw [← YMFlow.Lib.Series.coe_nnnorm_real' (G fs), ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hterm
    exact (ENNReal.ofReal_le_ofReal_iff hS0).1 hterm
  rw [← YMFlow.Lib.Series.coe_nnnorm_real' (G fs), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by
    have : 0 ≤ s0 := (by positivity : 0 ≤ ‖G fs‖).trans (hG fs)
    positivity)]
  exact ENNReal.ofReal_le_ofReal (interp_real (by positivity) hθ0 hθ1 (hG fs) hS)

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open Finset PowerSeries
variable {S : Type*} [CommRing S] [Algebra ℝ S]

/-- The coefficient of `s^k` of `exp(-Σ_{i≥1} y_i s^i)`. -/
def ek (y : ℕ → S) (k : ℕ) : S :=
  ∑ v ∈ range (k + 1), ((-1 : ℝ) ^ v / v.factorial) • YMFlow.Lib.Series.sumCompR v k fun js => ∏ i, y (js i)

theorem coeff_eSer (y : ℕ → S) {k K : ℕ} (h : k ≤ K) : coeff k (eSer y K) = ek y k := by
  have h0 : constantCoeff (ySer y) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ySer, coeff_mk, if_pos rfl]
  unfold eSer ek
  rw [map_sum]
  have e : ∀ v, coeff k (((-1 : ℝ) ^ v / v.factorial) • ySer y ^ v) =
      ((-1 : ℝ) ^ v / v.factorial) • YMFlow.Lib.Series.sumCompR v k fun js => ∏ i, y (js i) := fun v => by
    rw [PowerSeries.coeff_smul, YMFlow.Lib.Series.coeff_pow_eq _ h0]
    congr 1
    refine YMFlow.Lib.Series.sumCompR_congr fun js h1 _ => Finset.prod_congr rfl fun i _ => ?_
    rw [ySer, coeff_mk, if_neg (by have := h1 i; omega)]
  simp only [e]
  symm
  refine Finset.sum_subset (range_subset_range.2 (by omega)) fun v hv hv' => ?_
  rw [YMFlow.Lib.Series.sumCompR_eq_zero (by simp only [mem_range] at hv hv'; omega), smul_zero]

theorem liftS_eSer (D : Derivation ℝ S S) (y : ℕ → S) (K : ℕ) :
    YMFlow.Lib.Series.liftS D (eSer y (K + 1)) = -(YMFlow.Lib.Series.liftS D (ySer y) * eSer y K) := by
  unfold eSer
  rw [map_sum, Finset.sum_range_succ', Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp only [Derivation.map_smul, Derivation.leibniz_pow, pow_zero, Derivation.map_one_eq_zero, smul_zero,
    add_zero]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_eq_mul, mul_smul_comm, ← neg_smul, add_tsub_cancel_right,
    mul_comm (YMFlow.Lib.Series.liftS D (ySer y))]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem derivation_ek (D : Derivation ℝ S S) (y : ℕ → S) (k : ℕ) :
    D (ek y k) = -∑ i ∈ range k, D (y (i + 1)) * ek y (k - (i + 1)) := by
  rw [← coeff_eSer y (Nat.le_succ k), ← YMFlow.Lib.Series.coeff_liftS, liftS_eSer, map_neg, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (YMFlow.Lib.Series.liftS D (ySer y)) * coeff b (eSer y k)),
    Finset.sum_range_succ']
  simp only [YMFlow.Lib.Series.coeff_liftS, ySer, coeff_mk, if_pos, map_zero, zero_mul, add_zero, Nat.add_one_ne_zero, if_false]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_eSer y (Nat.sub_le _ _)]

end YMFlow.Lib.Poly
