module

public import YMFlow.M2.Proofs.ScalingAll.KSym
public import YMFlow.M2.Proofs.ScalingAll.Cov
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus10

/-!
# Row and column bounds for `J_{m,j}`, for the forms of the class, and for `J^*k`
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

theorem rowB_of_ennreal {A : Kern} {W : ℝ≥0∞} (hW : W ≠ ⊤)
    (h : ∀ e, ∑' f, ENNReal.ofReal |A e f| ≤ W) : Lib.Torus.RowB A W.toReal := by
  intro e
  have hs : Summable fun f => |A e f| :=
    summable_of_tsum_ofReal_ne_top _ (fun _ => abs_nonneg _) (ne_top_of_le_ne_top hW (h e))
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal hW, ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hs]
  exact h e

theorem colB_of_ennreal {A : Kern} {W : ℝ≥0∞} (hW : W ≠ ⊤)
    (h : ∀ f, ∑' e, ENNReal.ofReal |A e f| ≤ W) : Lib.Series.ColB A W.toReal :=
  rowB_of_ennreal (A := A.transpose) hW h

theorem ofReal_abs_le_of {x y : ℝ} (h : |x| ≤ y) : ENNReal.ofReal |x| ≤ ENNReal.ofReal y :=
  ENNReal.ofReal_le_ofReal h

/-- The row bound of `J_{m,j}`. -/
def jRow (c C : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (C ^ j) * (ENNReal.ofReal (Real.exp c) * (4 * Texp c))

/-- The column bound of `J_{m,j}`. -/
def jCol (b : ℕ) (c C : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (C ^ j) * (ENNReal.ofReal (Real.exp c) * (4 * (((b ^ j : ℕ) : ℝ≥0∞) ^ 4 * Texp c)))

theorem jRow_ne_top {c : ℝ} (hc : 0 < c) (C : ℝ) (j : ℕ) : jRow c C j ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) (Texp_ne_top hc)))

theorem jCol_ne_top (b : ℕ) {c : ℝ} (hc : 0 < c) (C : ℝ) (j : ℕ) : jCol b c C j ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by simp) (Texp_ne_top hc))))

theorem body_rowB {p : BlockParams} (hb : 1 ≤ p.b) {c C : ℝ} (hc : 0 < c) {Km Kmj J : Kern} {j : ℕ}
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) : Lib.Torus.RowB J (jRow c C j).toReal := by
  refine rowB_of_ennreal (jRow_ne_top hc C j) fun e => ?_
  calc ∑' f, ENNReal.ofReal |J e f|
      ≤ ∑' f, ENNReal.ofReal (C ^ j) * ENNReal.ofReal (Real.exp (-(c * rho (p.b ^ j) e f))) :=
        ENNReal.tsum_le_tsum fun f => by
          rw [← ENNReal.ofReal_mul (by
            have := (abs_nonneg _).trans (jm_decay hB e f)
            exact nonneg_of_mul_nonneg_left this (Real.exp_pos _))]
          exact ofReal_abs_le_of (jm_decay hB e f)
    _ = ENNReal.ofReal (C ^ j) * ∑' f, ENNReal.ofReal (Real.exp (-(c * rho (p.b ^ j) e f))) :=
        ENNReal.tsum_mul_left
    _ ≤ jRow c C j := mul_le_mul_right
        (row_sum_le (p.b ^ j) (Nat.one_le_pow _ _ hb) hc.le e) _

theorem body_colB {p : BlockParams} (hb : 1 ≤ p.b) {c C : ℝ} (hc : 0 < c) {Km Kmj J : Kern} {j : ℕ}
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) : Lib.Series.ColB J (jCol p.b c C j).toReal := by
  refine colB_of_ennreal (jCol_ne_top p.b hc C j) fun f => ?_
  calc ∑' e, ENNReal.ofReal |J e f|
      ≤ ∑' e, ENNReal.ofReal (C ^ j) * ENNReal.ofReal (Real.exp (-(c * rho (p.b ^ j) e f))) :=
        ENNReal.tsum_le_tsum fun e => by
          rw [← ENNReal.ofReal_mul (by
            have := (abs_nonneg _).trans (jm_decay hB e f)
            exact nonneg_of_mul_nonneg_left this (Real.exp_pos _))]
          exact ofReal_abs_le_of (jm_decay hB e f)
    _ = ENNReal.ofReal (C ^ j) * ∑' e, ENNReal.ofReal (Real.exp (-(c * rho (p.b ^ j) e f))) :=
        ENNReal.tsum_mul_left
    _ ≤ jCol p.b c C j := mul_le_mul_right
        (col_sum_le (p.b ^ j) (Nat.one_le_pow _ _ hb) hc.le f) _

/-- The rows of a kernel with a finite weighted norm at a rate `ν ≥ 0`. -/
theorem wnorm_rowB {K : Kern} {ν : ℝ} (hν : 0 ≤ ν) (hK : K.wnorm ν ≠ ⊤) : Lib.Torus.RowB K (K.wnorm ν).toReal := by
  refine rowB_of_ennreal hK fun e => ?_
  refine le_trans ?_ (le_trans (le_max_left _ _) (le_iSup (fun e : Link ℤ => max
    (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞))
    (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖K e' e‖₊ : ℝ≥0∞))) e))
  refine ENNReal.tsum_le_tsum fun e' => ?_
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (ν * ldist e e')) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  calc ENNReal.ofReal |K e e'| = 1 * (‖K e e'‖₊ : ℝ≥0∞) := by
        rw [one_mul, ← Real.norm_eq_abs]; exact ENNReal.ofReal_coe_nnreal (p := ‖K e e'‖₊)
    _ ≤ _ := mul_le_mul_left h1 _

theorem wnorm_colB {K : Kern} {ν : ℝ} (hν : 0 ≤ ν) (hK : K.wnorm ν ≠ ⊤) : Lib.Series.ColB K (K.wnorm ν).toReal := by
  refine colB_of_ennreal hK fun f => ?_
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_iSup (fun e : Link ℤ => max
    (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞))
    (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖K e' e‖₊ : ℝ≥0∞))) f))
  refine ENNReal.tsum_le_tsum fun e => ?_
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (ν * ldist e f)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  calc ENNReal.ofReal |K e f| = 1 * (‖K e f‖₊ : ℝ≥0∞) := by
        rw [one_mul, ← Real.norm_eq_abs]; exact ENNReal.ofReal_coe_nnreal (p := ‖K e f‖₊)
    _ ≤ _ := mul_le_mul_left h1 _

/-- Rows and columns of `J^*k`. -/
theorem pk_rowB {J k : Kern} {a a' r : ℝ} (hJ : Lib.Torus.RowB J a) (hJ' : Lib.Series.ColB J a') (hk : Lib.Torus.RowB k r) :
    Lib.Torus.RowB (pk J k) (a' * (r * a)) := by
  rw [pk_eq_comp]
  exact Lib.Torus.RowB.comp ((Lib.Torus.colB_iff_rowB _ _).1 hJ') (hk.comp hJ)

theorem pk_colB {J k : Kern} {a a' r : ℝ} (hJ : Lib.Torus.RowB J a) (hJ' : Lib.Series.ColB J a') (hk : Lib.Series.ColB k r) :
    Lib.Series.ColB (pk J k) ((a' * r) * a) := by
  rw [pk_eq_comp]
  exact ColB.comp (A := J.transpose) ((Lib.Torus.colB_iff_rowB _ _).2 hJ) (ColB.comp hk hJ')

theorem rowB_origin {A : Kern} {a : ℝ} (hA : Lib.Torus.RowB A a) (i i' : Dir) :
    Summable fun z : Pt ℤ => |A (0, i) (z, i')| :=
  (hA (0, i)).1.comp_injective (i := fun z : Pt ℤ => ((z, i') : Link ℤ)) fun _ _ h => (Prod.mk.inj h).1

/-- **`J^*k` is translation invariant** for `J` covariant and `k` translation invariant. -/
theorem pk_transInv {L : ℕ} {J k : Kern} (hJ : CovBy L J) (hk : k.TransInv) : (pk J k).TransInv := by
  intro v f f'
  rw [pk_eq_tsum, pk_eq_tsum, ← tsum_shL (coarseZ L v)]
  refine tsum_congr fun e => ?_
  rw [← tsum_shL (coarseZ L v)]
  show J (e.1 + coarseZ L v, e.2) (f.1 + v, f.2) * ∑' e' : Link ℤ, k (e.1 + coarseZ L v, e.2)
    (e'.1 + coarseZ L v, e'.2) * J (e'.1 + coarseZ L v, e'.2) (f'.1 + v, f'.2) = _
  rw [hJ v e f]
  congr 1
  refine tsum_congr fun e' => ?_
  rw [hJ v e' f', hk]

end YMFlow.M2.Proofs.ScalingAll
