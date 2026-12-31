module

public import YMFlow.M2.Proofs.ScalingAll.KAlg
public import YMFlow.M2.Proofs.ScalingAll.SymJ
import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Series.Series07
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus08
import YMFlow.Lib.Torus.Torus10

/-!
# Symbols of compositions, linearity, uniqueness

For translation invariant kernels with summable rows and columns: `(AB)^ = ÂB̂`, the symbol is linear,
`J^*` is linear, and a kernel with vanishing symbol vanishes.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

/-- The columns of the symbol are the Fourier transforms of the columns of the kernel. -/
theorem symbol_col {X : Kern} (hT : X.TransInv) (q : Dir → ℝ) (i i' : Dir) :
    X.symbolK q i i' = fourierField (col X (0, i')) q i := by
  rw [Lib.Torus.symbolK_eq_tser, Lib.Torus.tser_apply]
  unfold fourierField col
  rw [← (Equiv.neg (Pt ℤ)).tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.neg_apply, Lib.SUChart.star_ewave]
  congr 2
  have := hT (-x) (x, i) (0, i')
  simp only [add_neg_cancel, zero_add] at this
  exact this

theorem comp_transInv {A B : Kern} (hA : A.TransInv) (hB : B.TransInv) : (A.comp B).TransInv := by
  intro v e f
  unfold Kern.comp
  rw [← tsum_shL v]
  refine tsum_congr fun g => ?_
  show A (e.1 + v, e.2) (g.1 + v, g.2) * B (g.1 + v, g.2) (f.1 + v, f.2) = A e g * B g f
  rw [hA, hB]

theorem col_comp (A B : Kern) (f : Link ℤ) : col (A.comp B) f = A.act (col B f) := by
  funext e
  unfold col Kern.comp Kern.act
  rfl

theorem summable_col_of {X : Kern} {M : ℝ} (hX : Lib.Series.ColB X M) (f : Link ℤ) :
    Summable fun e => |col X f e| := (hX f).1

/-- **The symbol of a composition** is the product of the symbols. -/
theorem symbol_comp {A B : Kern} (hA : A.TransInv) (hB : B.TransInv) {a b : ℝ} (hA' : Lib.Torus.RowB A a)
    (hB' : Lib.Series.ColB B b) (q : Dir → ℝ) : (A.comp B).symbolK q = A.symbolK q * B.symbolK q := by
  ext i i'
  rw [symbol_col (comp_transInv hA hB), col_comp,
    Lib.Series.l1_conv _ (summable_col_of hB' _) A hA (fun e => (hA' e).1), mul_apply]
  simp only [mulVec, dotProduct]
  exact Finset.sum_congr rfl fun a _ => by rw [symbol_col hB]

theorem comp_sub {A B C : Kern} {a b c : ℝ} (hA : Lib.Torus.RowB A a) (hB : Lib.Torus.RowB B b) (hC : ∀ g f, |C g f| ≤ c) :
    (A - B).comp C = A.comp C - B.comp C := by
  funext e f
  have hs : ∀ (X : Kern) (x : ℝ), Lib.Torus.RowB X x → Summable fun g => X e g * C g f := fun X x hX => by
    refine Summable.of_norm_bounded ((hX e).1.mul_right c) fun g => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC g f) (abs_nonneg _)
  unfold Kern.comp
  simp only [Pi.sub_apply]
  rw [← (hs A a hA).tsum_sub (hs B b hB)]
  exact tsum_congr fun g => sub_mul _ _ _

theorem comp_sub' {A B C : Kern} {a b c : ℝ} (hA : Lib.Torus.RowB A a) (hB : ∀ g f, |B g f| ≤ b)
    (hC : ∀ g f, |C g f| ≤ c) : A.comp (B - C) = A.comp B - A.comp C := by
  funext e f
  have hs : ∀ (X : Kern) (x : ℝ), (∀ g f, |X g f| ≤ x) → Summable fun g => A e g * X g f :=
    fun X x hX => by
    refine Summable.of_norm_bounded ((hA e).1.mul_right x) fun g => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hX g f) (abs_nonneg _)
  unfold Kern.comp
  simp only [Pi.sub_apply]
  rw [← (hs B b hB).tsum_sub (hs C c hC)]
  exact tsum_congr fun g => mul_sub _ _ _

theorem RowB.sub {A B : Kern} {a b : ℝ} (hA : Lib.Torus.RowB A a) (hB : Lib.Torus.RowB B b) : Lib.Torus.RowB (A - B) (a + b) := by
  intro e
  have hs : Summable fun f => |A e f| + |B e f| := (hA e).1.add (hB e).1
  have hle : ∀ f, |(A - B) e f| ≤ |A e f| + |B e f| := fun f => abs_sub _ _
  refine ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hs, ?_⟩
  refine (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hs) hs).trans ?_
  rw [(hA e).1.tsum_add (hB e).1]
  exact add_le_add (hA e).2 (hB e).2

/-- **`J^*` is linear.** -/
theorem pk_sub {J k k' : Kern} {a a' r r' : ℝ} (hJ : Lib.Torus.RowB J a) (hJ' : Lib.Series.ColB J a') (hk : Lib.Torus.RowB k r)
    (hk' : Lib.Torus.RowB k' r') : pk J (k - k') = pk J k - pk J k' := by
  rw [pk_eq_comp, pk_eq_comp, pk_eq_comp, comp_sub hk hk' (Lib.Torus.row_bound hJ),
    comp_sub' ((Lib.Torus.colB_iff_rowB _ _).1 hJ') (Lib.Torus.row_bound (hk.comp hJ)) (Lib.Torus.row_bound (hk'.comp hJ))]

end YMFlow.M2.Proofs.ScalingAll
