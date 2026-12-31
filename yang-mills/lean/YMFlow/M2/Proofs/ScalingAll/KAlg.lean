module

public import YMFlow.M2.Proofs.ScalingAll.FormPull
public import YMFlow.M1.Defs.Aliases
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus08
import YMFlow.Lib.Torus.Torus10

/-!
# Kernels with summable rows and columns (the Schur algebra)

`RowB A M`: absolutely summable rows with sums at most `M` (`ColB`: columns). Compositions of such
kernels converge absolutely, composition is associative, and `J^*k = Jᵀ (k J)`, so
`(AB)^*k = B^*(A^*k)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- **Columns of a composition.** -/
theorem ColB.comp {A B : Kern} {a b : ℝ} (hA : Lib.Series.ColB A a) (hB : Lib.Series.ColB B b) : Lib.Series.ColB (A.comp B) (b * a) := by
  rw [Lib.Torus.colB_iff_rowB, Lib.Torus.Kern.transpose_comp]
  exact Lib.Torus.RowB.comp hB hA

/-- **Associativity** of the composition when the triple sums converge absolutely. -/
theorem comp_assoc {A B C : Kern} {a b c : ℝ} (hA : Lib.Torus.RowB A a) (hB : Lib.Torus.RowB B b) (hC : ∀ h f, |C h f| ≤ c) :
    (A.comp B).comp C = A.comp (B.comp C) := by
  funext e f
  have hc : 0 ≤ c := (abs_nonneg _).trans (hC (0, 0) (0, 0))
  obtain ⟨hs, -⟩ := hA.double hB e
  have hs3 : Summable fun p : Link ℤ × Link ℤ => A e p.1 * B p.1 p.2 * C p.2 f := by
    refine Summable.of_norm_bounded (hs.mul_right c) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  unfold Kern.comp
  have hs3' : Summable fun p : Link ℤ × Link ℤ => A e p.2 * B p.2 p.1 * C p.1 f :=
    (Equiv.prodComm _ _).summable_iff.2 hs3
  calc ∑' h, (∑' g, A e g * B g h) * C h f = ∑' h, ∑' g, A e g * B g h * C h f :=
        tsum_congr fun h => tsum_mul_right.symm
    _ = ∑' p : Link ℤ × Link ℤ, A e p.2 * B p.2 p.1 * C p.1 f := hs3'.tsum_prod.symm
    _ = ∑' p : Link ℤ × Link ℤ, A e p.1 * B p.1 p.2 * C p.2 f :=
        ((Equiv.prodComm _ _).tsum_eq (fun p : Link ℤ × Link ℤ => A e p.2 * B p.2 p.1 * C p.1 f)).symm
    _ = ∑' g, ∑' h, A e g * B g h * C h f := hs3.tsum_prod
    _ = ∑' g, A e g * ∑' h, B g h * C h f := tsum_congr fun g => by
        rw [← tsum_mul_left]; exact tsum_congr fun h => mul_assoc _ _ _

/-- `J^*k = Jᵀ (k J)`. -/
theorem pk_eq_comp (J k : Kern) : pk J k = J.transpose.comp (k.comp J) := by
  funext f f'
  rw [pk_eq_tsum]
  rfl

/-- **`(AB)^*k = B^*(A^*k)`.** -/
theorem pk_comp {A B k : Kern} {a a' b b' r : ℝ} (hA : Lib.Torus.RowB A a) (hA' : Lib.Series.ColB A a') (hB : Lib.Torus.RowB B b)
    (hB' : Lib.Series.ColB B b') (hk : Lib.Torus.RowB k r) : pk (A.comp B) k = pk B (pk A k) := by
  have hkA : Lib.Torus.RowB (k.comp A) (r * a) := hk.comp hA
  have hAt : Lib.Torus.RowB A.transpose a' := (Lib.Torus.colB_iff_rowB _ _).1 hA'
  have hBt : Lib.Torus.RowB B.transpose b' := (Lib.Torus.colB_iff_rowB _ _).1 hB'
  rw [pk_eq_comp, pk_eq_comp, pk_eq_comp, Lib.Torus.Kern.transpose_comp,
    ← comp_assoc hk hA (Lib.Torus.row_bound hB),
    comp_assoc hBt hAt (Lib.Torus.row_bound (hkA.comp hB)),
    ← comp_assoc hAt hkA (Lib.Torus.row_bound hB)]

end YMFlow.M2.Proofs.ScalingAll
