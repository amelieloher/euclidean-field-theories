module

public import YMFlow.M1.Proofs.Fluctuation.Part2a
public import YMFlow.M1.Proofs.Fluctuation.Four
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc21

/-!
# Symbol bounds of a kernel of the class (helper of Fluctuation)

The class gives the hypotheses of Statement 4.4; the form `(η⁻¹+1)K₀ - K` satisfies them with
`η = 1`, which gives `K̂ ≤ (η⁻¹+1)|h|²Π`, hence `C_K ≥ ((η⁻¹+1)|h|²)⁻¹` on the complement of `h`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

/-! ## The combination `a K₀ - K` -/

/-- `a K₀ - K`. -/
def combK (a : ℝ) (K : Kern) : Kern := fun e e' => a * curlKern e e' - K e e'

theorem RowB.comb {X Y : Kern} {S S' : ℝ} (hX : Lib.Misc.RowB X S) (hY : Lib.Misc.RowB Y S') (a : ℝ) :
    Lib.Misc.RowB (fun e e' => a * X e e' - Y e e') (|a| * S + S') := fun e => by
  have h1 : Summable fun e' => |a| * |X e e'| + |Y e e'| :=
    ((hX e).1.mul_left |a|).add (hY e).1
  refine ⟨h1.of_nonneg_of_le (fun _ => abs_nonneg _) fun e' => ?_, ?_⟩
  · exact (abs_sub _ _).trans (by rw [abs_mul])
  · calc ∑' e', |a * X e e' - Y e e'| ≤ ∑' e', (|a| * |X e e'| + |Y e e'|) :=
          Summable.tsum_le_tsum (fun e' => (abs_sub _ _).trans (by rw [abs_mul]))
            (h1.of_nonneg_of_le (fun _ => abs_nonneg _) fun e' =>
              (abs_sub _ _).trans (by rw [abs_mul])) h1
      _ = |a| * ∑' e', |X e e'| + ∑' e', |Y e e'| := by
          rw [(((hX e).1.mul_left |a|)).tsum_add (hY e).1, tsum_mul_left]
      _ ≤ |a| * S + S' := add_le_add (mul_le_mul_of_nonneg_left (hX e).2 (abs_nonneg _)) (hY e).2

theorem curl_row : Lib.Misc.RowB curlKern (16 * nPlaq * Real.exp (2 * 0)) :=
  Lib.Misc.rowB_of_wnorm le_rfl (by have := nPlaq_pos; positivity) (curlKern_wnorm_le 0 le_rfl)

theorem curl_col : Lib.Misc.RowB (Lib.Misc.ktr curlKern) (16 * nPlaq * Real.exp (2 * 0)) :=
  Lib.Misc.colB_of_wnorm le_rfl (by have := nPlaq_pos; positivity) (curlKern_wnorm_le 0 le_rfl)

theorem curl_vog : curlKern.VanishesOnGrad := by
  have hK := curlKern_inClass 1 zero_le_one
  have hη := etaK0_pos 1
  exact Lib.Misc.vanishes_on_grad hη (inv_pos.2 hη).le hK.1
    (Lib.Misc.rowB_of_wnorm zero_le_one (inv_pos.2 hη).le hK.2.2.1)
    (Lib.Misc.colB_of_wnorm zero_le_one (inv_pos.2 hη).le hK.2.2.1) hK.2.2.2

theorem quad_comb (a : ℝ) (K : Kern) (A : Link ℤ →₀ ℝ) :
    (combK a K).quad A = a * curlSq A - K.quad A := by
  rw [← curlKern_quad]
  unfold Kern.quad combK
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  ring

theorem comb_symm {K : Kern} (hK : K.IsSymm) (a : ℝ) : (combK a K).IsSymm := fun e e' => by
  simp only [combK]; rw [curlKern_isSymm e e', hK e e']

theorem comb_TI {K : Kern} (hK : K.TransInv) (a : ℝ) : (combK a K).TransInv := fun v e e' => by
  simp only [combK]; rw [curlKern_transInv v e e', hK v e e']

theorem comb_vog {K : Kern} (hK : K.VanishesOnGrad) (a : ℝ) : (combK a K).VanishesOnGrad :=
  fun φ e => by
  have hs : ∀ X : Kern, Summable fun e' => X e e' * gradFin φ e' := fun X =>
    summable_of_ne_finset_zero (s := (gradFin φ).support) fun e' he' => by
      rw [Finsupp.notMem_support_iff.1 he', mul_zero]
  have h1 : ∀ e', combK a K e e' * gradFin φ e' =
      a * (curlKern e e' * gradFin φ e') - K e e' * gradFin φ e' := fun e' => by
    simp only [combK]; ring
  simp only [h1]
  rw [((hs curlKern).mul_left a).tsum_sub (hs K), tsum_mul_left, curl_vog φ e, hK φ e]
  simp

theorem comb_quad {η ν : ℝ} {K : Kern} (hK : InClass η ν K) (A : Link ℤ →₀ ℝ) :
    1 * curlSq A ≤ (combK (η⁻¹ + 1) K).quad A := by
  rw [quad_comb]
  have h1 := (hK.2.2.2 A).2
  have h2 : 0 ≤ curlSq A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

theorem ktr_comb (a : ℝ) (K : Kern) :
    (fun e e' => a * Lib.Misc.ktr curlKern e e' - Lib.Misc.ktr K e e') = Lib.Misc.ktr (combK a K) := by
  funext e e'; simp only [Lib.Misc.ktr, combK]

theorem comb_wnorm {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) {K : Kern} (hK : InClass η ν K) :
    (combK (η⁻¹ + 1) K).wnorm 0 ≠ ⊤ := by
  have hr : Lib.Misc.RowB (combK (η⁻¹ + 1) K) (|η⁻¹ + 1| * (16 * nPlaq * Real.exp (2 * 0)) + η⁻¹) :=
    RowB.comb curl_row (Lib.Misc.rowB_of_wnorm hν.le (inv_pos.2 hη).le hK.2.2.1) (η⁻¹ + 1)
  have hc : Lib.Misc.RowB (Lib.Misc.ktr (combK (η⁻¹ + 1) K)) (|η⁻¹ + 1| * (16 * nPlaq * Real.exp (2 * 0)) + η⁻¹) :=
    ktr_comb (η⁻¹ + 1) K ▸ RowB.comb curl_col (Lib.Misc.colB_of_wnorm hν.le (inv_pos.2 hη).le hK.2.2.1) (η⁻¹ + 1)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Lib.Misc.wnorm0_le hr hc)

theorem combHyp {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) {K : Kern} (hK : InClass η ν K) :
    Legendre.Hyp 1 (combK (η⁻¹ + 1) K) :=
  ⟨comb_symm hK.1 _, comb_TI hK.2.1 _, comb_wnorm hη hν hK,
    comb_vog (Lib.Misc.KData.ofClass hη hν hK).vog _, comb_quad hK⟩

end YMFlow.M1.Fluctuation
