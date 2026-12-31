module

public import YMFlow.M1.Proofs.Covariance.Pair
public import YMFlow.M1.Proofs.Covariance.Decay
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Series.Series07
public import YMFlow.Lib.Torus.Torus01

/-!
# Covariance: the quadratic form of `A Γ A^*` on a test field
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow

theorem act_bdd {K : Kern} {R : ℝ} (hK : Lib.Torus.RowB K R) {B : Field ℤ ℝ} {H : ℝ}
    (hB : ∀ e, |B e| ≤ H) (e : Link ℤ) : |K.act B e| ≤ R * H := by
  have hH : 0 ≤ H := le_trans (abs_nonneg _) (hB (0, 0))
  rw [Lib.SUChart.act_def]
  have h1 : Summable fun f => |K e f * B f| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun f => ?_) ((hK e).1.mul_right H)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB f) (abs_nonneg _)
  calc |∑' f, K e f * B f| ≤ ∑' f, |K e f * B f| := by
        have := norm_tsum_le_tsum_norm (f := fun f => K e f * B f) (h1.congr fun f => by simp)
        simpa using this
    _ ≤ ∑' f, |K e f| * H := by
        refine h1.tsum_le_tsum (fun f => ?_) ((hK e).1.mul_right H)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hB f) (abs_nonneg _)
    _ = (∑' f, |K e f|) * H := tsum_mul_right
    _ ≤ R * H := mul_le_mul_of_nonneg_right (hK e).2 hH

/-- `(A B) h = A (B h)` for bounded `h`. -/
theorem comp_act {A B : Kern} {RA RB : ℝ} (hA : Lib.Torus.RowB A RA) (hB : Lib.Torus.RowB B RB) {h : Field ℤ ℝ}
    {H : ℝ} (hh : ∀ e, |h e| ≤ H) (f : Link ℤ) :
    (A.comp B).act h f = A.act (B.act h) f := by
  have key := act_comp_transpose (A := B.transpose) (B := A.transpose) (RA := RB) (RB := RA)
    hB hA hh f
  rw [Lib.Torus.Kern.transpose_comp] at key
  rw [Lib.Misc.Kern.transpose_transpose, Lib.Misc.Kern.transpose_transpose] at key
  exact key

theorem comp_act_eq {A B : Kern} {RA RB : ℝ} (hA : Lib.Torus.RowB A RA) (hB : Lib.Torus.RowB B RB) {h : Field ℤ ℝ}
    {H : ℝ} (hh : ∀ e, |h e| ≤ H) : (A.comp B).act h = A.act (B.act h) :=
  funext fun f => comp_act hA hB hh f

/-- The kernel `A Γ A^*`. -/
def sandwich (A Γ : Kern) : Kern := A.comp (Γ.comp A.transpose)

theorem sandwich_apply (A Γ : Kern) (e e' : Link ℤ) :
    sandwich A Γ e e' = ∑' g, ∑' g', A e g * Γ g g' * A e' g' := by
  unfold sandwich Kern.comp Kern.transpose
  refine tsum_congr fun g => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun g' => by ring

theorem sandwich_rowB {A Γ : Kern} {R : ℝ} (hAr : Lib.Torus.RowB A R) (hAc : Lib.Torus.ColB A R) (hGr : Lib.Torus.RowB Γ R) :
    Lib.Torus.RowB (sandwich A Γ) (R * (R * R)) :=
  hAr.comp (hGr.comp hAc)

theorem sandwich_colB {A Γ : Kern} {R : ℝ} (hAr : Lib.Torus.RowB A R) (hAc : Lib.Torus.ColB A R) (hGc : Lib.Torus.ColB Γ R) :
    Lib.Torus.ColB (sandwich A Γ) (R * R * R) :=
  hAc.comp (hGc.comp (show Lib.Torus.ColB A.transpose R from hAr))

/-- `⟨f, A Γ A^* f⟩ = ⟨A^*f, Γ A^*f⟩` as a double series. -/
theorem sandwich_series {A Γ : Kern} {R : ℝ} (hAr : Lib.Torus.RowB A R) (hAc : Lib.Torus.ColB A R) (hGr : Lib.Torus.RowB Γ R)
    (hGc : Lib.Torus.ColB Γ R) {f : Field ℤ ℝ} (hf : IsTestField f) :
    Summable (fun z : Link ℤ × Link ℤ => f z.1 * f z.2 * sandwich A Γ z.1 z.2) ∧
    ∑' z : Link ℤ × Link ℤ, f z.1 * f z.2 * sandwich A Γ z.1 z.2 =
      Γ.pair (A.transpose.act f) (A.transpose.act f) := by
  obtain ⟨H, hH⟩ := testField_bdd hf
  have hR := sandwich_rowB hAr hAc hGr
  have hC := sandwich_colB hAr hAc hGc
  have hC' : Lib.Torus.ColB (sandwich A Γ) (R * (R * R)) := by
    have : R * R * R = R * (R * R) := by ring
    rwa [this] at hC
  have hf2 := Lib.Series.memℓ2_testField hf
  refine ⟨(pair_summable hR hC' hf2).congr fun z => by ring, ?_⟩
  have h1 : ∑' z : Link ℤ × Link ℤ, f z.1 * f z.2 * sandwich A Γ z.1 z.2 =
      (sandwich A Γ).pair f f := by
    rw [pair_eq_tsum hR hC' hf2]
    exact tsum_congr fun z => by ring
  rw [h1]
  have hu : ∀ e, |A.transpose.act f e| ≤ R * H := act_bdd hAc hH
  have hv : ∀ e, |Γ.act (A.transpose.act f) e| ≤ R * (R * H) := act_bdd hGr hu
  have hB : (Γ.comp A.transpose).act f = Γ.act (A.transpose.act f) :=
    funext fun e => comp_act hGr hAc hH e
  unfold Kern.pair sandwich
  rw [comp_act_eq hAr (hGr.comp hAc) hH, hB]
  exact l2inner_act hAr (Lib.Series.testField_summable_link hf) hv

end YMFlow.M1.Covariance
