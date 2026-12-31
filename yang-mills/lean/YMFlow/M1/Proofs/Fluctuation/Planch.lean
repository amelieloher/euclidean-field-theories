module

public import YMFlow.M1.Proofs.Fluctuation.Part2b
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus06

/-!
# From symbols to quadratic forms (helper of Fluctuation)

Polarised Plancherel for absolutely summable fields, `⟨A,YA⟩ = (2π)⁻⁴ ∫ Â* Ŷ Â`, and the
comparison of two quadratic forms from a pointwise comparison of their symbols on `[-π,π]⁴ \ {0}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix MeasureTheory

theorem L1.sq {A : Field ℤ ℝ} (hA : L1 A) : Summable fun e => A e ^ 2 :=
  (hA.mul_left (∑' f, |A f|)).of_nonneg_of_le (fun _ => sq_nonneg _) fun e => by
    rw [← sq_abs, pow_two]; exact mul_le_mul_of_nonneg_right (hA.bdd e) (abs_nonneg _)

theorem l2inner_polar {A B : Field ℤ ℝ} (hA : L1 A) (hB : L1 B) :
    l2inner A B = (1 / 4) * (∑' e, (A + B) e ^ 2 - ∑' e, (A - B) e ^ 2) := by
  rw [← (hA.add hB).sq.tsum_sub (hA.sub hB).sq, ← tsum_mul_left, l2inner]
  congr 1; funext e; simp only [Pi.add_apply, Pi.sub_apply]; ring

theorem cont_fourier {A : Field ℤ ℝ} (hA : L1 A) : Continuous fun k => fourierField A k := by
  refine continuous_pi fun i => ?_
  unfold fourierField
  exact continuous_tsum (fun x => continuous_const.mul (continuous_ewave x).star) (hA.slice i)
    (fun x k => (norm_fterm A k x i).le)

theorem polar_pt (a b : Dir → ℂ) :
    ∑ i, ‖a i + b i‖ ^ 2 - ∑ i, ‖a i - b i‖ ^ 2 = 4 * (star a ⬝ᵥ b).re := by
  rw [← Finset.sum_sub_distrib, dotProduct, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
    Complex.normSq_sub]
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem cont_sq {F : (Dir → ℝ) → Dir → ℂ} (hF : Continuous F) :
    Continuous fun k => ∑ i, ‖F k i‖ ^ 2 :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hF).norm.pow 2

/-- Polarised Plancherel. -/
theorem l2inner_eq_int (hF : _root_.YMFlow.Facts.Fourier.L1Stmt) {A B : Field ℤ ℝ} (hA : L1 A)
    (hB : L1 B) : l2inner A B = ((2 * Real.pi) ^ 4)⁻¹ *
      ∫ k in kbox, (star (fourierField A k) ⬝ᵥ fourierField B k).re := by
  have p1 := (hF (A + B) (hA.add hB)).1
  have p2 := (hF (A - B) (hA.sub hB)).1
  have e1 : (fun k => ∑ i, ‖fourierField (A + B) k i‖ ^ 2) =
      fun k => ∑ i, ‖fourierField A k i + fourierField B k i‖ ^ 2 :=
    funext fun k => by rw [fourier_add hA hB]; rfl
  have e2 : (fun k => ∑ i, ‖fourierField (A - B) k i‖ ^ 2) =
      fun k => ∑ i, ‖fourierField A k i - fourierField B k i‖ ^ 2 :=
    funext fun k => by rw [Lib.Torus.fourierField_sub _ _ hA hB]; rfl
  rw [e1] at p1
  rw [e2] at p2
  have hcA := cont_fourier hA
  have hcB := cont_fourier hB
  have i1 : IntegrableOn (fun k => ∑ i, ‖fourierField A k i + fourierField B k i‖ ^ 2) kbox :=
    (cont_sq (hcA.add hcB)).continuousOn.integrableOn_compact isCompact_Icc
  have i2 : IntegrableOn (fun k => ∑ i, ‖fourierField A k i - fourierField B k i‖ ^ 2) kbox :=
    (cont_sq (hcA.sub hcB)).continuousOn.integrableOn_compact isCompact_Icc
  rw [l2inner_polar hA hB, p1, p2, ← mul_sub, ← integral_sub i1 i2]
  have e3 : (fun k => ∑ i, ‖fourierField A k i + fourierField B k i‖ ^ 2 -
      ∑ i, ‖fourierField A k i - fourierField B k i‖ ^ 2) =
      fun k => 4 * (star (fourierField A k) ⬝ᵥ fourierField B k).re :=
    funext fun k => polar_pt _ _
  rw [e3, integral_const_mul]
  ring

theorem RowB.mono_le {X : Kern} {S S' : ℝ} (h : Lib.Misc.RowB X S) (hS : S ≤ S') : Lib.Misc.RowB X S' :=
  fun e => ⟨(h e).1, (h e).2.trans hS⟩

theorem wnorm0_of {X : Kern} {S S' : ℝ} (hr : Lib.Misc.RowB X S) (hc : Lib.Misc.RowB (Lib.Misc.ktr X) S') : X.wnorm 0 ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (Lib.Misc.wnorm0_le ((YMFlow.M1.Fluctuation.RowB.mono_le hr) (le_max_left S S')) ((YMFlow.M1.Fluctuation.RowB.mono_le hc) (le_max_right S S')))

theorem rowB_ex {Y : Kern} {S : ℝ} (hr : Lib.Misc.RowB Y S) :
    ∃ C : ℝ, ∀ e, Summable (fun f => |Y e f|) ∧ ∑' f, |Y e f| ≤ C := ⟨S, hr⟩

/-- `⟨A,YA⟩ = (2π)⁻⁴ ∫ qf Ŷ Â`. -/
theorem quad_eq_int (hF : _root_.YMFlow.Facts.Fourier.L1Stmt) {Y : Kern} {S S' : ℝ}
    (hT : Y.TransInv) (hr : Lib.Misc.RowB Y S) (hc : Lib.Misc.RowB (Lib.Misc.ktr Y) S') (A : Link ℤ →₀ ℝ) :
    Y.quad A = ((2 * Real.pi) ^ 4)⁻¹ *
      ∫ k in kbox, Lib.Torus.qf (Y.symbolK k) (fourierField ⇑A k) := by
  have hA := L1.finsupp A
  have hYA : L1 (Y.act ⇑A) := by rw [act_eq_kact]; exact L1.kact hr hc hA
  rw [← Kern.pair_eq_quad, Kern.pair, l2inner_eq_int hF hA hYA]
  congr 2
  funext k
  rw [(hF ⇑A hA).2.2 Y hT (rowB_ex hr) k]
  rfl

theorem cont_qf {Y : Kern} (hY : Y.wnorm 0 ≠ ⊤) {F : (Dir → ℝ) → Dir → ℂ} (hF : Continuous F) :
    Continuous fun k => Lib.Torus.qf (Y.symbolK k) (F k) := by
  unfold Lib.Torus.qf
  exact Complex.continuous_re.comp
    (hF.star.dotProduct ((Lib.Torus.continuous_symbolK hY).matrix_mulVec hF))

/-- Comparison of quadratic forms from a comparison of symbols off `k = 0`. -/
theorem quad_mono (hF : _root_.YMFlow.Facts.Fourier.L1Stmt) {Y₁ Y₂ : Kern} {S₁ S₁' S₂ S₂' c : ℝ}
    (hT₁ : Y₁.TransInv) (hr₁ : Lib.Misc.RowB Y₁ S₁) (hc₁ : Lib.Misc.RowB (Lib.Misc.ktr Y₁) S₁')
    (hT₂ : Y₂.TransInv) (hr₂ : Lib.Misc.RowB Y₂ S₂) (hc₂ : Lib.Misc.RowB (Lib.Misc.ktr Y₂) S₂')
    (h : ∀ k ∈ kbox, k ≠ 0 → ∀ x, c * Lib.Torus.qf (Y₁.symbolK k) x ≤ Lib.Torus.qf (Y₂.symbolK k) x)
    (A : Link ℤ →₀ ℝ) : c * Y₁.quad A ≤ Y₂.quad A := by
  rw [quad_eq_int hF hT₁ hr₁ hc₁, quad_eq_int hF hT₂ hr₂ hc₂, mul_left_comm,
    ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcA := cont_fourier (L1.finsupp A)
  refine integral_mono_ae ?_ ?_ ?_
  · exact ((cont_qf (wnorm0_of hr₁ hc₁) hcA).const_smul c).continuousOn.integrableOn_compact
      isCompact_Icc
  · exact (cont_qf (wnorm0_of hr₂ hc₂) hcA).continuousOn.integrableOn_compact isCompact_Icc
  · have h0 : ∀ᵐ k : Dir → ℝ ∂volume, k ≠ 0 :=
      compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : Dir → ℝ))
    exact (ae_restrict_iff' measurableSet_Icc).2 (h0.mono fun k hk hkb => h k hkb hk _)

end YMFlow.M1.Fluctuation
