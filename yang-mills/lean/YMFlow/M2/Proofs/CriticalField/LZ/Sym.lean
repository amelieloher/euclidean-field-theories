module

public import YMFlow.M2.Proofs.CriticalField.LZ.HD0
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Series.Series05

/-!
# l.criticalfield, helper: the symbol of `z - 𝒪` at `t = 0` for a covariant `𝒪`

For `𝒪` covariant with the coefficients `𝒪_z`, the row `y = 0` of `(z - 𝒪)^{[0]}` is `T(u) = z δ_{u,0} - 𝒪_{u,0}`
(`ed_T`: it decays), its symbol is `z - 𝒪̂_0(k)` (`sym_T`), and `𝒪̂_0(k)` is `tSymbol` (`symbol0_eq`).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal ComplexOrder
open Filter Metric

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The row `y = 0` of `(z - 𝒪)^{[0]}`. -/
def rowT (O : TKernel ι ι) (z : ℂ) (u : Pt ℤ) : Matrix ι ι ℂ :=
  (z • TKernelC.one - O.toC : TKernelC ι ι) 0 0 u

omit [Fintype ι] in
theorem rowT_apply (O : TKernel ι ι) (z : ℂ) (u : Pt ℤ) (i j : ι) :
    rowT O z u i j = (if u = 0 then z * (1 : Matrix ι ι ℂ) i j else 0) - (O 0 0 u i j : ℂ) := by
  unfold rowT
  by_cases hu : u = 0
  · subst hu; simp [TKernelC.one, TKernel.toC, KernelM.toC]
  · have : ¬ (0 : Pt ℤ) = u := fun h => hu h.symm
    simp [TKernelC.one, TKernel.toC, KernelM.toC, hu, this]

omit [DecidableEq ι] in
theorem toC_zero_apply {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
    (h : O.IsCovariantWith adE adE Oz) (u : Pt ℤ) (i j : ι) : O 0 0 u i j = Oz u 0 i j := by
  rw [cov_zero h 0 u, sub_zero]

theorem ed_T {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
    (h : O.IsCovariantWith adE adE Oz) (z : ℂ) : Lib.Series.ED (rowT O z) := by
  obtain ⟨c, C, hc, hb⟩ := h.2.1
  refine ⟨c, ‖z‖ + |C|, hc, by positivity, fun u i j => ?_⟩
  rw [rowT_apply, toC_zero_apply h]
  have hO : ‖((Oz u 0 i j : ℝ) : ℂ)‖ ≤ |C| * Real.exp (-(c * pdist u 0)) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hb u 0 i j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(if u = 0 then z * (1 : Matrix ι ι ℂ) i j else 0)‖ ≤ ‖z‖ * Real.exp (-(c * pdist u 0)) := by
    by_cases hu : u = 0
    · subst hu
      rw [if_pos rfl, Lib.LatticeSym.pdist_self']
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · rw [if_neg hu, norm_zero]; positivity
  calc _ ≤ ‖z‖ * Real.exp (-(c * pdist u 0)) + |C| * Real.exp (-(c * pdist u 0)) := add_le_add h1 hO
    _ = _ := by ring

omit [DecidableEq ι] in
theorem symbol0_eq {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
    (h : O.IsCovariantWith adE adE Oz) (k : Dir → ℝ) : (O.toC 0).symbol0 k = tSymbol Oz 0 k := by
  ext i j
  unfold KernelC.symbol0 tSymbol
  refine tsum_congr fun u => ?_
  simp only [TKernel.toC, KernelM.toC, Matrix.map_apply]
  rw [toC_zero_apply h]

theorem sym_T {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
    (h : O.IsCovariantWith adE adE Oz) (z : ℂ) (k : Dir → ℝ) :
    Lib.Series.sym (rowT O z) k = z • (1 : Matrix ι ι ℂ) - (O.toC 0).symbol0 k := by
  obtain ⟨c, C, hc, hb⟩ := h.2.1
  ext i j
  unfold Lib.Series.sym KernelC.symbol0
  have hpt : ∀ u, rowT O z u i j * ewave k u =
      (if u = 0 then z * (1 : Matrix ι ι ℂ) i j else 0) - O.toC 0 0 u i j * ewave k u := by
    intro u
    rw [rowT_apply, sub_mul]
    congr 1
    · by_cases hu : u = 0
      · subst hu; simp [ewave, kdot]
      · simp [hu]
  simp_rw [hpt]
  have hs1 : Summable fun u : Pt ℤ => (if u = 0 then z * (1 : Matrix ι ι ℂ) i j else 0) :=
    (hasSum_ite_eq (0 : Pt ℤ) _).summable
  have hs2 : Summable fun u : Pt ℤ => O.toC 0 0 u i j * ewave k u := by
    refine Summable.of_norm_bounded ((Lib.Series.summable_decay c hc).mul_left |C|) fun u => ?_
    simp only [TKernel.toC, KernelM.toC, Matrix.map_apply, norm_mul, norm_ewave, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [toC_zero_apply h]
    refine (hb u 0 i j).trans ?_
    rw [neg_mul, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  rw [hs1.tsum_sub hs2, tsum_ite_eq]
  simp [Matrix.smul_apply]

end YMFlow.M2.Proofs.CriticalField
