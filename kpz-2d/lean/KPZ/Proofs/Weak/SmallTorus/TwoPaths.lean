module

public import KPZ.Statements.Weak.SmallTorus
import KPZ.Proofs.Sec08.MomentKernels.TimeMargin
public import KPZ.Statements.Foundations.GeneralAnalysis
import KPZ.Proofs.Sec08.MomentKernels.RowMargin
import KPZ.Proofs.Sec08.MomentKernels.SpatialIntegral
import KPZ.Proofs.Sec08.MomentKernels.Relative
import KPZ.Proofs.Common.CellDecomposition
import KPZ.Proofs.Weak.SmallTorus.Margin
import KPZ.Proofs.Weak.SmallTorus.RowMargin
import KPZ.Proofs.Weak.SmallTorus.SpatialIntegral

/-!
# Paper 1, Lemma A.4 on tori of side at least one

Copy of `lean/KPZ/Proofs/Sec08/MomentKernels/Kernel.lean` (original paper)
for tori of side `1 ≤ l` in place of `4 ≤ l`, in the namespace `KPZ.SmallTorus` under the
same names, for paper 1, Lemma A.4 (`l.de.pairs`). The
hypothesis on `l` enters only through `KPZ.SmallTorus.resolvent_shifted_heat_bounds`
(`Proofs/Weak/SmallTorus/HeatBounds.lean`), which has the same conclusion for `1 ≤ l`.
The times are `0 < t ≤ 1` (paper 1's range; original paper: `t ≤ 4`), so the margin (8.10) on the torus
of side `l` itself (`KPZ.Weak.twoPathsMargin`) gives the margin of the rows directly; the original paper
rescales to the torus of side `l/2` (`KPZ.moments_row_margin`) to reach `t ≤ 4`.

The scalar margin and the drifted heat integral give the two bounds in
Steps 4 and 5 of the proof of Lemma 8.4. The time horizon fixes the coefficient of the
cell (L^2) seminorm so the planar mass and cell norm have their respective
scaling factors.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SmallTorus

private theorem moments_no_time_weight {lam t K L : ℝ} (hlam : 0 ≤ lam)
    (ht : 0 < t) (ht₄ : t ≤ 4) (hK : 0 ≤ K) (hL : 0 ≤ L)
    {R : ℝ≥0∞}
    (h : moments_rowScale lam t * R ≤ ENNReal.ofReal (Real.sqrt t * K * L)) :
    R ≤ ENNReal.ofReal ((Real.exp (4 * lam) * K) * L) := by
  let W := moments_rowScale lam t
  have hw : 0 < W := ENNReal.ofReal_pos.2 (by positivity)
  have he : W⁻¹ * W = 1 := ENNReal.inv_mul_cancel hw.ne' ENNReal.ofReal_ne_top
  have h' := mul_le_mul' (show W⁻¹ ≤ W⁻¹ from le_rfl) h
  change W⁻¹ * (W * R) ≤ W⁻¹ * ENNReal.ofReal (Real.sqrt t * K * L) at h'
  rw [← mul_assoc, he, one_mul] at h'
  refine h'.trans ?_
  unfold W moments_rowScale
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have he' : (Real.sqrt t * Real.exp (-lam * t))⁻¹ * (Real.sqrt t * K * L) =
      Real.exp (lam * t) * K * L := by
    rw [show -lam * t = -(lam * t) by ring, Real.exp_neg]
    field_simp
  rw [he']
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hL
  apply mul_le_mul_of_nonneg_right _ hK
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left ht₄ hlam).trans_eq (mul_comm lam 4))

/-- The margin of the rows for `t ≤ 1` on the torus of side `l ≥ 1`, from (8.10) on the same
torus (no rescaling). -/
private theorem moments_row_margin (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ lam c : ℝ, 0 < lam ∧ 0 < c ∧ c ≤ (2 * C₀)⁻¹ ∧
    ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        (∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-lam * s) *
          moments_rowEnvelope η d l s * Real.sqrt (t / (t - s)))) ≤ ENNReal.ofReal (1 / v - c) := by
  obtain ⟨lam, c, hlam, hc, h⟩ := KPZ.Weak.twoPathsMargin η C₀ hC₀
  refine ⟨lam, min c (2 * C₀)⁻¹, by linarith,
    lt_min hc (by have := zero_lt_one.trans_le hC₀; positivity), min_le_right _ _, ?_⟩
  intro d v hw l hl hdl t ht ht₁
  exact ((h d v hw l hl hdl).2 t ht ht₁).trans
    (ENNReal.ofReal_le_ofReal (sub_le_sub_left (min_le_left _ _) _))

/-- Paper 1, Lemma A.4 on tori of side `l ≥ 1`, for `0 < t ≤ 1`. -/
public theorem moments_partKernel : KPZ.Weak.TwoPaths.Stmt := by
  intro η C₀ hC₀
  obtain ⟨lam, c, hlam, hc, hc₀, hmargin⟩ := moments_row_margin η C₀ hC₀
  obtain ⟨B, hB, hspatial⟩ := moments_spatial_log_integral η
  let K := 5 + (5 / c) * B
  let C := Real.exp (4 * lam) * K
  have hK : 0 < K := by dsimp only [K]; positivity
  have hC : 0 < C := mul_pos (Real.exp_pos _) hK
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl hdl t ht ht₁ α x
  have ht₄ : t ≤ 4 := ht₁.trans (by norm_num)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hC₀' := zero_lt_one.trans_le hC₀
  have hcv : c * v ≤ 1 := calc
    _ ≤ (2 * C₀)⁻¹ * v := mul_le_mul_of_nonneg_right hc₀ hw.v_pos.le
    _ ≤ (2 * C₀)⁻¹ * C₀ := mul_le_mul_of_nonneg_left hw.v_le (by positivity)
    _ = 1 / 2 := by field_simp
    _ ≤ 1 := by norm_num
  have hW := moments_row_after_margin η hw.d_pos hw.v_pos hl hdl α hlam.le hc hcv
    (hmargin d v hw l hl hdl) ht ht₁ x
  let L := logProfile d l t x
  have hL : 1 ≤ L := le_add_of_nonneg_right (le_max_left _ _)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hscaled : moments_rowScale lam t * moments_relativeRow η d v l α t t x ≤
      ENNReal.ofReal (Real.sqrt t * K * L) := by
    refine hW.trans ?_
    have hS := hspatial hl hw.d_pos hdl hlam.le ht ht₄ x α
    refine (add_le_add_right (mul_le_mul' le_rfl hS) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have H := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 5 * Real.sqrt t)
    change 5 * Real.sqrt t + (5 * Real.sqrt t / c) * (B * L) ≤ Real.sqrt t * K * L
    rw [show Real.sqrt t * K * L =
        5 * Real.sqrt t * L + (5 * Real.sqrt t / c) * (B * L) by dsimp only [K]; ring]
    exact add_le_add_left (by simpa only [mul_one] using H) _
  have hrow : moments_relativeRow η d v l α t t x ≤ ENNReal.ofReal (C * L) :=
    moments_no_time_weight hlam.le ht ht₄ hK.le hL₀ hscaled
  let f := moments_relativeCell η d v l α t x
  let ν : Measure Plane := volume.restrict (cell l)
  have hnorm : (∫⁻ y, f y ∂ν) + ENNReal.ofReal (Real.sqrt t) * moments_rowL2 ν f ≤
      ENNReal.ofReal (C * L) := hrow
  constructor
  · have hh : ENNReal.ofReal (Real.sqrt t) * moments_rowL2 ν f ≤ ENNReal.ofReal (C * L) :=
      le_trans le_add_self hnorm
    have ht' : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hL2 : moments_rowL2 ν f ≤ ENNReal.ofReal (C * (Real.sqrt t)⁻¹ * L) := by
      have hh' := mul_le_mul' (show (ENNReal.ofReal (Real.sqrt t))⁻¹ ≤ _ from le_rfl) hh
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ht').ne' ENNReal.ofReal_ne_top,
        one_mul, ← ENNReal.ofReal_inv_of_pos ht', ← ENNReal.ofReal_mul (by positivity)] at hh'
      convert hh' using 2
      ring
    change (∫⁻ y, f y ^ (2 : ℕ) ∂ν) ≤ ENNReal.ofReal ((C * (Real.sqrt t)⁻¹ * L) ^ 2)
    rw [← moments_rowL2_sq, ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' hL2 _
  · let k (p : ℝ × (Plane × Plane)) := relativeKernel η d v l α p.1 p.2.1 p.2.2
    have hm₀ : Measurable k := moments_relativeKernel_measurable η hw.d_pos hl₀ α
    have harg : Measurable (fun y : Plane => (t, (x, y))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hm : Measurable (relativeKernel η d v l α t x) := by
      change Measurable (k ∘ fun y : Plane => (t, (x, y)))
      exact hm₀.comp harg
    rw [← KPZ.lintegral_cell_tsum_translate hl₀ hm]
    exact le_trans le_self_add hnorm

end KPZ.SmallTorus

namespace KPZ.Weak

/-- **Lemma A.4 of paper 1** (`l.de.pairs`) on every torus of side `l ≥ 1`, for `0 < t ≤ 1`. -/
public theorem twoPaths : TwoPaths.Stmt := KPZ.SmallTorus.moments_partKernel

end KPZ.Weak
