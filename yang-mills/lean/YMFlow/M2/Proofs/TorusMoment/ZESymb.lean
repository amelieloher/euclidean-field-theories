module

public import YMFlow.M2.Proofs.TorusMoment.ZESum
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.OneStep.OneStep01

/-!
# The symbol of the kernel of the terms `E_X` is `O(|k|³)`

The row is a finite sum of point masses at `z = σ(lift e') - σ(lift e)`; its symbol is a sum over
`(σ, X, e₀)` of the sums of `ETaylor`, with the affine function `φ(e) = k·σ(lift e)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem abs_kdot_le (k : Dir → ℝ) (x : Pt ℤ) : |kdot k x| ≤ ‖k‖ * ∑ a, |(x a : ℝ)| := by
  unfold kdot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  have : |k a| ≤ ‖k‖ := by
    have := norm_le_pi_norm k a
    rwa [Real.norm_eq_abs] at this
  exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

/-- `x ↦ k·σx`. -/
def ellK (σ : PointSym) (k : Dir → ℝ) : Pt ℤ →+ ℝ where
  toFun x := kdot k (Lib.LatticeSym.ap σ x)
  map_zero' := by rw [Lib.LatticeSym.ap_zero', Lib.Misc.kdot_zero]
  map_add' x y := by rw [Lib.LatticeSym.ap_add, Lib.Misc.kdot_add]

/-- The constant part `-k·shiftv`. -/
def cfK (σ : PointSym) (k : Dir → ℝ) (b : Dir) : ℝ := -kdot k (Lib.LatticeSym.shiftv σ b)

theorem kdot_lamL (σ : PointSym) (k : Dir → ℝ) (e₀ e : Link (Torus L)) :
    kdot k (lamL σ e₀ 0 e).1 = affF (cfK σ k) (ellK σ k) e₀ e := by
  unfold lamL affF cfK
  rw [Lib.LatticeSym.lk_base]
  simp only [add_zero, Lib.OneStep.kdot_sub, ellK, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  ring

theorem ewave_dlt (σ : PointSym) (k : Dir → ℝ) (e₀ e e' : Link (Torus L)) :
    ewave k (dlt σ e₀ e e') = Complex.exp (((affF (cfK σ k) (ellK σ k) e₀ e' -
      affF (cfK σ k) (ellK σ k) e₀ e : ℝ) : ℂ) * Complex.I) := by
  unfold ewave dlt
  rw [Lib.OneStep.kdot_sub, kdot_lamL, kdot_lamL]

/-- The direction weight: `s_σ(b)` if `σ b = i`, else `0`. -/
def wd (σ : PointSym) (i b : Dir) : ℝ := if σ.1 b = i then Lib.LatticeSym.sg σ (0, b) else 0

variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}
variable (d : AdmissibleData N c C Cj L α H) {ι : Type} [Fintype ι]
  (Xf : ι → Finset (Link (Torus L))) (κf : ι → ℝ)

/-- The symbol of the row, as a finite sum. -/
def symbE (i i' : Dir) (k : Dir → ℝ) : ℂ :=
  ∑ σ : PointSym, ∑ a : ι, ∑ e₀ : Link (Torus L),
    if e₀ ∈ Xf a then (κf a : ℂ) * ∑ e, ∑ e', ((wd σ i e.2 * wd σ i' e'.2 * hX d (Xf a) e e' : ℝ) : ℂ) *
      ewave k (dlt σ e₀ e e') else 0

theorem tsum_point (G : ℝ) (σ : PointSym) (e₀ e e' : Link (Torus L)) (i' : Dir) (k : Dir → ℝ) :
    ∑' z : Pt ℤ, ((G * lamC σ e₀ (y0 σ e₀ e) (z, i') e' : ℝ) : ℂ) * ewave k z =
      ((G * wd σ i' e'.2 : ℝ) : ℂ) * ewave k (dlt σ e₀ e e') := by
  rw [tsum_eq_single (dlt σ e₀ e e') fun z hz => by
    rw [lamC_y0_ne σ e₀ e e' z i' hz, mul_zero, Complex.ofReal_zero, zero_mul]]
  rw [lamC_y0_dlt]
  rfl

theorem summable_point (G : ℝ) (σ : PointSym) (e₀ e e' : Link (Torus L)) (i' : Dir) (k : Dir → ℝ) :
    Summable fun z : Pt ℤ => ((G * lamC σ e₀ (y0 σ e₀ e) (z, i') e' : ℝ) : ℂ) * ewave k z :=
  summable_single _ (dlt σ e₀ e e') fun z hz => by
    rw [lamC_y0_ne σ e₀ e e' z i' hz, mul_zero, Complex.ofReal_zero, zero_mul]

theorem tsum_inner (c0 : ℝ) (X : Finset (Link (Torus L))) (σ : PointSym) (e₀ e : Link (Torus L))
    (i i' : Dir) (k : Dir → ℝ) :
    ∑' z : Pt ℤ, ∑ e', ((c0 * lamC σ e₀ (y0 σ e₀ e) ((0 : Pt ℤ), i) e * hX d X e e' *
      lamC σ e₀ (y0 σ e₀ e) (z, i') e' : ℝ) : ℂ) * ewave k z =
    ∑ e', ((c0 * lamC σ e₀ (y0 σ e₀ e) ((0 : Pt ℤ), i) e * hX d X e e' * wd σ i' e'.2 : ℝ) : ℂ) *
      ewave k (dlt σ e₀ e e') := by
  rw [Summable.tsum_finsetSum fun e' _ => summable_point _ σ e₀ e e' i' k]
  exact Finset.sum_congr rfl fun e' _ => tsum_point _ σ e₀ e e' i' k

/-- The row as a sum of point masses. -/
theorem rowE_eq (i i' : Dir) (z : Pt ℤ) :
    rowE d Xf κf i i' z = ∑ σ : PointSym, ∑ a : ι, ∑ e₀ : Link (Torus L), ∑ e, ∑ e',
      ((if e₀ ∈ Xf a then κf a else 0) * lamC σ e₀ (y0 σ e₀ e) ((0 : Pt ℤ), i) e * hX d (Xf a) e e') *
        lamC σ e₀ (y0 σ e₀ e) (z, i') e' := by
  unfold rowE
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun e₀ _ => ?_
  split_ifs with he
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    ring
  · simp

theorem symbol_rowE (i i' : Dir) (k : Dir → ℝ) :
    ∑' z : Pt ℤ, (rowE d Xf κf i i' z : ℂ) * ewave k z = symbE d Xf κf i i' k := by
  simp only [rowE_eq, Complex.ofReal_sum, Finset.sum_mul]
  have hs : ∀ σ a e₀ e e', Summable fun z : Pt ℤ =>
      (((if e₀ ∈ Xf a then κf a else 0) * lamC σ e₀ (y0 σ e₀ e) ((0 : Pt ℤ), i) e * hX d (Xf a) e e' *
        lamC σ e₀ (y0 σ e₀ e) (z, i') e' : ℝ) : ℂ) * ewave k z := by
    intro σ a e₀ e e'
    exact summable_point _ σ e₀ e e' i' k
  rw [Summable.tsum_finsetSum fun σ _ => summable_sum fun a _ => summable_sum fun e₀ _ =>
    summable_sum fun e _ => summable_sum fun e' _ => hs σ a e₀ e e']
  unfold symbE
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Summable.tsum_finsetSum fun a _ => summable_sum fun e₀ _ =>
    summable_sum fun e _ => summable_sum fun e' _ => hs σ a e₀ e e']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Summable.tsum_finsetSum fun e₀ _ => summable_sum fun e _ => summable_sum fun e' _ => hs σ a e₀ e e']
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  rw [Summable.tsum_finsetSum fun e _ => summable_sum fun e' _ => hs σ a e₀ e e']
  simp only [tsum_inner]
  split_ifs with he
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [lamC_y0_zero]
    unfold wd
    push_cast
    ring
  · simp

end YMFlow.M2.Proofs.TorusMoment
