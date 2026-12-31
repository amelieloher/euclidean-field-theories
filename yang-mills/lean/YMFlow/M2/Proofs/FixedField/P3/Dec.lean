module

public import YMFlow.M2.Proofs.FixedField.P3.Box
public import YMFlow.M2.Proofs.FixedField.P2.Fw
public import YMFlow.M2.Proofs.FixedField.P2.ZGauge
public import YMFlow.M2.Proofs.FixedField.P1.Trans
public import YMFlow.Lib.Resolvent.Resolvent10
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Critical.Critical11
public import YMFlow.Lib.Critical.XM3
public import YMFlow.Lib.Torus.Torus03

/-!
# l.fixedfield (i), helper: decay bounds for the torus limits

`summable_cell`: `Σ_h exp(-c|cell h - y|)` converges. `box_cell`: for a centred representative `h` of the fine
torus, `|cell h - y|` is at most the torus distance plus `2(1 + |y|)`. `abs_perKern_le`: the periodic kernel is
bounded by the weighted row sums.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

/-- **`Σ_h exp(-c|cell h - y|) < ∞`.** -/
theorem summable_cell {b : ℕ} (hb : 0 < b) {c : ℝ} (hc : 0 < c) (y : Pt ℤ) :
    Summable fun h : Link ℤ => Real.exp (-(c * pdist (cellZ b h.1) y)) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun h => ?_)
    ((YMFlow.Lib.Critical.summable_exp_link (div_pos hc hbR) (coarseZ b y)).mul_left (Real.exp (2 * c)))
  have h1 := P1.pdist_le_cellZ hb h.1 (coarseZ b y)
  rw [YMFlow.Lib.Critical.cellZ_coarseZ_m2 hb] at h1
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : c / b * pdist h.1 (coarseZ b y) ≤ c * pdist (cellZ b h.1) y + 2 * c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hbR]
    nlinarith
  linarith

/-- For a centred representative `x` of the fine torus, the coarse cell differs from `y` by at most
`L_c/2 + 1 + |y|` in each coordinate. -/
theorem box_cell {b : ℕ} (hb : 0 < b) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {x : Pt ℤ}
    (hx : Lib.Torus.lft (proj Lf x) = x) (y : Pt ℤ) (k : Dir) :
    2 * |cellZ b x k - y k| ≤ (Lc : ℤ) + 2 * ((1 + pdist y 0 : ℕ) : ℤ) := by
  have hbz : (0 : ℤ) < b := by exact_mod_cast hb
  have hB := cLiftPt_bound (proj Lf x) k
  rw [hx] at hB
  have hLf : ((Lf : ℕ) : ℤ) = (b : ℤ) * ((Lc : ℕ) : ℤ) := by rw [hL]; push_cast; ring
  rw [hLf] at hB
  set m := cellZ b x k with hm
  have h1 : (b : ℤ) * m ≤ x k := by simp only [hm, cellZ]; exact Int.mul_ediv_self_le hbz.ne'
  have h2 : x k < (b : ℤ) * m + b := by
    simp only [hm, cellZ]
    have := Int.lt_mul_ediv_self_add (x := x k) hbz
    linarith
  have h3 : 2 * m ≤ (Lc : ℤ) := by
    have : (b : ℤ) * (2 * m) ≤ (b : ℤ) * (Lc : ℤ) := by nlinarith
    exact le_of_mul_le_mul_left this hbz
  have h4 : -(Lc : ℤ) - 2 < 2 * m := by
    have : (b : ℤ) * (-(Lc : ℤ) - 2) < (b : ℤ) * (2 * m) := by nlinarith
    exact lt_of_mul_lt_mul_left this hbz.le
  have hy : |y k| ≤ (pdist y 0 : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast YMFlow.Lib.Series.natAbs_le_pdist_Scaling y k
  have hy' := abs_le.1 hy
  push_cast
  rcases abs_cases (m - y k) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rw [h5] <;> linarith [hy'.1, hy'.2]

/-- **Cell distances on `ℤ⁴` from torus distances** at centred representatives. -/
theorem pdist_cell_le {b : ℕ} (hb : 0 < b) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {x : Pt ℤ}
    (hx : Lib.Torus.lft (proj Lf x) = x) (y : Pt ℤ) :
    (pdist (cellZ b x) y : ℝ) ≤ pdist (cellT b Lc (proj Lf x)) (proj Lc y) + 2 * (1 + pdist y 0) := by
  have h := pdist_le_pdist_proj Lc (cellZ b x) y (1 + pdist y 0) (box_cell hb hL hx y)
  rw [YMFlow.Lib.Critical.cellT_proj hL]
  exact_mod_cast h

/-- **The periodic kernel is bounded by the weighted row sums.** -/
theorem abs_perKern_le {K : Kern} {ν S : ℝ} (hν : 0 ≤ ν) (hR : YMFlow.Lib.OneStep.WRow K ν S) (L : ℕ+)
    (e f : Link (Torus L)) : |perKern L L K e f| ≤ S := by
  rw [perKern_eq_tsum_translates]
  set φ : Pt ℤ → Link ℤ := fun v => (liftPt f.1 + (L : ℤ) • v, f.2) with hφ
  have hinj : Function.Injective φ := by
    intro v w h
    simp only [hφ, Prod.mk.injEq, add_right_inj] at h
    funext α
    have := congrFun h.1 α
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (by exact_mod_cast (PNat.ne_zero L)) this
  obtain ⟨hs, hsum⟩ := hR (liftLink e)
  have hw : ∀ e'', |K (liftLink e) e''| ≤ Real.exp (ν * ldist (liftLink e) e'') * |K (liftLink e) e''| :=
    fun e'' => le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
  have hs1 : Summable fun e'' => |K (liftLink e) e''| :=
    hs.of_nonneg_of_le (fun _ => abs_nonneg _) hw
  have hs2 : Summable fun v => |K (liftLink e) (φ v)| := hs1.comp_injective hinj
  calc |∑' v, K (liftLink e) (φ v)| ≤ ∑' v, |K (liftLink e) (φ v)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun v => K (liftLink e) (φ v))
          (by simpa [Real.norm_eq_abs] using hs2)
    _ ≤ ∑' e'', |K (liftLink e) e''| :=
        hs2.tsum_le_tsum_of_inj φ hinj (fun _ _ => abs_nonneg _) (fun _ => le_rfl) hs1
    _ ≤ ∑' e'', Real.exp (ν * ldist (liftLink e) e'') * |K (liftLink e) e''| :=
        hs1.tsum_le_tsum hw hs
    _ ≤ S := hsum

end YMFlow.M2.Proofs.FixedField.P3
