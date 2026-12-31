module

public import SigmaModel.Statements.Excess.Rectangle
public import SigmaModel.Statements.Loc.Pressure
public import SigmaModel.Proofs.Excess.Window.Comparison
public import SigmaModel.Proofs.Excess.Window.Scale

/-! CountBoundedWindow, the bounded pressure window (L6204–L6207, L7314–L7317). -/

public section

open Filter

namespace SigmaModel

namespace CountWindow

private theorem area_bound {r d b l t w : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hb : 0 < b)
    (hl : d * r / 2 ≤ l) (hw : 0 ≤ w)
    (ht' : t ≤ 2 * b * r) (hw' : w ≤ 2 * b * r) :
    t * w / l ^ 2 ≤ (4 * b / d) ^ 2 := by
  have hlpos : 0 < l := (by positivity : 0 < d * r / 2).trans_le hl
  have hratio (x : ℝ) (hx : x ≤ 2 * b * r) : x / l ≤ 4 * b / d := by
    apply (div_le_iff₀ hlpos).2
    calc
      x ≤ 2 * b * r := hx
      _ = (4 * b / d) * (d * r / 2) := by field_simp; ring
      _ ≤ (4 * b / d) * l := mul_le_mul_of_nonneg_left hl (by positivity)
  rw [show t * w / l ^ 2 = (t / l) * (w / l) by ring, pow_two]
  exact mul_le_mul (hratio t ht') (hratio w hw') (by positivity) (by positivity)

end CountWindow

theorem CountBoundedWindow.proof_of (hsquare : LocSquareExcess.Stmt) :
    CountBoundedWindow.Stmt := by
  intro n hn a b ha hab
  obtain ⟨C, B₀, hC, hB₀, hsq⟩ := hsquare n hn
  let d := min (a / 4) (Real.exp (-logLength n B₀))
  have hd : 0 < d := lt_min (by positivity) (Real.exp_pos _)
  have hda : d ≤ a / 4 := min_le_left _ _
  have hb : 0 < b := ha.trans_le hab
  have hbranch : (2 * Real.pi)⁻¹ ≤ B₀ :=
    (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])).trans hB₀.le
  obtain ⟨M, hM, hscale⟩ := CountWindow.floor_scale_remaining hn hd hbranch (min_le_right _ _)
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.mp hscale
  let K := ((n : ℝ) - 1) / 2 * Real.log M + C
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hncoef : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith
  have hK : 0 < K := by
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg hncoef (Real.log_nonneg (hB₀.le.trans hM))) hC
  refine ⟨(4 * b / d) ^ 2 * K, max 1 β₁, by positivity, by positivity, ?_⟩
  intro β p hβ hp R hRlo hRhi t w _ _ ht hw htlo hthi hwlo hwhi
  have hβpos : 0 < β := zero_lt_one.trans_le ((le_max_left _ _).trans hβ)
  have hr : 0 < rBeta n β := Real.exp_pos _
  let l := ⌊d * rBeta n β⌋₊
  obtain ⟨hl, hlo, hhi, B, hB, hBmin, hBmax⟩ := hβ₁ β ((le_max_right _ _).trans hβ)
  have : NeZero l := ⟨by omega⟩
  have hsmall : (l : ℝ) ≤ (R : ℝ) / 4 := by
    have h := mul_le_mul_of_nonneg_right hda hr.le
    linarith
  have hlt : l ≤ t := by exact_mod_cast hsmall.trans htlo
  have hlw : l ≤ w := by exact_mod_cast hsmall.trans hwlo
  have hlsq : excess n β p l l ≤ K := by
    refine (hsq β p hp l hl B hB hBmin).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans (hB₀.trans_le hBmin)) hBmax) hncoef) le_rfl
  have hthi' : (t : ℝ) ≤ 2 * b * rBeta n β := by
    have h : (t : ℝ) ≤ 2 * R := by exact_mod_cast hthi
    linarith
  have hwhi' : (w : ℝ) ≤ 2 * b * rBeta n β := by
    have h : (w : ℝ) ≤ 2 * R := by exact_mod_cast hwhi
    linarith
  have harea := CountWindow.area_bound hr hd hb hlo
    (Nat.cast_nonneg w) hthi' hwhi'
  refine ⟨(LocRectanglePressure.proof n hn β p hβpos hp t w ht hw).1, ?_⟩
  calc
    excess n β p t w ≤ ((t : ℝ) * w / ((l : ℝ) * l)) * excess n β p l l :=
      CountWindow.excess_le hn hβpos hp hl hl hlt hlw
    _ ≤ ((t : ℝ) * w / (l : ℝ) ^ 2) * K := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hlsq (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right harea hK.le

end SigmaModel
