module

public import KPZ.Proofs.Sec11.Kernels.Scale
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Quadratic confinement and attainment at a single cut. -/

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace KPZ.KernelEstimates

variable {Cw : ℝ} {η : Mollifier}

private theorem chord_cost (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y z : Plane) :
    let w := x + (a / (a + b)) • (y - x)
    ‖z - x‖ ^ 2 / (2 * a) + ‖z - y‖ ^ 2 / (2 * b) =
      ‖w - x‖ ^ 2 / (2 * a) + ‖w - y‖ ^ 2 / (2 * b) +
        ((a + b) / (2 * a * b)) * ‖z - w‖ ^ 2 := by
  dsimp only
  let w := x + (a / (a + b)) • (y - x)
  change ‖z - x‖ ^ 2 / (2 * a) + ‖z - y‖ ^ 2 / (2 * b) =
    ‖w - x‖ ^ 2 / (2 * a) + ‖w - y‖ ^ 2 / (2 * b) +
      ((a + b) / (2 * a * b)) * ‖z - w‖ ^ 2
  have he (v : Plane) : z - v = (z - w) + (w - v) := by abel
  have hwx : w - x = (a / (a + b)) • (y - x) := by dsimp [w]; abel
  have hwy : w - y = -(b / (a + b)) • (y - x) := by
    have hh : -(b / (a + b)) + 1 = a / (a + b) := by field_simp; ring
    rw [show -(b / (a + b)) = a / (a + b) - 1 by linarith, sub_smul, one_smul]
    dsimp [w]
    abel
  conv_lhs => rw [he x, he y, norm_add_sq_real, norm_add_sq_real]
  simp only [real_inner_smul_right, hwx, hwy]
  generalize ‖z - w‖ ^ 2 = E
  generalize ‖(a / (a + b)) • (y - x)‖ ^ 2 = F
  generalize ‖(-(b / (a + b))) • (y - x)‖ ^ 2 = H
  generalize inner ℝ (z - w) (y - x) = I
  field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
  ring

private theorem chord_norm (a b : ℝ) (ha : 0 < a) (hb : 0 < b) {M : ℝ}
    {x y : Plane} (hx : ‖x‖ < M) (hy : ‖y‖ < M) :
    ‖x + (a / (a + b)) • (y - x)‖ < M := by
  have hp : a + b ≠ 0 := (add_pos ha hb).ne'
  have he : b / (a + b) + a / (a + b) = 1 := by rw [← add_div, add_comm b a, div_self hp]
  have hw : x + (a / (a + b)) • (y - x) =
      (b / (a + b)) • x + (a / (a + b)) • y := by
    have hsplit : (b / (a + b)) • x + (a / (a + b)) • x = x := by
      rw [← add_smul, he, one_smul]
    rw [smul_sub]
    calc
      _ = (x - (a / (a + b)) • x) + (a / (a + b)) • y := by abel
      _ = _ := by rw [sub_eq_iff_eq_add.2 hsplit.symm]
  rw [hw]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos hb (add_pos ha hb)), abs_of_pos (div_pos ha (add_pos ha hb))]
  calc
    _ < (b / (a + b)) * M + (a / (a + b)) * M :=
      add_lt_add (mul_lt_mul_of_pos_left hx (div_pos hb (add_pos ha hb)))
        (mul_lt_mul_of_pos_left hy (div_pos ha (add_pos ha hb)))
    _ = M := by rw [← add_mul, he, one_mul]

public theorem weighted_pointwise {g : Plane → Plane → ℝ} {α V : ℝ}
    (hV : 0 ≤ V) (hg : weightedGain α g ≤ ENNReal.ofReal V) (x y : Plane) :
    |g x y| ≤ V * (1 + ‖x‖ + ‖y‖) ^ α := by
  let q := (1 + ‖x‖ + ‖y‖) ^ α
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).1
  apply (ENNReal.ofReal_le_ofReal_iff hV).1
  exact (le_iSup_of_le x (le_iSup (fun y => ENNReal.ofReal
    (|g x y| / (1 + ‖x‖ + ‖y‖) ^ α)) y)).trans hg

public theorem cut_confinement (W : KernelScale Cw) {s u t M V α : ℝ} {ω : W.Ω}
    (hs : s < u) (ht : u < t) (hM : 1 ≤ M) (hV : 0 ≤ V) (hα : α ≤ 1)
    (h₁ : weightedGain α (fun x z => W.gain η s u x z ω) ≤ ENNReal.ofReal V)
    (h₂ : weightedGain α (fun z y => W.gain η u t z y ω) ≤ ENNReal.ofReal V)
    {x y : Plane} (hx : ‖x‖ < M) (hy : ‖y‖ < M) :
    let a := u - s
    let b := t - u
    let w := x + (a / (a + b)) • (y - x)
    let κ := (a + b) / (2 * a * b)
    let N := 1 + 20 * (t - s) * M * V
    let f := fun z => W.landscape η s u x z ω + W.landscape η u t z y ω
    ‖w‖ < M ∧ 0 < κ ∧ 1 ≤ N ∧
      ∀ z, N ≤ ‖z - w‖ → f z ≤ f w - (κ / 2) * ‖z - w‖ ^ 2 := by
  let a := u - s
  let b := t - u
  let w := x + (a / (a + b)) • (y - x)
  let κ := (a + b) / (2 * a * b)
  let N := 1 + 20 * (t - s) * M * V
  have ha : 0 < a := sub_pos.2 hs
  have hb : 0 < b := sub_pos.2 ht
  have hw : ‖w‖ < M := chord_norm a b ha hb hx hy
  have hκ : 0 < κ := div_pos (add_pos ha hb) (by positivity)
  have hts : 0 < t - s := sub_pos.2 (hs.trans ht)
  have hN : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  refine ⟨hw, hκ, hN, fun z hz => ?_⟩
  let R := ‖z - w‖
  have hR : 1 ≤ R := hN.trans hz
  have hzn : ‖z‖ ≤ M + R := by
    rw [show z = (z - w) + w by abel] at ⊢
    exact (norm_add_le _ _).trans (by dsimp only [R]; linarith)
  have hbnd (p q : Plane) (hpq : ‖p‖ + ‖q‖ ≤ 2 * M + R) (g : Plane → Plane → ℝ)
      (hg : weightedGain α g ≤ ENNReal.ofReal V) : |g p q| ≤ V * (1 + 2 * M + R) := by
    refine (weighted_pointwise hV hg p q).trans (mul_le_mul_of_nonneg_left ?_ hV)
    calc
      _ ≤ (1 + ‖p‖ + ‖q‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
        ((le_add_of_nonneg_right (norm_nonneg p)).trans (le_add_of_nonneg_right (norm_nonneg q))) hα
      _ ≤ _ := by rw [Real.rpow_one]; linarith
  have h₁z := hbnd x z (by linarith) _ h₁
  have h₂z := hbnd z y (by linarith) _ h₂
  have h₁w := hbnd x w (by linarith) _ h₁
  have h₂w := hbnd w y (by linarith) _ h₂
  have hc := chord_cost a b ha hb x y z
  change _ = _ + κ * R ^ 2 at hc
  have hκ' : 1 ≤ (κ / 2) * (t - s) := by
    dsimp [κ]
    rw [div_div, div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0 < 2 * a * b * 2 by positivity)).2
    have hs' : t - s = a + b := by dsimp [a, b]; ring
    rw [hs', one_mul]
    nlinarith [sq_nonneg (a - b)]
  have hcross : 4 * (V * (1 + 2 * M + R)) ≤ (κ / 2) * R ^ 2 := by
    have hlinear : 1 + 2 * M + R ≤ 4 * M * R := by
      nlinarith [mul_nonneg (sub_nonneg.2 hM) (sub_nonneg.2 hR)]
    have hmul := mul_le_mul_of_nonneg_left hlinear (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hV)
    have hlarge : 20 * (t - s) * M * V ≤ R := by
      change 1 + 20 * (t - s) * M * V ≤ R at hz
      linarith
    have hκ0 : 0 ≤ κ / 2 := by positivity
    have hMR : 0 ≤ M * V := mul_nonneg (zero_le_one.trans hM) hV
    have hu := mul_le_mul_of_nonneg_right hκ' (show 0 ≤ 20 * (M * V) * R by positivity)
    have hv := mul_le_mul_of_nonneg_left hlarge ((mul_nonneg hκ0 (zero_le_one.trans hR)))
    nlinarith only [hmul, hu, hv, mul_nonneg hMR (zero_le_one.trans hR)]
  have h₁z' := le_abs_self (W.gain η s u x z ω) |>.trans h₁z
  have h₂z' := le_abs_self (W.gain η u t z y ω) |>.trans h₂z
  have h₁w' := neg_abs_le (W.gain η s u x w ω)
  have h₂w' := neg_abs_le (W.gain η u t w y ω)
  unfold KernelScale.gain at h₁z' h₂z' h₁w' h₂w' h₁w h₂w
  rw [norm_sub_rev x z] at h₁z'
  rw [norm_sub_rev x w] at h₁w' h₁w
  change _ / (2 * a) + _ / (2 * b) = _ / (2 * a) + _ / (2 * b) + _ at hc
  change ‖z - x‖ ^ 2 / (2 * a) + ‖z - y‖ ^ 2 / (2 * b) =
    ‖w - x‖ ^ 2 / (2 * a) + ‖w - y‖ ^ 2 / (2 * b) + κ * R ^ 2 at hc
  change W.landscape η s u x z ω + W.landscape η u t z y ω ≤
    W.landscape η s u x w ω + W.landscape η u t w y ω - κ / 2 * R ^ 2
  dsimp [a, b] at hc
  nlinarith only [h₁z', h₂z', h₁w', h₂w', h₁w, h₂w, hc, hcross]

end KPZ.KernelEstimates
