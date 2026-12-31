module

public import SigmaModel.Statements.Spin.Harmonic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Paths for the deterministic part of SpinValue.Stmt

The shrinking graph-chart path and its tangent velocity, L3400–L3404.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinValuePath

noncomputable section

/-- The height over a tangent vector of squared norm `a` after scaling by `t`. -/
def height (a t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2 * a)

private theorem height_lower {a t : ℝ} (ha : a ≤ 1 / 4) (ht : t ∈ Set.Icc 0 1) :
    1 / 2 ≤ height a t := by
  have ht₂ : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hprod := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
  unfold height
  rw [Real.le_sqrt (by norm_num) (by linarith : 0 ≤ 1 - t ^ 2 * a)]
  linarith

end
private theorem height_sq {a t : ℝ} (ha : a ≤ 1 / 4) (ht : t ∈ Set.Icc 0 1) :
    height a t ^ 2 = 1 - t ^ 2 * a := by
  have ht₂ : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hprod := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
  exact Real.sq_sqrt (by linarith)

private theorem height_diff_le {a b t : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 4) (hb : 0 ≤ b) (hb' : b ≤ 1 / 4)
    (ht : t ∈ Set.Icc 0 1) :
    |height a t - height b t| ≤ |height a 1 - height b 1| := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have ht₂ : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have mono (c : ℝ) (hc : 0 ≤ c) : height c 1 ≤ height c t := by
    apply Real.sqrt_le_sqrt
    simpa using sub_le_sub_left (mul_le_mul_of_nonneg_right ht₂ hc) 1
  have rationalize {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
      |height a s - height b s| * (height a s + height b s) = s ^ 2 * |b - a| := by
    rw [← abs_of_nonneg (show 0 ≤ height a s + height b s from by
      linarith [height_lower ha' hs, height_lower hb' hs]), ← abs_mul]
    rw [show (height a s - height b s) * (height a s + height b s) = s ^ 2 * (b - a) by
      linarith only [height_sq ha' hs, height_sq hb' hs]]
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
  apply le_of_mul_le_mul_right (a := height a t + height b t) _
    (by linarith [height_lower ha' ht, height_lower hb' ht] : 0 < height a t + height b t)
  calc
    _ = t ^ 2 * |b - a| := rationalize ht
    _ ≤ 1 ^ 2 * |b - a| :=
      mul_le_mul_of_nonneg_right (by simpa only [one_pow] using ht₂) (abs_nonneg _)
    _ = |height a 1 - height b 1| * (height a 1 + height b 1) := (rationalize h1).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mono a ha) (mono b hb)) (abs_nonneg _)

section

variable {n : ℕ} (e : Amb n)

/-- Graph-chart ray, using an ambient vector in the tangent plane. -/
noncomputable def ray (z : Amb n) (t : ℝ) : Amb n :=
  height (‖z‖ ^ 2) t • e + t • z

/-- The velocity of the graph-chart ray. -/
noncomputable def velocity (z : Amb n) (t : ℝ) : Amb n :=
  (-(t * ‖z‖ ^ 2) / height (‖z‖ ^ 2) t) • e + z

private theorem norm_sq_split (he : ‖e‖ = 1) {z : Amb n} (hz : inner ℝ e z = 0) (c : ℝ) :
    ‖c • e + z‖ ^ 2 = c ^ 2 + ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, hz, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

end

theorem norm_ray {n : ℕ} {e z : Amb n} (he : ‖e‖ = 1)
    (hz : inner ℝ e z = 0) (hcap : ‖z‖ ≤ 1 / 2) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ‖ray e z t‖ = 1 := by
  have hs : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have h := norm_sq_split e he (z := t • z) (by rw [real_inner_smul_right, hz, mul_zero])
    (height (‖z‖ ^ 2) t)
  rw [height_sq hs ht, norm_smul, Real.norm_of_nonneg ht.1, mul_pow] at h
  change ‖ray e z t‖ ^ 2 = _ at h
  nlinarith [norm_nonneg (ray e z t)]

theorem ray_contract {n : ℕ} {e z w : Amb n} (he : ‖e‖ = 1)
    (hz : inner ℝ e z = 0) (hw : inner ℝ e w = 0)
    (hz' : ‖z‖ ≤ 1 / 2) (hw' : ‖w‖ ≤ 1 / 2) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ‖ray e z t - ray e w t‖ ≤ ‖ray e z 1 - ray e w 1‖ := by
  have hsplit (s : ℝ) (hs : 0 ≤ s) :
      ‖ray e z s - ray e w s‖ ^ 2 =
        (height (‖z‖ ^ 2) s - height (‖w‖ ^ 2) s) ^ 2 + s ^ 2 * ‖z - w‖ ^ 2 := by
    have hzws : inner ℝ e (s • (z - w)) = 0 := by
      rw [real_inner_smul_right, inner_sub_right, hz, hw, sub_zero, mul_zero]
    unfold ray
    rw [add_sub_add_comm, ← sub_smul, ← smul_sub, norm_sq_split e he hzws,
      norm_smul, Real.norm_of_nonneg hs, mul_pow]
  have hs₀ : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have hs₁ : ‖w‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg w]
  have hd := sq_le_sq.mpr (height_diff_le (sq_nonneg _) hs₀ (sq_nonneg _) hs₁ ht)
  have ht₂ : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hsplit t ht.1, hsplit 1 zero_le_one]
  exact add_le_add hd (mul_le_mul_of_nonneg_right (by simpa only [one_pow] using ht₂) (sq_nonneg _))

theorem hasDerivAt_ray {n : ℕ} {e z : Amb n} (hz : ‖z‖ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasDerivAt (ray e z) (velocity e z t) t := by
  have hsq : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have hpos : 0 < 1 - t ^ 2 * ‖z‖ ^ 2 := by
    rw [← height_sq hsq ht]
    exact sq_pos_of_pos (by linarith [height_lower hsq ht])
  have hd : HasDerivAt (height (‖z‖ ^ 2))
      (-(t * ‖z‖ ^ 2) / height (‖z‖ ^ 2) t) t := by
    have hinner : HasDerivAt (fun s : ℝ => 1 - s ^ 2 * ‖z‖ ^ 2)
        (-(2 * t * ‖z‖ ^ 2)) t := by
      simpa [id] using
        ((((hasDerivAt_id t).pow 2).mul_const (‖z‖ ^ 2)).const_sub 1)
    have h := (Real.hasDerivAt_sqrt hpos.ne').comp t hinner
    change HasDerivAt (height (‖z‖ ^ 2)) _ t at h
    apply h.congr_deriv
    have hs := (Real.sqrt_pos_of_pos hpos).ne'
    dsimp [height]
    field_simp [hs]
  exact ((hd.smul_const e).add ((hasDerivAt_id t).smul_const z)).congr_deriv
    (by simp [velocity])

theorem velocity_tangent {n : ℕ} {e z : Amb n} (he : ‖e‖ = 1)
    (hz : inner ℝ e z = 0) (hcap : ‖z‖ ≤ 1 / 2) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    inner ℝ (ray e z t) (velocity e z t) = 0 := by
  have hs : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have hp : height (‖z‖ ^ 2) t ≠ 0 := by linarith [height_lower hs ht]
  have hzr : inner ℝ z e = 0 := by rw [real_inner_comm]; exact hz
  simp only [ray, velocity, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one, hz, hzr, mul_zero,
    zero_add, add_zero]
  field_simp
  ring

theorem velocity_le {n : ℕ} {e z : Amb n} (he : ‖e‖ = 1)
    (hz : ‖z‖ ≤ 1 / 2) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ‖velocity e z t‖ ≤ 2 * ‖z‖ := by
  have hsq : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have hh := height_lower hsq ht
  have hp : 0 < height (‖z‖ ^ 2) t := by linarith
  have hd : t * ‖z‖ ^ 2 / height (‖z‖ ^ 2) t ≤ ‖z‖ := by
    refine (div_le_iff₀ hp).mpr ?_
    calc
      _ ≤ 1 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        exact (pow_two ‖z‖).trans_le
          (mul_le_mul_of_nonneg_left (hz.trans hh) (norm_nonneg _))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg
    (div_nonneg (mul_nonneg ht.1 (sq_nonneg _)) hp.le)]
  linarith

theorem project_cap {n : ℕ} (e v : Sph n) (hcap : ‖(v : Amb n) - e‖ ≤ 1 / 2) :
    let z := Bg.spinProj (e : Amb n) (v : Amb n)
    inner ℝ (e : Amb n) z = 0 ∧ ‖z‖ ≤ ‖(v : Amb n) - e‖ ∧
      ray (e : Amb n) z 1 = (v : Amb n) := by
  let c := inner ℝ (e : Amb n) (v : Amb n)
  let z := Bg.spinProj (e : Amb n) (v : Amb n)
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hv : ‖(v : Amb n)‖ = 1 := by simp
  have hz : inner ℝ (e : Amb n) z = 0 := by
    simp [z, Bg.spinProj, inner_sub_right, real_inner_smul_right, he]
  have hsum : c • (e : Amb n) + z = v := by
    change c • (e : Amb n) + ((v : Amb n) - c • (e : Amb n)) = v
    abel
  have hunit := norm_sq_split (e : Amb n) he hz c
  rw [hsum, hv, one_pow] at hunit
  have hd : (c - 1) • (e : Amb n) + z = (v : Amb n) - e := by
    rw [sub_smul, one_smul, sub_add_eq_add_sub, hsum]
  have hdist := norm_sq_split (e : Amb n) he hz (c - 1)
  rw [hd] at hdist
  have hnorm : ‖z‖ ≤ ‖(v : Amb n) - e‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [sq_nonneg (c - 1)]
  have hpos : 0 ≤ c := by
    have hh : ‖(v : Amb n) - e‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcap 2
    by_contra! hc
    nlinarith [sq_nonneg c, sq_nonneg ‖z‖]
  have hheight : height (‖z‖ ^ 2) 1 = c := by
    unfold height
    rw [one_pow, one_mul, show 1 - ‖z‖ ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hpos]
  refine ⟨hz, hnorm, ?_⟩
  rw [ray, hheight, one_smul, hsum]

theorem ray_zero {n : ℕ} (e z : Amb n) : ray e z 0 = e := by
  simp [ray, height]

end SigmaModel.SpinValuePath
