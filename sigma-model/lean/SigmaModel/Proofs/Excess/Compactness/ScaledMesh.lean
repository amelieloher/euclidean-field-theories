module

public import SigmaModel.Statements.Excess.Limits
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Algebra.Order.Floor.Ring

/-! The local slope estimate `CountScaledMesh` from L7125–L7126. -/

public section

open Set

namespace SigmaModel
namespace CountScaledMesh

private theorem convex_abs_sub_le {f : ℝ → ℝ} {l r B δ x y : ℝ}
    (hf : ConvexOn ℝ (Icc l r) f)
    (hB : ∀ z ∈ Icc l r, 0 ≤ f z ∧ f z ≤ B)
    (hδ : 0 < δ) (hx : x ∈ Icc (l + δ) (r - δ))
    (hy : y ∈ Icc (l + δ) (r - δ)) :
    |f x - f y| ≤ (B / δ) * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (f x), abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have hx' : x ∈ Icc l r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y ∈ Icc l r := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hl : l < x := by linarith [hx.1]
  have hr : y < r := by linarith [hy.2]
  have hl' : l ∈ Icc l r := ⟨le_rfl, hx'.1.trans hx'.2⟩
  have hr' : r ∈ Icc l r := ⟨hx'.1.trans hx'.2, le_rfl⟩
  have hB₀ := (hB x hx').1.trans (hB x hx').2
  have hlo : -B / δ ≤ (f y - f x) / (y - x) := calc
    _ ≤ -B / (x - l) :=
      by
        rw [neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left hB₀ hδ (by linarith [hx.1]))
    _ ≤ (f x - f l) / (x - l) :=
      div_le_div_of_nonneg_right (by linarith [(hB x hx').1, (hB l hl').2]) (by linarith)
    _ ≤ _ := hf.slope_mono_adjacent hl' hy' hl hxy
  have hhi : (f y - f x) / (y - x) ≤ B / δ := calc
    _ ≤ (f r - f y) / (r - y) := hf.slope_mono_adjacent hx' hr' hxy hr
    _ ≤ B / (r - y) :=
      div_le_div_of_nonneg_right (by linarith [(hB y hy').1, (hB r hr').2]) (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_left hB₀ hδ (by linarith [hy.2])
  rw [abs_sub_comm (f x), abs_sub_comm x, abs_of_pos (sub_pos.mpr hxy), abs_le]
  exact ⟨by simpa only [neg_div, neg_mul] using (le_div_iff₀ (sub_pos.mpr hxy)).mp hlo,
    (div_le_iff₀ (sub_pos.mpr hxy)).mp hhi⟩

private theorem time_abs_sub_le {s C : ℝ} {h : ℕ} {g : ℝ → ℕ → ℝ}
    {l r δ t t' : ℝ} {w : ℕ} (hs : 0 < s) (hC : 0 ≤ C)
    (hh : 0 < (h : ℝ)) (hcut : 3 ≤ s * h) (hl : s ≤ l) (hδ : 0 < δ)
    (hmesh : CountMesh g)
    (hbound : ∀ (u : ℝ) (v : ℕ), 2 ≤ u → 3 ≤ v → s * h ≤ u → s * h ≤ v →
      0 ≤ g u v ∧ g u v ≤ C * u * v / (h : ℝ) ^ 2)
    (hw : (w : ℝ) / h ∈ Icc l r)
    (ht : t / h ∈ Icc (l + δ) (r - δ)) (ht' : t' / h ∈ Icc (l + δ) (r - δ)) :
    |g t w - g t' w| ≤ (C * r * r / δ) * |t / h - t' / h| := by
  let f : ℝ → ℝ := fun z => g (z * h) w
  have hsw : s * h ≤ w := (le_div_iff₀ hh).mp (hl.trans hw.1)
  have hw₃ : 3 ≤ w := by exact_mod_cast hcut.trans hsw
  have hscaled (z : ℝ) (hz : z ∈ Icc l r) : s * h ≤ z * h :=
    mul_le_mul_of_nonneg_right (hl.trans hz.1) hh.le
  have hlegal (z : ℝ) (hz : z ∈ Icc l r) : z * h ∈ Ici (2 : ℝ) :=
    (by norm_num : (2 : ℝ) ≤ 3).trans (hcut.trans (hscaled z hz))
  have hf : ConvexOn ℝ (Icc l r) f := by
    refine ⟨convex_Icc l r, ?_⟩
    intro x hx y hy p q hp hq hpq
    have hc := (hmesh.1 w hw₃).1.2 (hlegal x hx) (hlegal y hy) hp hq hpq
    simpa only [f, smul_eq_mul, add_mul, mul_assoc] using hc
  have hfBound (z : ℝ) (hz : z ∈ Icc l r) : 0 ≤ f z ∧ f z ≤ C * r * r := by
    obtain ⟨h₀, h₁⟩ := hbound (z * h) w (hlegal z hz) hw₃ (hscaled z hz) hsw
    refine ⟨h₀, h₁.trans ?_⟩
    calc
      _ = C * z * ((w : ℝ) / h) := by field_simp
      _ ≤ C * r * r :=
        mul_le_mul (mul_le_mul_of_nonneg_left hz.2 hC) hw.2 (by positivity)
          (mul_nonneg hC (hs.le.trans (hl.trans (hz.1.trans hz.2))))
  simpa only [f, div_mul_cancel₀ _ hh.ne'] using convex_abs_sub_le hf hfBound hδ ht ht'

/-- Rounding a scaled coordinate upwards changes it by less than one mesh step. -/
theorem scaled_ceil_bounds {x H : ℝ} (hx : 0 ≤ x) (hH : 0 < H) :
    x ≤ (⌈x * H⌉₊ : ℝ) / H ∧ (⌈x * H⌉₊ : ℝ) / H < x + 1 / H := by
  refine ⟨(le_div_iff₀ hH).2 (Nat.le_ceil _), (div_lt_iff₀ hH).2 ?_⟩
  rw [add_mul, div_mul_cancel₀ _ hH.ne']
  exact Nat.ceil_lt_add_one_of_gt_neg_one (by linarith [mul_nonneg hx hH.le])

end CountScaledMesh

open CountScaledMesh in
theorem CountScaledMesh.proof : CountScaledMesh.Stmt := by
  intro s C a b hs hC hsa hab
  let δ := (a - s) / 2
  let l := s + δ
  let r := b + 1 + δ
  let K := C * r * r / δ
  have hδ : 0 < δ := half_pos (sub_pos.mpr hsa)
  have hb : 0 < b := (hs.trans hsa).trans_le hab
  have hK : 0 < K := by dsimp [K, r]; positivity
  obtain ⟨h₀, hh₀⟩ := exists_nat_ge (3 / s + 1)
  have hh₀pos : 0 < h₀ := by
    exact_mod_cast (show 0 < (h₀ : ℝ) from (by positivity : 0 < 3 / s + 1).trans_le hh₀)
  refine ⟨2 * K, by positivity, h₀, hh₀pos, ?_⟩
  intro h g hh₀h hmesh hbound t t' w w' _ _ hw hw' ht ht' hws hws'
  have hh : 0 < (h : ℝ) := by exact_mod_cast hh₀pos.trans_le hh₀h
  have hhlarge : 3 / s + 1 ≤ (h : ℝ) := hh₀.trans (by exact_mod_cast hh₀h)
  have hcut : 3 ≤ s * h := by
    rw [mul_comm]
    exact (div_le_iff₀ hs).mp (by linarith)
  have hstep : 1 / (h : ℝ) ≤ 1 := by
    have hone : (1 : ℝ) ≤ h := by exact_mod_cast (hh₀pos.trans_le hh₀h : 1 ≤ h)
    exact (div_le_iff₀ hh).2 (by simpa only [one_mul] using hone)
  have hl : s ≤ l := by dsimp [l]; linarith
  have hinner {z : ℝ} (hz : z ∈ Icc a b) : z ∈ Icc a (b + 1) :=
    ⟨hz.1, by linarith [hz.2]⟩
  have htime {u v : ℝ} {j : ℕ} (hu : u / h ∈ Icc a (b + 1))
      (hv : v / h ∈ Icc a (b + 1)) (hj : (j : ℝ) / h ∈ Icc a (b + 1)) :
      |g u j - g v j| ≤ K * |u / h - v / h| := by
    have hlo : l + δ = a := by dsimp [l, δ]; ring
    have hhi : r - δ = b + 1 := by dsimp [r]; ring
    have hj' : (j : ℝ) / h ∈ Icc l r := ⟨by linarith [hj.1], by linarith [hj.2]⟩
    exact time_abs_sub_le hs hC.le hh hcut hl hδ hmesh hbound hj'
      (by rwa [hlo, hhi]) (by rwa [hlo, hhi])
  let k : ℕ := ⌈t'⌉₊
  have hk : t' / h ≤ (k : ℝ) / h ∧ (k : ℝ) / h < t' / h + 1 / h := by
    simpa only [k, div_mul_cancel₀ _ hh.ne'] using
      scaled_ceil_bounds (hs.le.trans (hsa.le.trans ht'.1)) hh
  have hks : (k : ℝ) / h ∈ Icc a (b + 1) :=
    ⟨ht'.1.trans hk.1, by linarith [ht'.2, hk.2]⟩
  have hk₃ : 3 ≤ k := by
    have := (le_div_iff₀ hh).mp (hsa.le.trans hks.1)
    exact_mod_cast hcut.trans this
  have hround : |(k : ℝ) / h - t' / h| ≤ 1 / h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hk.1)]
    linarith [hk.2]
  have hdist : |t / h - (k : ℝ) / h| ≤ |t / h - t' / h| + 1 / h := calc
    _ ≤ |t / h - t' / h| + |t' / h - (k : ℝ) / h| := abs_sub_le ..
    _ ≤ _ := add_le_add le_rfl ((abs_sub_comm _ _).le.trans hround)
  have hwidth : |g k w - g k w'| ≤ K * |(w : ℝ) / h - (w' : ℝ) / h| := by
    rw [hmesh.2.1 k w hk₃ hw, hmesh.2.1 k w' hk₃ hw']
    exact htime (hinner hws) (hinner hws') hks
  have hfirst := (htime (hinner ht) hks (hinner hws)).trans
    (mul_le_mul_of_nonneg_left hdist hK.le)
  have hlast := (htime hks (hinner ht') (hinner hws')).trans
    (mul_le_mul_of_nonneg_left hround hK.le)
  calc
    _ ≤ |g t w - g k w| + (|g k w - g k w'| + |g k w' - g t' w'|) :=
      (abs_sub_le ..).trans (add_le_add le_rfl (abs_sub_le ..))
    _ ≤ K * (|t / h - t' / h| + 1 / h) +
        (K * |(w : ℝ) / h - (w' : ℝ) / h| + K * (1 / h)) :=
      add_le_add hfirst (add_le_add hwidth hlast)
    _ ≤ _ := by
      nlinarith only [mul_nonneg hK.le (abs_nonneg (t / h - t' / h)),
        mul_nonneg hK.le (abs_nonneg ((w : ℝ) / h - (w' : ℝ) / h))]

end SigmaModel
