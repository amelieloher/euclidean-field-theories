module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Second-order interpolation and extrapolation on a compact interval (L3214–L3216). -/

public section

namespace SigmaModel

open Set

/-- A uniform second-order error for the two adjacent secants of a smooth function. -/
theorem adjacentSecant_error {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {l r : ℝ} (hI : Icc l r ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a d t : ℝ), 0 < d → a - d ∈ Icc l r →
      a + d ∈ Icc l r → a ≤ t → t ≤ a + d →
      let x := (t - a) / d
      |f t - ((1 - x) * f a + x * f (a + d))| ≤ C * d ^ 2 ∧
      |f t - ((1 + x) * f a - x * f (a - d))| ≤ C * d ^ 2 := by
  have hd₁ : ContDiffOn ℝ 1 (deriv f) U :=
    (contDiffOn_succ_iff_deriv_of_isOpen hU).mp hf |>.2.2
  have hd₂ : ContDiffOn ℝ 0 (deriv (deriv f)) U :=
    (contDiffOn_succ_iff_deriv_of_isOpen hU).mp hd₁ |>.2.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd₂.continuousOn.mono hI)
  let K := max M 0
  have hK : 0 ≤ K := le_max_right _ _
  have hLip (u v : ℝ) (hu : u ∈ Icc l r) (hv : v ∈ Icc l r) :
      |deriv f u - deriv f v| ≤ K * |u - v| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hd₁.differentiableOn (by norm_num) z (hI hz)).differentiableAt
          (hU.mem_nhds (hI hz)))
        (fun z hz => (hM z hz).trans (le_max_left _ _)) hv hu
  have hSlope (u v : ℝ) (hu : u ∈ Icc l r) (hv : v ∈ Icc l r) (huv : u < v) :
      ∃ z ∈ Ioo u v, deriv f z = (f v - f u) / (v - u) := by
    apply exists_deriv_eq_slope f huv
    · exact hf.continuousOn.mono (fun z hz => hI ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩)
    · exact (hf.differentiableOn (by norm_num)).mono
        (fun z hz => hI ⟨hu.1.trans hz.1.le, hz.2.le.trans hv.2⟩)
  refine ⟨2 * K + 1, by linarith, ?_⟩
  intro a d t hd hlr hrr hat hta x
  have ha : a ∈ Icc l r := ⟨by linarith [hlr.1], by linarith [hrr.2]⟩
  have ht : t ∈ Icc l r := ⟨ha.1.trans hat, hta.trans hrr.2⟩
  rcases hat.eq_or_lt with rfl | hat'
  · simp [x]
    positivity
  obtain ⟨z, hz, hze⟩ := hSlope a t ha ht hat'
  obtain ⟨v, hv, hve⟩ := hSlope a (a + d) ha hrr (by linarith)
  obtain ⟨u, hu, hue⟩ := hSlope (a - d) a hlr ha (by linarith)
  have hzI : z ∈ Icc l r := ⟨ha.1.trans hz.1.le, hz.2.le.trans ht.2⟩
  have hvI : v ∈ Icc l r := ⟨ha.1.trans hv.1.le, hv.2.le.trans hrr.2⟩
  have huI : u ∈ Icc l r := ⟨hlr.1.trans hu.1.le, hu.2.le.trans ha.2⟩
  have hbound (s : ℝ) (hs : s ∈ Icc l r) (hs' : s ∈ Icc (a - d) (a + d)) :
      |deriv f z - deriv f s| ≤ 2 * K * d := by
    have hz' : z ∈ Icc (a - d) (a + d) := ⟨by linarith [hz.1], hz.2.le.trans hta⟩
    have hb : |z - s| ≤ 2 * d := abs_le.mpr ⟨by linarith [hz'.1, hs'.2],
      by linarith [hz'.2, hs'.1]⟩
    exact (hLip z s hzI hs).trans (by nlinarith [mul_le_mul_of_nonneg_left hb hK])
  have hze' : f t - f a = (t - a) * deriv f z := by
    rw [hze]; field_simp
  have hve' : f (a + d) - f a = d * deriv f v := by
    rw [hve, show a + d - a = d by ring]; field_simp
  have hue' : f a - f (a - d) = d * deriv f u := by
    rw [hue, show a - (a - d) = d by ring]; field_simp
  have hx : x * d = t - a := by dsimp [x]; field_simp
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hat) hd.le
  have up : f t - ((1 - x) * f a + x * f (a + d)) =
      (t - a) * (deriv f z - deriv f v) := by
    calc
      _ = (f t - f a) - x * (f (a + d) - f a) := by ring
      _ = _ := by rw [hze', hve', ← mul_assoc, hx]; ring
  have lo : f t - ((1 + x) * f a - x * f (a - d)) =
      (t - a) * (deriv f z - deriv f u) := by
    calc
      _ = (f t - f a) - x * (f a - f (a - d)) := by ring
      _ = _ := by rw [hze', hue', ← mul_assoc, hx]; ring
  have finish (s : ℝ) (hs : s ∈ Icc l r) (hs' : s ∈ Icc (a - d) (a + d)) :
      |(t - a) * (deriv f z - deriv f s)| ≤ (2 * K + 1) * d ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hat)]
    calc
      _ ≤ d * (2 * K * d) := mul_le_mul (by linarith) (hbound s hs hs')
        (abs_nonneg _) hd.le
      _ ≤ _ := by nlinarith [sq_nonneg d]
  exact ⟨up ▸ finish v hvI ⟨by linarith [hv.1], hv.2.le⟩,
    lo ▸ finish u huI ⟨hu.1.le, by linarith [hu.2]⟩⟩

end SigmaModel
