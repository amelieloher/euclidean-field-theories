module

public import SigmaModel.Defs.Spin.Chart
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-!
# Chart geometry for SpinChartTail

Paper 1, L3293–L3295 and L3330–L3337. On the good event the radial cutoff is
inactive and the hemisphere chart preserves the bond margin.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinChartTail

private theorem projection_sub {n : ℕ} (e : Sph n) (u v : Amb n) :
    Bg.spinProj e u - Bg.spinProj e v = Bg.spinProj e (u - v) := by
  simp only [Bg.spinProj, inner_sub_right, sub_smul]
  abel

private theorem projection_norm_le {n : ℕ} (e : Sph n) (u : Amb n) :
    ‖Bg.spinProj e u‖ ≤ ‖u‖ := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hs : ‖Bg.spinProj e u‖ ^ 2 = ‖u‖ ^ 2 - inner ℝ (e : Amb n) u ^ 2 := by
    rw [Bg.spinProj, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm u (e : Amb n), he]
    ring
  nlinarith only [hs, norm_nonneg (Bg.spinProj e u), norm_nonneg u,
    sq_nonneg (inner ℝ (e : Amb n) u)]

private theorem sqrt_height_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1 / 2) (hb' : b ≤ 1 / 2) :
    |√(1 - a ^ 2) - √(1 - b ^ 2)| ≤ |a - b| := by
  let s := √(1 - a ^ 2)
  let t := √(1 - b ^ 2)
  have hs₀ : 0 ≤ 1 - a ^ 2 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have ht₀ : 0 ≤ 1 - b ^ 2 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hb')]
  have hs : s ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hs₀
  have ht : t ^ 2 = 1 - b ^ 2 := Real.sq_sqrt ht₀
  have hs' : 1 / 2 ≤ s := by
    rw [show (1 : ℝ) / 2 = √((1 / 2 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have ht' : 1 / 2 ≤ t := by
    rw [show (1 : ℝ) / 2 = √((1 / 2 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hb')]
  have hsum : 1 ≤ s + t := by linarith
  change |s - t| ≤ |a - b|
  calc
    |s - t| ≤ |s - t| * (s + t) := le_mul_of_one_le_right (abs_nonneg _) hsum
    _ = |(s - t) * (s + t)| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ s + t)]
    _ = |(b - a) * (b + a)| := by
      congr 1
      nlinarith only [hs, ht]
    _ ≤ |a - b| := by
      rw [abs_mul, abs_sub_comm b a, abs_of_nonneg (add_nonneg hb ha)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)

private theorem graph_chord {n : ℕ} (e : Sph n) (u v : Bg.SpinTangent e)
    (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    ‖Bg.spinGraphChart e u - Bg.spinGraphChart e v‖ ≤ 2 * ‖u - v‖ := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hh := (sqrt_height_lipschitz (norm_nonneg u) (norm_nonneg v) hu hv).trans
    (abs_norm_sub_norm_le u v)
  rw [Bg.spinGraphChart, Bg.spinGraphChart, add_sub_add_comm, ← sub_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  change _ + ‖u - v‖ ≤ _
  linarith

private theorem clip_eq_self {n : ℕ} {e : Sph n} {σ : ℝ} (hσ : 0 < σ)
    (u : Bg.SpinTangent e) (hu : ‖u‖ ≤ σ ^ 20) : spinChartClip σ u = u := by
  obtain ⟨_, _, hχ⟩ := Bg.RescaledCutoff.proof 0
  have h := (hχ 1 2 (by norm_num)).2.2.1 _ ((div_le_one (pow_pos hσ 20)).2 hu)
  rw [spinChartClip, h, one_smul]

private theorem clip_norm_le {n : ℕ} {e : Sph n} {σ : ℝ} (hσ : 0 < σ)
    (u : Bg.SpinTangent e) : ‖spinChartClip σ u‖ ≤ 2 * σ ^ 20 := by
  obtain ⟨_, _, hχ⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, hb, _, hz, _⟩ := hχ 1 2 (by norm_num)
  by_cases hu : 2 * σ ^ 20 ≤ ‖u‖
  · rw [spinChartClip, hz _ ((le_div_iff₀ (pow_pos hσ 20)).2 hu), zero_smul, norm_zero]
    positivity
  · have h := hb (‖u‖ / σ ^ 20)
    rw [spinChartClip, norm_smul, Real.norm_of_nonneg h.1]
    exact (mul_le_of_le_one_left (norm_nonneg u) h.2).trans (le_of_not_ge hu)

private theorem point_eq_graph {n : ℕ} (e : Sph n) (g σ : ℝ) (u : Bg.SpinTangent e)
    (hu : ‖g • spinChartClip σ u‖ ≤ 1) :
    (spinChartPoint e g σ u : Amb n) = Bg.spinGraphChart e (g • spinChartClip σ u) := by
  let v := g • spinChartClip σ u
  have ht : inner ℝ (e : Amb n) (v : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hv : 0 ≤ 1 - ‖v‖ ^ 2 := by
    change ‖v‖ ≤ 1 at hu
    nlinarith [mul_nonneg (norm_nonneg v) (sub_nonneg.mpr hu)]
  have hsq : ‖Bg.spinGraphChart e v‖ ^ 2 = 1 := by
    rw [Bg.spinGraphChart, norm_add_sq_real, real_inner_smul_left, ht, norm_smul,
      mul_pow, he, one_pow, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hv]
    change 1 - ‖v‖ ^ 2 + 2 * (√(1 - ‖v‖ ^ 2) * 0) + ‖v‖ ^ 2 = 1
    ring
  have hm : Bg.spinGraphChart e v ∈ Metric.sphere (0 : Amb n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    nlinarith only [hsq, norm_nonneg (Bg.spinGraphChart e v)]
  simp only [spinChartPoint, ← show v = g • spinChartClip σ u from rfl, hm, dite_true]

private theorem project_norm_at {X : Type} {n : ℕ} (e : Sph n)
    (z : X × Fin n → ℝ) (x : X) :
    ‖spinChartProject e z x‖ ≤ ‖(WithLp.toLp 2 fun j => z (x, j) : Amb n)‖ :=
  projection_norm_le e _

private theorem project_chord {X : Type} {n : ℕ} (e : Sph n)
    (z : X × Fin n → ℝ) (x y : X) :
    ‖spinChartProject e z x - spinChartProject e z y‖ ≤
      ‖(WithLp.toLp 2 fun j => z (x, j) : Amb n) - (WithLp.toLp 2 fun j => z (y, j) : Amb n)‖ := by
  let u : Amb n := WithLp.toLp 2 fun j => z (x, j)
  let v : Amb n := WithLp.toLp 2 fun j => z (y, j)
  have hu : (spinChartProject e z x : Amb n) = Bg.spinProj e u := rfl
  have hv : (spinChartProject e z y : Amb n) = Bg.spinProj e v := rfl
  rw [← Submodule.norm_coe, Submodule.coe_sub, hu, hv, projection_sub]
  exact projection_norm_le e (u - v)

private theorem read_eq_unclipped {X : Type} {n : ℕ} (e : Sph n) (g σ : ℝ) (hσ : 0 < σ)
    (z : X × Fin n → ℝ) (x : X) (hx : ‖spinChartProject e z x‖ ≤ σ ^ 20)
    (hv : ‖g • spinChartProject e z x‖ ≤ 1) :
    (spinChartReadAmbient e g σ z x : Amb n) =
      Bg.spinGraphChart e (g • spinChartProject e z x) := by
  have hclip := clip_eq_self hσ _ hx
  have h : ‖g • spinChartClip σ (spinChartProject e z x)‖ ≤ 1 := by rwa [hclip]
  simpa only [spinChartReadAmbient, hclip] using point_eq_graph e g σ _ h

/-- Chords in the uncut chart cost at most twice the scaled ambient chord. -/
theorem read_chord {X : Type} {n : ℕ} (e : Sph n) (g σ : ℝ) (hg : 0 ≤ g)
    (hσ : 1 ≤ σ) (hscale : g * σ ^ 20 ≤ 1 / 4) (z : X × Fin n → ℝ) (x y : X)
    (hx : ‖(WithLp.toLp 2 fun j => z (x, j) : Amb n)‖ ≤ σ ^ 18)
    (hy : ‖(WithLp.toLp 2 fun j => z (y, j) : Amb n)‖ ≤ σ ^ 18) :
    ‖(spinChartReadAmbient e g σ z x : Amb n) - spinChartReadAmbient e g σ z y‖ ≤
      2 * (g * ‖(WithLp.toLp 2 fun j => z (x, j) : Amb n) -
        (WithLp.toLp 2 fun j => z (y, j) : Amb n)‖) := by
  have hσ₀ : 0 < σ := by linarith
  have hp : σ ^ 18 ≤ σ ^ 20 := pow_le_pow_right₀ hσ (by norm_num)
  have hx' := (project_norm_at e z x).trans (hx.trans hp)
  have hy' := (project_norm_at e z y).trans (hy.trans hp)
  have hvel (w : X) (hw : ‖spinChartProject e z w‖ ≤ σ ^ 20) :
      ‖g • spinChartProject e z w‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hg]
    exact (mul_le_mul_of_nonneg_left hw hg).trans (hscale.trans (by norm_num))
  have hxv := hvel x hx'
  have hyv := hvel y hy'
  rw [read_eq_unclipped e g σ hσ₀ z x hx' (hxv.trans (by norm_num)),
    read_eq_unclipped e g σ hσ₀ z y hy' (hyv.trans (by norm_num))]
  refine (graph_chord e _ _ hxv hyv).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hg]
  exact mul_le_mul_of_nonneg_left (project_chord e z x y) hg

/-- The ambient readout is continuous in its Gaussian coordinates at the chart scales. -/
theorem continuous_read {X : Type} {n : ℕ} (e : Sph n) (g σ : ℝ) (hg : 0 ≤ g)
    (hσ : 0 < σ) (hscale : g * σ ^ 20 ≤ 1 / 4) (x : X) :
    Continuous (fun z : X × Fin n → ℝ => (spinChartReadAmbient e g σ z x : Amb n)) := by
  have hproj : Continuous (fun z : X × Fin n → ℝ => spinChartProject e z x) := by
    refine Continuous.subtype_mk ?_ _
    have hv : Continuous (fun z : X × Fin n → ℝ =>
        (WithLp.toLp 2 fun j => z (x, j) : Amb n)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply (x, j))
    unfold Bg.spinProj
    fun_prop
  have hEq (z : X × Fin n → ℝ) : (spinChartReadAmbient e g σ z x : Amb n) =
      Bg.spinGraphChart e (g • spinChartClip σ (spinChartProject e z x)) := by
    apply point_eq_graph
    rw [norm_smul, Real.norm_of_nonneg hg]
    calc
      _ ≤ g * (2 * σ ^ 20) := mul_le_mul_of_nonneg_left (clip_norm_le hσ _) hg
      _ ≤ 1 := by linarith only [hscale]
  simp_rw [hEq]
  obtain ⟨_, _, hχ⟩ := Bg.RescaledCutoff.proof 0
  have hc := (hχ 1 2 (by norm_num)).1.continuous
  have hclip : Continuous (fun z : X × Fin n → ℝ => spinChartClip σ (spinChartProject e z x)) :=
    (hc.comp (hproj.norm.div_const _)).smul hproj
  have hv : Continuous (fun z : X × Fin n → ℝ => g • spinChartClip σ (spinChartProject e z x)) :=
    hclip.const_smul g
  unfold Bg.spinGraphChart
  exact ((continuous_const.sub (hv.norm.pow 2)).sqrt.smul continuous_const).add
    (continuous_subtype_val.comp hv)

end SigmaModel.SpinChartTail
