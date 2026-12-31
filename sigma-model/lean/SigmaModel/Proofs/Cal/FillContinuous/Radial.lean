module

public import SigmaModel.Proofs.Cal.FillContinuous.Normalize
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Radial extension for CalFillContinuous, P2:L4599–4602 and P2:L6209. -/

public section

namespace SigmaModel.CalFillContinuous
open Metric
noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem blend_lower {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (t : ℝ) :
    ‖p + q‖ / 2 ≤ ‖(1 - t) • p + t • q‖ := by
  have hinner : inner ℝ p q ≤ 1 := by simpa [hp, hq] using real_inner_le_norm p q
  have he :
      ‖(1 - t) • p + t • q‖ ^ 2 - (‖p + q‖ / 2) ^ 2 =
        2 * (1 - inner ℝ p q) * (t - 1 / 2) ^ 2 := by
    simp only [div_pow, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hp, hq]
    ring
  have hn : 0 ≤ 2 * (1 - inner ℝ p q) * (t - 1 / 2) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hinner)) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _) (by linarith)

private def project (c : V) (r : ℝ) (x : V) : V :=
  c + (r / ‖x - c‖) • (x - c)

private abbrev radius (c : V) (r : ℝ) (x : V) : ℝ := ‖x - c‖ / r

private theorem project_mem (c : V) {r : ℝ} (hr : 0 < r) {x : V} (hx : x ≠ c) :
    project c r x ∈ sphere c r := by
  have hn : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [mem_sphere, dist_eq_norm, project, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg hr.le hn.le), div_mul_cancel₀ _ hn.ne']

private theorem project_eq {c x : V} {r : ℝ} (hr : 0 < r) (hx : x ∈ sphere c r) :
    project c r x = x := by
  have h : ‖x - c‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hx
  rw [project, h, div_self hr.ne', one_smul, add_sub_cancel]

omit [NormedSpace ℝ V] in
private theorem radial_dist (c x y : V) {r : ℝ} (hr : 0 < r) :
    |radius c r x - radius c r y| ≤ ‖x - y‖ / r := by
  rw [← sub_div, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right
    (by simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - c) (y - c)) hr.le

private theorem project_scale (c : V) {r : ℝ} (hr : 0 < r) {x : V} (hx : x ≠ c) :
    radius c r x • (project c r x - c) = x - c := by
  have hn : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [project, add_sub_cancel_left, smul_smul, div_mul_div_cancel₀ hr.ne', div_self hn.ne',
    one_smul]

private theorem scaled_project_dist (c : V) {r : ℝ} (hr : 0 < r) {x y : V}
    (hx : x ≠ c) (hy : y ≠ c) :
    radius c r x * ‖project c r x - project c r y‖ ≤ 2 * ‖x - y‖ := by
  let t := radius c r x
  let s := radius c r y
  let u := project c r x - c
  let v := project c r y - c
  have hv : ‖v‖ = r := by
    simpa only [v, mem_sphere, dist_eq_norm] using project_mem c hr hy
  have hsplit : t • (u - v) = (x - y) + (s - t) • v := by
    rw [smul_sub, sub_smul, project_scale c hr hx, project_scale c hr hy]
    abel
  have htri := norm_add_le (x - y) ((s - t) • v)
  rw [← hsplit, norm_smul, norm_smul, hv, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hr.le),
    Real.norm_eq_abs, abs_sub_comm s t] at htri
  rw [sub_sub_sub_cancel_right] at htri
  have habs := mul_le_mul_of_nonneg_right (radial_dist c x y hr) hr.le
  rw [div_mul_cancel₀ _ hr.ne'] at habs
  linarith

private def blend (c : V) (r : ℝ) (p : sphere (0 : E) 1)
    (b : V → sphere (0 : E) 1) (x : V) : E :=
  (1 - radius c r x) • (-p.val) + radius c r x • (b (project c r x)).val

private theorem blend_dist_le (c : V) {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (p : sphere (0 : E) 1) (b : V → sphere (0 : E) 1)
    (hb : ∀ x y, x ∈ sphere c r → y ∈ sphere c r → dist (b x) (b y) ≤ L * dist x y)
    (x y : V) :
    ‖blend c r p b x - blend c r p b y‖ ≤ (2 / r + 2 * L) * ‖x - y‖ := by
  wlog hxy : radius c r x ≤ radius c r y generalizing x y
  · rw [norm_sub_rev (blend c r p b x), norm_sub_rev x]
    exact this y x (le_of_not_ge hxy)
  let t := radius c r x
  let s := radius c r y
  let u := (b (project c r x)).val
  let v := (b (project c r y)).val
  have hunit : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (b (project c r y)).property
  have hsplit : blend c r p b x - blend c r p b y =
      (t - s) • (v + p.val) + t • (u - v) := by
    change ((1 - t) • (-p.val) + t • u) - ((1 - s) • (-p.val) + s • v) = _
    simp only [smul_neg, sub_smul, smul_add, smul_sub, one_smul]
    abel
  have hleft : ‖(t - s) • (v + p.val)‖ ≤ 2 * (‖x - y‖ / r) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hh : ‖v + p.val‖ ≤ 2 := by linarith [norm_add_le v p.val]
    have ht := radial_dist c x y hr
    change |t - s| ≤ ‖x - y‖ / r at ht
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul ht hh (norm_nonneg _) (by positivity)
  have hright : ‖t • (u - v)‖ ≤ 2 * L * ‖x - y‖ := by
    have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hr.le
    by_cases hx : x = c
    · have hz : t = 0 := by simp [t, hx]
      rw [hz, zero_smul, norm_zero]
      positivity
    have hy : y ≠ c := by
      intro he
      have hty : 0 < t := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) hr
      have hts : t ≤ 0 := by simpa [radius, he] using hxy
      exact hty.not_ge hts
    have huv := hb _ _ (project_mem c hr hx) (project_mem c hr hy)
    change dist u v ≤ _ at huv
    rw [dist_eq_norm, dist_eq_norm] at huv
    rw [norm_smul, Real.norm_of_nonneg ht]
    calc
      _ ≤ t * (L * ‖project c r x - project c r y‖) := mul_le_mul_of_nonneg_left huv ht
      _ = L * (t * ‖project c r x - project c r y‖) := by ring
      _ ≤ L * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left (scaled_project_dist c hr hx hy) hL
      _ = _ := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hleft hright).trans_eq (by ring))

/-- Radial filling from a sphere in the source norm, using the antipode of a
selected pole in the target sphere. -/
def radialFill (c : V) (r : ℝ) (p : sphere (0 : E) 1)
    (b : V → sphere (0 : E) 1) (x : V) : sphere (0 : E) 1 :=
  sphereRead p (blend c r p b x)

theorem radialFill_eq (c : V) {r : ℝ} (hr : 0 < r) (p : sphere (0 : E) 1)
    (b : V → sphere (0 : E) 1) {x : V} (hx : x ∈ sphere c r) :
    radialFill c r p b x = b x := by
  have he : radius c r x = 1 := by
    have h : ‖x - c‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hx
    simp [radius, h, hr.ne']
  simp [radialFill, blend, project_eq hr hx, he, sphereRead_of_mem]

private theorem blend_norm_ge (c : V) {r δ : ℝ} (hr : 0 < r)
    (p : sphere (0 : E) 1) (b : V → sphere (0 : E) 1)
    (hδ : δ ≤ 2) (havoid : ∀ x ∈ sphere c r, δ ≤ dist p (b x)) (x : V) :
    δ / 2 ≤ ‖blend c r p b x‖ := by
  have hp := mem_sphere_zero_iff_norm.mp p.property
  by_cases hx : x = c
  · simpa [hx, blend, radius, hp] using (show δ / 2 ≤ 1 by linarith)
  have h := havoid _ (project_mem c hr hx)
  let q := b (project c r x)
  have hnorm : ‖-p.val + q.val‖ = dist p q := by
    change _ = dist p.val q.val
    rw [dist_eq_norm, norm_sub_rev p.val, sub_eq_add_neg, add_comm]
  have hl := blend_lower (by simp [hp] : ‖-p.val‖ = 1)
    (mem_sphere_zero_iff_norm.mp q.property) (radius c r x)
  exact (by linarith [h, hnorm] : δ / 2 ≤ ‖-p.val + q.val‖ / 2).trans hl

theorem radialFill_dist (c : V) {r L δ : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (p : sphere (0 : E) 1) (b : V → sphere (0 : E) 1)
    (hb : ∀ x y, x ∈ sphere c r → y ∈ sphere c r → dist (b x) (b y) ≤ L * dist x y)
    (hδ : 0 < δ) (hδ₂ : δ ≤ 2) (havoid : ∀ x ∈ sphere c r, δ ≤ dist p (b x))
    (x y : V) :
    dist (radialFill c r p b x) (radialFill c r p b y) ≤
      ((2 / (δ / 2)) * (2 / r + 2 * L)) * dist x y := by
  have h := sphereRead_dist p (half_pos hδ) (blend_norm_ge c hr p b hδ₂ havoid x)
    (blend_norm_ge c hr p b hδ₂ havoid y)
  rw [dist_eq_norm x y]
  rw [dist_eq_norm (blend c r p b x) (blend c r p b y)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (blend_dist_le c hr hL p b hb x y)
    (show 0 ≤ 2 / (δ / 2) by positivity)).trans_eq (mul_assoc _ _ _).symm)

theorem measurable_radialFill {P : Type*} [MeasurableSpace P]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (c : V) (r : ℝ) (p : P → sphere (0 : E) 1) (hp : Measurable p)
    (b : P × V → sphere (0 : E) 1) (hb : Measurable b) :
    Measurable fun vx : P × V => radialFill c r (p vx.1) (fun x => b (vx.1, x)) vx.2 := by
  classical
  have ht : Measurable (radius c r) :=
    (measurable_id.sub measurable_const).norm.div_const r
  have hproj : Measurable (project c r) :=
    measurable_const.add ((measurable_const.div (measurable_id.sub measurable_const).norm).smul
      (measurable_id.sub measurable_const))
  have hp' : Measurable (fun vx : P × V => (p vx.1).val) :=
    (measurable_subtype_coe.comp hp).comp measurable_fst
  have hb' := (measurable_subtype_coe.comp hb).comp
    (measurable_fst.prodMk (hproj.comp measurable_snd))
  let f (vx : P × V) := blend c r (p vx.1) (fun x => b (vx.1, x)) vx.2
  have hf : Measurable f :=
    ((measurable_const.sub (ht.comp measurable_snd)).smul hp'.neg).add
      ((ht.comp measurable_snd).smul hb')
  have he : (fun vx : P × V => (radialFill c r (p vx.1) (fun x => b (vx.1, x)) vx.2 : E)) =
      (f ⁻¹' {0}).piecewise (fun vx => (p vx.1).val) (fun vx => ‖f vx‖⁻¹ • f vx) := by
    funext vx
    change (sphereRead (p vx.1) (f vx) : E) = _
    by_cases h : f vx = 0
    · simp [Set.piecewise, h]
    · rw [sphereRead_val _ h]
      simp [Set.piecewise, h]
  apply Measurable.subtype_mk
  change Measurable (fun vx : P × V => (radialFill c r (p vx.1) (fun x => b (vx.1, x)) vx.2 : E))
  rw [he]
  exact hp'.piecewise (hf (measurableSet_singleton _)) (hf.norm.inv.smul hf)

end
end SigmaModel.CalFillContinuous
