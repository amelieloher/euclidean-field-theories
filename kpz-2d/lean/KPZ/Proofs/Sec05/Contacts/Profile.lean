module

import KPZ.Proofs.Sec05.Kernel.Coupling
public import KPZ.Statements.Sec05.Contacts
import KPZ.Proofs.DiskProblem
import KPZ.Proofs.DiskProblem.Matching
import KPZ.Proofs.DiskProblem.Variational
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Disk profile bounds used in Lemma 5.7

The small reference coupling places the bare strength in the range of the disk
problem. A positive interpolation with its minimizer identifies any smooth
profile with the prescribed boundary value on the open disk.
-/

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace KPZ.Contacts

private theorem eqOn_of_positive_disk_solution (η : Mollifier) (d v : ℝ)
    {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ x : Plane, ‖x‖ = 1 → f x = 1) (hgb : ∀ x : Plane, ‖x‖ = 1 → g x = 1)
    (hfpos : ∀ x : Plane, ‖x‖ < 1 → 1 ≤ f x)
    (hfeq : ∀ x : Plane, ‖x‖ < 1 → Δ f x + pairPotential η d v x * f x = 0)
    (hgeq : ∀ x : Plane, ‖x‖ < 1 → Δ g x + pairPotential η d v x * g x = 0) :
    EqOn f g (ball 0 1) := by
  let D := fun x => g x - f x
  have hd : ContDiff ℝ ∞ D := hg.sub hf
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ closedBall (0 : Plane) 1, ‖D x‖ ≤ M := by
    have hb := ((isCompact_closedBall (0 : Plane) 1).image hd.continuous).isBounded
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
    exact ⟨M, fun x hx => hM _ (mem_image_of_mem _ hx)⟩
  let ε := (2 * (|M| + 1))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεM : ε * M ≤ 1 / 2 := by
    have hden : 0 < 2 * (|M| + 1) := by positivity
    rw [show ε * M = M / (2 * (|M| + 1)) by simp [ε, div_eq_mul_inv, mul_comm]]
    apply (div_le_iff₀ hden).2
    linarith only [le_abs_self M]
  let F : Plane → ℝ := f + ε • D
  have hF : ContDiff ℝ ∞ F := hf.add (contDiff_const.smul hd)
  have hFb (x : Plane) (hx : ‖x‖ = 1) : F x = 1 := by
    simp [F, D, hfb x hx, hgb x hx]
  have hFp (x : Plane) (hx : ‖x‖ < 1) : 1 / 2 ≤ F x := by
    have hx' : x ∈ closedBall (0 : Plane) 1 := by simpa [mem_closedBall, dist_zero_right] using hx.le
    have hl := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hM x hx')).1
    have he := mul_le_mul_of_nonneg_left hl hε.le
    change 1 / 2 ≤ f x + ε * D x
    linarith only [hfpos x hx, he, hεM]
  have hFeq (x : Plane) (hx : ‖x‖ < 1) :
      Δ F x + pairPotential η d v x * F x = 0 := by
    -- The Laplacian is linear on the smooth functions in the interpolation.
    rw [show F = (1 - ε) • f + ε • g by
      ext y
      change f y + ε * (g y - f y) = (1 - ε) * f y + ε * g y
      ring]
    have hf2 := (contDiff_infty.mp hf) 2
    have hg2 := (contDiff_infty.mp hg) 2
    have hf' : ContDiffAt ℝ 2 ((1 - ε) • f) x := (hf2.const_smul (1 - ε)).contDiffAt
    have hg' : ContDiffAt ℝ 2 (ε • g) x := (hg2.const_smul ε).contDiffAt
    rw [hf'.laplacian_add hg', Pi.add_apply, laplacian_smul _ hf2.contDiffAt,
      laplacian_smul _ hg2.contDiffAt]
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (1 - ε) * hfeq x hx + ε * hgeq x hx
  obtain ⟨hu₁, _, q₁, _, hq₁, _, _, hmin₁⟩ :=
    DiskProblem.disk_minimum_of_solution η d v hf hfb zero_lt_one hfpos hfeq
  obtain ⟨hu₂, _, q₂, hq₂c, hq₂, _, he₂, _⟩ :=
    DiskProblem.disk_minimum_of_solution η d v hF hFb (by norm_num) hFp hFeq
  have hq : q₂ = q₁ := (hmin₁ q₂ hq₂c).2 (by rw [← hu₁, hu₂]; exact he₂)
  rw [hq] at hq₂
  have hae := hq₁.symm.trans hq₂
  have he := Measure.eqOn_open_of_ae_eq hae isOpen_ball
    (hf.continuous.sub continuous_const).continuousOn
    (hF.continuous.sub continuous_const).continuousOn
  intro x hx
  have hx' : f x - 1 = F x - 1 := he hx
  change f x - 1 = f x + ε * (g x - f x) - 1 at hx'
  have hz : ε * (g x - f x) = 0 := by linarith only [hx']
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hε.ne')).symm

/-- The uniform profile estimates needed in the ground state equation. -/
public theorem small_contact_profile (η : Mollifier) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ {d v : ℝ}, WeakCoupling η u₀ d v →
      ∀ {χ : Plane → ℝ}, IsDiskProfile η d v χ →
        ∀ x : Plane, ‖x‖ < 1 → 1 ≤ χ x ∧ ‖x‖ * ‖gradient χ x‖ ≤ χ x / 4 := by
  obtain ⟨v₁, C, hv₁, hC, _, _, _, _, hdisk⟩ := diskProblem η
  let u₀ := min v₁ (4 * (C + 1))⁻¹
  have hp : 0 < 4 * (C + 1) := by positivity
  refine ⟨u₀, lt_min hv₁ (inv_pos.mpr hp), ?_⟩
  intro d v hw χ hχ
  have hv := (Kernel.strength_le hw).trans (hw.coupling_le.trans (min_le_left _ _))
  obtain ⟨_, f, hf, _, hfb, _, _, hfeq, _, hext, hint, hgrad⟩ :=
    hdisk v hw.v_pos hv d hw.d_pos hw.d_le_one hw.below_pole
  have hΓ (r : ℝ) (hr : r ≤ 1) : 1 ≤ gammaFactor η d v r := by
    have hm : 0 < max r d := hw.d_pos.trans_le (le_max_right _ _)
    have hlog : 0 ≤ Real.log (1 / max r d) :=
      Real.log_nonneg ((one_le_div hm).mpr (by simpa only [one_mul] using max_le hr hw.d_le_one))
    exact le_add_of_nonneg_right (mul_nonneg (by positivity [hw.coupling_pos]) hlog)
  have hfpos (x : Plane) (hx : ‖x‖ < 1) : 1 ≤ f x := by
    by_cases h : d ≤ ‖x‖
    · rw [hext x h hx.le]
      exact hΓ _ hx.le
    · exact (hΓ _ hw.d_le_one).trans (hint x (le_of_not_ge h)).1
  have hχb (x : Plane) (hx : ‖x‖ = 1) : χ x = 1 := by
    rw [hχ.eq_gamma x (hx ▸ hw.d_le_one) hx.le, hx, gammaFactor,
      max_eq_left hw.d_le_one, div_one, Real.log_one, mul_zero, add_zero]
  have he := eqOn_of_positive_disk_solution η d v hf hχ.contDiff hfb hχb hfpos hfeq hχ.laplacian_add
  intro x hx
  have hmem : x ∈ ball (0 : Plane) 1 := by simpa only [mem_ball, dist_zero_right] using hx
  have hevent : f =ᶠ[𝓝 x] χ := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball 0 1, isOpen_ball.mem_nhds hmem, he⟩
  have hgrad_eq : gradient f x = gradient χ x := by
    apply (InnerProductSpace.toDual ℝ Plane).injective
    simp only [toDual_gradient]
    exact hevent.fderiv_eq
  have hu : referenceCoupling η d v ≤ (4 * (C + 1))⁻¹ :=
    hw.coupling_le.trans (min_le_right _ _)
  have hc : C * referenceCoupling η d v ≤ 1 / 4 := by
    have hu' : referenceCoupling η d v * (4 * (C + 1)) ≤ 1 := (le_div_iff₀ hp).mp (by simpa only [one_div] using hu)
    have hh := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
      (show C * referenceCoupling η d v * 4 ≤ 1 by
        nlinarith only [hu', hw.coupling_pos])
    exact hh
  refine ⟨(he hmem) ▸ hfpos x hx, ?_⟩
  rw [← he hmem, ← hgrad_eq]
  exact (hgrad x hx.le).trans (by
    simpa only [div_eq_mul_inv, one_mul, mul_comm (4 : ℝ)⁻¹] using
      mul_le_mul_of_nonneg_right hc (zero_le_one.trans (hfpos x hx)))

/-- The radial logarithm of the profile varies by at most one quarter of
the logarithmic ratio of radii. -/
private theorem contact_log_profile_bound {χ : Plane → ℝ} (hc : ContDiff ℝ 1 χ)
    (hrad : ∀ x y : Plane, ‖x‖ = ‖y‖ → χ x = χ y)
    (hpos : ∀ x : Plane, ‖x‖ < 1 → 0 < χ x)
    (hgrad : ∀ x : Plane, ‖x‖ < 1 → ‖x‖ * ‖gradient χ x‖ ≤ χ x / 4)
    {x y : Plane} (hx : 0 < ‖x‖) (hxy : ‖x‖ ≤ ‖y‖) (hy : ‖y‖ < 1) :
    |Real.log (χ y) - Real.log (χ x)| ≤ (Real.log ‖y‖ - Real.log ‖x‖) / 4 := by
  let e := DiskProblem.diskAxis
  let L (t : ℝ) := Real.log (χ (t • e))
  have he : ‖e‖ = 1 := DiskProblem.norm_diskAxis
  have hn {t : ℝ} (ht : 0 ≤ t) : ‖t • e‖ = t := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht]
  have hL (t : ℝ) (ht : t ∈ Icc ‖x‖ ‖y‖) :
      HasDerivAt L (⟪gradient χ (t • e), e⟫ / χ (t • e)) t := by
    have htn : ‖t • e‖ < 1 := by rw [hn (hx.le.trans ht.1)]; exact ht.2.trans_lt hy
    have hmul : HasDerivAt (fun s : ℝ => s • e) e t := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const e
    have hf := ((hc.differentiable (by norm_num) (t • e)).hasFDerivAt.comp_hasDerivAt t hmul)
    simp only [← toDual_gradient, toDual_apply_apply] at hf
    change HasDerivAt (Real.log ∘ χ ∘ fun s : ℝ => s • e) _ t
    simpa only [div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_log (hpos _ htn).ne').comp t hf
  let J (t : ℝ) := Real.log t / 4
  have hJ (t : ℝ) (ht : t ∈ Icc ‖x‖ ‖y‖) : HasDerivAt J (1 / t / 4) t :=
    by simpa only [J, one_div] using (Real.hasDerivAt_log (hx.trans_le ht.1).ne').div_const 4
  have hd (t : ℝ) (ht : t ∈ Icc ‖x‖ ‖y‖) :
      |⟪gradient χ (t • e), e⟫ / χ (t • e)| ≤ 1 / t / 4 := by
    have ht₀ := hx.trans_le ht.1
    have htn : ‖t • e‖ < 1 := by rw [hn ht₀.le]; exact ht.2.trans_lt hy
    have hp := hpos _ htn
    have hbound := hgrad _ htn
    rw [hn ht₀.le] at hbound
    rw [abs_div, abs_of_pos hp]
    have hb := abs_real_inner_le_norm (gradient χ (t • e)) e
    rw [he, mul_one] at hb
    apply (div_le_div_of_nonneg_right hb hp.le).trans
    apply (div_le_iff₀ hp).mpr
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp at hbound
    rw [show (1 / t / 4) * χ (t • e) = (χ (t • e) / 4) / t by ring]
    exact (le_div_iff₀ ht₀).mpr (by linarith only [hbound])
  have hInc : MonotoneOn (fun t => L t + J t) (Icc ‖x‖ ‖y‖) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => ((hL t ht).add (hJ t ht)).continuousAt.continuousWithinAt
    · intro t ht
      have hh := interior_subset ht
      exact ((hL t hh).add (hJ t hh)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hh := interior_subset ht
      have h := (abs_le.mp (hd t hh)).1
      change 0 ≤ deriv (L + J) t
      rw [((hL t hh).add (hJ t hh)).deriv]
      linarith only [h]
  have hDec : AntitoneOn (fun t => L t - J t) (Icc ‖x‖ ‖y‖) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => ((hL t ht).sub (hJ t ht)).continuousAt.continuousWithinAt
    · intro t ht
      have hh := interior_subset ht
      exact ((hL t hh).sub (hJ t hh)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hh := interior_subset ht
      have h := (abs_le.mp (hd t hh)).2
      change deriv (L - J) t ≤ 0
      rw [((hL t hh).sub (hJ t hh)).deriv]
      linarith only [h]
  have hi := hInc ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  have hs := hDec ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  have hlx : L ‖x‖ = Real.log (χ x) := congrArg Real.log (hrad _ _ (hn (norm_nonneg x)))
  have hly : L ‖y‖ = Real.log (χ y) := congrArg Real.log (hrad _ _ (hn (norm_nonneg y)))
  change L ‖x‖ + J ‖x‖ ≤ L ‖y‖ + J ‖y‖ at hi
  change L ‖y‖ - J ‖y‖ ≤ L ‖x‖ - J ‖x‖ at hs
  rw [← hlx, ← hly, abs_le]
  dsimp only [J] at hi hs
  constructor <;> linarith only [hi, hs]

/-- The uniform profile ratio used when dividing the heat lower bound. -/
public theorem contact_profile_ratio {χ : Plane → ℝ} (hc : ContDiff ℝ 1 χ)
    (hrad : ∀ x y : Plane, ‖x‖ = ‖y‖ → χ x = χ y)
    (hpos : ∀ x : Plane, ‖x‖ < 1 → 0 < χ x)
    (hgrad : ∀ x : Plane, ‖x‖ < 1 → ‖x‖ * ‖gradient χ x‖ ≤ χ x / 4)
    {a : ℝ} (ha : 0 < a) {x y : Plane}
    (hx : ‖x‖ ∈ Icc a (1 / 2)) (hy : ‖y‖ ∈ Icc a (1 / 2)) :
    χ x ≤ Real.exp (Real.log (1 / (2 * a)) / 4) * χ y := by
  have hx' := hx.2.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hy' := hy.2.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hlog {r t : ℝ} (hr : a ≤ r) (ht : t ≤ 1 / 2) (ht₀ : 0 < t) :
      Real.log t - Real.log r ≤ Real.log (1 / (2 * a)) := by
    rw [← Real.log_div ht₀.ne' (ha.trans_le hr).ne']
    apply Real.log_le_log (div_pos ht₀ (ha.trans_le hr))
    have h := div_le_div_of_nonneg_right ht (ha.trans_le hr).le
    have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2) ha hr
    exact h.trans ((hh).trans_eq (by field_simp [ha.ne']))
  have he : Real.log (χ x) - Real.log (χ y) ≤ Real.log (1 / (2 * a)) / 4 := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · have h₁ := (abs_le.mp (contact_log_profile_bound hc hrad hpos hgrad
        (ha.trans_le hx.1) h hy')).1
      have hh := hlog hx.1 hy.2 (ha.trans_le hy.1)
      linarith only [h₁, hh]
    · have h₂ := (abs_le.mp (contact_log_profile_bound hc hrad hpos hgrad
        (ha.trans_le hy.1) h hx')).2
      have hh := hlog hy.1 hx.2 (ha.trans_le hx.1)
      linarith only [h₂, hh]
  have h := Real.exp_le_exp.mpr he
  rw [Real.exp_sub, Real.exp_log (hpos _ hx'), Real.exp_log (hpos _ hy')] at h
  exact (div_le_iff₀ (hpos _ hy')).mp h

end KPZ.Contacts
