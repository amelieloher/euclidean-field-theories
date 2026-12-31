module

public import KPZ.Defs.Heights
public import KPZ.Proofs.Foundations.Flow.Tools.MaxLaplacian
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Weight.Lattice

/-!
# The weak maximum principle for periodic solutions of `∂_t δ = ½Δδ + B·∇δ`

For `ε > 0` the function `δ - ε (t - a)` on `[a, t] × ℝ²` with `t < b` has a maximum over
the compact set `[a, t] × (ball of radius l)`, which by periodicity is a maximum over
`[a, t] × ℝ²`. If it were attained at a time `s₀ > a`, the point `(s₀, y₀)` would have
`∇δ = 0` and `Δδ ≤ 0` (`MaxLaplacian`), so `∂_t δ ≤ 0`, while the maximum in the time
variable on `[a, s₀]` gives `∂_t δ ≥ ε`. So the maximum is at time `a`, and
`δ ≤ M + ε (b - a)`. Let `ε → 0`, and pass from `t < b` to `t = b` by continuity.
-/

public section

open Filter Set
open scoped Topology Laplacian ENNReal

namespace KPZ.Foundations.Tools

variable {l : ℝ≥0∞} {a b : ℝ} {δ : ℝ → Plane → ℝ} {B : ℝ → Plane → Plane}

private theorem le_add_of_lt (hl : 0 < l) (hlt : l < ⊤)
    (hc : ContinuousOn (fun p : ℝ × Plane => δ p.1 p.2) (Icc a b ×ˢ univ))
    (hp : ∀ t ∈ Icc a b, IsPeriodic l (δ t))
    (h2 : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (δ t))
    (hd : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun r => δ r x) (Δ (δ t) x / 2 + fderiv ℝ (δ t) x (B t x)) t)
    {M : ℝ} (hM : ∀ x, δ a x ≤ M) {t : ℝ} (ht : t ∈ Ico a b) {ε : ℝ} (hε : 0 < ε) (x : Plane) :
    δ t x ≤ M + ε * (t - a) := by
  set K : Set Plane := Metric.closedBall 0 l.toReal with hK
  set C : Set (ℝ × Plane) := Icc a t ×ˢ K with hC
  have hCc : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hCne : C.Nonempty :=
    ⟨(t, 0), ⟨ht.1, le_rfl⟩, Metric.mem_closedBall_self ENNReal.toReal_nonneg⟩
  set v : ℝ × Plane → ℝ := fun p => δ p.1 p.2 - ε * (p.1 - a) with hv
  have hvc : ContinuousOn v C := by
    refine (hc.mono ?_).sub (by fun_prop)
    intro p hp'
    exact ⟨⟨hp'.1.1, hp'.1.2.trans ht.2.le⟩, mem_univ _⟩
  obtain ⟨⟨s₀, y₀⟩, hmem, hmax⟩ := hCc.exists_isMaxOn hCne hvc
  have hs₀ : s₀ ∈ Icc a t := hmem.1
  -- the maximum over `C` is a maximum over `Icc a t × univ`
  have hall : ∀ s ∈ Icc a t, ∀ y, δ s y - ε * (s - a) ≤ δ s₀ y₀ - ε * (s₀ - a) := by
    intro s hs y
    have hsb : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2.le⟩
    have hy : δ s (torusRep l y) = δ s y := by
      have := hp s hsb _ (WeightAux.torusRep_sub_mem l y) y
      rwa [add_sub_cancel] at this
    have hyK : torusRep l y ∈ K := mem_closedBall_zero_iff.2 (norm_torusRep_le hl hlt y)
    have := hmax (show (s, torusRep l y) ∈ C from ⟨hs, hyK⟩)
    have h' : δ s (torusRep l y) - ε * (s - a) ≤ δ s₀ y₀ - ε * (s₀ - a) := this
    rwa [hy] at h'
  rcases hs₀.1.eq_or_lt with hs | hs
  · -- maximum at time `a`
    have := hall t ⟨ht.1, le_rfl⟩ x
    have h3 := hM y₀
    rw [← hs] at this
    simp only [sub_self, mul_zero, sub_zero] at this
    nlinarith
  · exfalso
    have hs₀b : s₀ ∈ Ioo a b := ⟨hs, lt_of_le_of_lt hs₀.2 ht.2⟩
    -- spatial maximum
    have hspace : IsLocalMax (δ s₀) y₀ :=
      Filter.Eventually.of_forall fun y => by simpa using hall s₀ hs₀ y
    have hf2 := h2 s₀ hs₀b
    have hlap : Δ (δ s₀) y₀ ≤ 0 := laplacian_nonpos_of_isLocalMax hf2 hspace
    have hgrad : fderiv ℝ (δ s₀) y₀ = 0 := hspace.fderiv_eq_zero
    have hD := hd s₀ hs₀b y₀
    rw [hgrad] at hD
    simp only [zero_apply, add_zero] at hD
    -- time maximum, from the left
    have hφ : HasDerivAt (fun r => δ r y₀ - ε * (r - a)) (Δ (δ s₀) y₀ / 2 - ε) s₀ := by
      refine (hD.sub (((hasDerivAt_id s₀).sub_const a).const_mul ε)).congr_deriv ?_
      simp
    have hslope := hasDerivAt_iff_tendsto_slope.1 hφ
    have hslope' : Tendsto (slope (fun r => δ r y₀ - ε * (r - a)) s₀) (𝓝[<] s₀)
        (𝓝 (Δ (δ s₀) y₀ / 2 - ε)) :=
      hslope.mono_left (nhdsWithin_mono _ fun r hr => ne_of_lt hr)
    have hge : 0 ≤ Δ (δ s₀) y₀ / 2 - ε := by
      refine ge_of_tendsto hslope' ?_
      filter_upwards [Ioo_mem_nhdsLT hs] with r hr
      rw [slope_def_field]
      refine div_nonneg_of_nonpos ?_ (by linarith [hr.2])
      have := hall r ⟨hr.1.le, hr.2.le.trans hs₀.2⟩ y₀
      linarith
    linarith

private theorem le_of_forall_Ico (hl : 0 < l) (hlt : l < ⊤)
    (hc : ContinuousOn (fun p : ℝ × Plane => δ p.1 p.2) (Icc a b ×ˢ univ))
    (hp : ∀ t ∈ Icc a b, IsPeriodic l (δ t))
    (h2 : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (δ t))
    (hd : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun r => δ r x) (Δ (δ t) x / 2 + fderiv ℝ (δ t) x (B t x)) t)
    {M : ℝ} (hM : ∀ x, δ a x ≤ M) {t : ℝ} (ht : t ∈ Ico a b) (x : Plane) : δ t x ≤ M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (t - a + 1) := div_pos hε (by linarith [ht.1])
  have := le_add_of_lt hl hlt hc hp h2 hd hM ht hε' x
  have h3 : ε / (t - a + 1) * (t - a) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [ht.1])]
    nlinarith
  linarith

/-- The one-sided maximum principle: `δ ≤ M` if `δ_a ≤ M`. -/
theorem le_of_le_initial (hl : 0 < l) (hlt : l < ⊤)
    (hc : ContinuousOn (fun p : ℝ × Plane => δ p.1 p.2) (Icc a b ×ˢ univ))
    (hp : ∀ t ∈ Icc a b, IsPeriodic l (δ t))
    (h2 : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (δ t))
    (hd : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun r => δ r x) (Δ (δ t) x / 2 + fderiv ℝ (δ t) x (B t x)) t)
    {M : ℝ} (hM : ∀ x, δ a x ≤ M) {t : ℝ} (ht : t ∈ Icc a b) (x : Plane) : δ t x ≤ M := by
  rcases ht.2.eq_or_lt with hb | hb
  · rcases ht.1.eq_or_lt with ha | ha
    · rw [← ha]; exact hM x
    · -- `t = b > a`: a limit of earlier times
      subst hb
      have hcont : ContinuousWithinAt (fun s => δ s x) (Icc a t) t := by
        have : ContinuousOn (fun s : ℝ => δ s x) (Icc a t) :=
          (hc.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, mem_univ x⟩)
        exact this t ⟨ha.le, le_rfl⟩
      have hlim : Tendsto (fun s => δ s x) (𝓝[Ico a t] t) (𝓝 (δ t x)) :=
        hcont.tendsto.mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
      have : (𝓝[Ico a t] t).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ha]
        infer_instance
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact le_of_forall_Ico hl hlt hc hp h2 hd hM hs x
  · exact le_of_forall_Ico hl hlt hc hp h2 hd hM ⟨ht.1, hb⟩ x

/-- The weak maximum principle, two-sided: `|δ_t| ≤ M` if `|δ_a| ≤ M` (apply `le_of_le_initial` to
`δ` and `-δ`). -/
theorem abs_le_of_abs_initial (hl : 0 < l) (hlt : l < ⊤)
    (hc : ContinuousOn (fun p : ℝ × Plane => δ p.1 p.2) (Icc a b ×ˢ univ))
    (hp : ∀ t ∈ Icc a b, IsPeriodic l (δ t))
    (h2 : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (δ t))
    (hd : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun r => δ r x) (Δ (δ t) x / 2 + fderiv ℝ (δ t) x (B t x)) t)
    {M : ℝ} (hM : ∀ x, |δ a x| ≤ M) {t : ℝ} (ht : t ∈ Icc a b) (x : Plane) : |δ t x| ≤ M := by
  rw [abs_le]
  refine ⟨?_, le_of_le_initial hl hlt hc hp h2 hd (fun y => (abs_le.1 (hM y)).2) ht x⟩
  have := le_of_le_initial (δ := fun r y => -δ r y) (B := B) hl hlt hc.neg
    (fun r hr y hy z => by simp only [hp r hr y hy z]) (fun r hr => (h2 r hr).neg)
    (fun r hr y => by
      have := (hd r hr y).neg
      convert this using 1
      have hlap : Δ (fun z => -δ r z) y = -Δ (δ r) y := by
        have := congrFun (InnerProductSpace.laplacian_neg (f := δ r)) y
        exact this
      rw [hlap, fderiv_fun_neg]
      simp only [neg_apply]
      ring)
    (fun y => (abs_le.1 (hM y)).1 |> fun h => by linarith) ht x
  linarith

end KPZ.Foundations.Tools
