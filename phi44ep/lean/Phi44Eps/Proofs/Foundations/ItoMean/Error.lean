module

public import Phi44Eps.Proofs.Foundations.ItoMean.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Taylor error is small

A step of `ItoMean.Stmt`: along the process, the mean of the absolute Taylor error over `[s,t]` is `o(t-s)` as `t` decreases to `s`. The error divided by
`t - s + |M_t - M_s|² + |∫_s^t β|` tends to zero almost surely and has bounded moments; that denominator divided by `t-s` has bounded moments.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Phi44Eps.Proofs.MeanIto

variable {X Ω : Type*} [Fintype X] [MeasurableSpace Ω]

/-- Continuity at a point, with separate conditions on the time and on the state. -/
private theorem osc {V F : Type*} [NormedAddCommGroup V] [NormedAddCommGroup F] {H : ℝ → V → F} {T : ℝ} (hH : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc 0 T) (z : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ Icc 0 T, |u - s| < δ → ∀ w, ‖w - z‖ < δ → ‖H u w - H s z‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 hH (s, z) ⟨hs, mem_univ _⟩ ε hε
  refine ⟨δ, hδ, fun u hu hus w hw => ?_⟩
  have := h (u, w) ⟨hu, mem_univ _⟩ (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]; exact ⟨hus, hw⟩)
  rw [dist_eq_norm] at this
  exact this.le

/-- The oscillation of a function of polynomial growth. -/
private theorem osc_growth {V F : Type*} [NormedAddCommGroup V] [NormedAddCommGroup F] {H : ℝ → V → F} {T C : ℝ} {p : ℕ} (hC : 0 ≤ C)
    (hH : ∀ t ∈ Icc 0 T, ∀ z, ‖H t z‖ ≤ C * (1 + ‖z‖) ^ p) {s u : ℝ} (hs : s ∈ Icc 0 T) (hu : u ∈ Icc 0 T) (z : V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (w : V) (hw : ‖w - z‖ ≤ a + b) : ‖H u w - H s z‖ ≤ 2 * C * (1 + (‖z‖ + a + b)) ^ p := by
  have hw' : ‖w‖ ≤ ‖z‖ + a + b := by
    have h := norm_add_le z (w - z)
    rw [add_sub_cancel] at h
    linarith
  have a1 : ‖H u w‖ ≤ C * (1 + (‖z‖ + a + b)) ^ p := (hH u hu w).trans (by gcongr)
  have a2 : ‖H s z‖ ≤ C * (1 + (‖z‖ + a + b)) ^ p := (hH s hs z).trans (by gcongr; linarith)
  linarith [norm_sub_le (H u w) (H s z)]

namespace ItoData

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {S : ℝ → Matrix X X ℝ} {M Z β : ℝ → Ω → X → ℝ} {G Gt : ℝ → (X → ℝ) → ℝ} {G₁ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ}
  {G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ} {C : ℝ} {p : ℕ}

omit [IsProbabilityMeasure P] in
private theorem meas_err (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {s t : ℝ} (hq : (s, t) ∈ Pairs T) : Measurable (err M Z β G Gt G₁ G₂ s t) := by
  have hsT : s ∈ Icc 0 T := ⟨hq.1, hq.2.1.le.trans hq.2.2⟩
  have htT : t ∈ Icc 0 T := ⟨hq.1.trans hq.2.1.le, hq.2.2⟩
  have cG := continuousOn_of_deriv D.hC D.derivT D.deriv₁ D.grow₁
  have c0 := slice_continuous cG hsT
  have c0' := slice_continuous cG htT
  have cT := slice_continuous D.contT hsT
  have c1 := slice_continuous D.cont₁ hsT
  have c1' := slice_continuous D.cont₁ htT
  have c2 := slice_continuous D.cont₂ hsT
  have hc : Continuous fun q : (X → ℝ) × (X → ℝ) × (X → ℝ) => taylorError G Gt G₁ G₂ s t q.1 q.2.1 q.2.2 := by
    have f1 : Continuous fun q : (X → ℝ) × (X → ℝ) × (X → ℝ) => q.1 := continuous_fst
    have f2 : Continuous fun q : (X → ℝ) × (X → ℝ) × (X → ℝ) => q.2.1 := continuous_fst.comp continuous_snd
    have f3 : Continuous fun q : (X → ℝ) × (X → ℝ) × (X → ℝ) => q.2.2 := continuous_snd.comp continuous_snd
    simp only [taylorError]
    exact ((c0'.comp (f1.add (f2.add f3))).sub (c0.comp f1)).sub
      ((((continuous_const.mul (cT.comp f1)).add ((c1.comp f1).clm_apply f3)).add ((c1'.comp f1).clm_apply f2)).add
        ((((c2.comp f1).clm_apply f2).clm_apply f2).div_const 2))
  exact hc.measurable.comp ((D.measZ s).prodMk ((D.measG hq).prodMk (D.measR hq)))

omit [IsProbabilityMeasure P] in
/-- The Taylor error divided by its natural size tends to zero almost surely. -/
private theorem err_path (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {s : ℝ} (hs : 0 ≤ s) (hsT : s < T) :
    ∀ᵐ ω ∂P, Tendsto (fun t => err M Z β G Gt G₁ G₂ s t ω / ((t - s) + ‖M t ω - M s ω‖ ^ 2 + ‖∫ u in s..t, β u ω‖)) (𝓝[>] s) (𝓝 0) := by
  have hs' : s ∈ Icc 0 T := ⟨hs, hsT.le⟩
  filter_upwards [D.path] with ω hω
  have hIcc : ∀ᶠ t in 𝓝[>] s, t ∈ Ioc s T := Ioc_mem_nhdsGT hsT
  have hle : 𝓝[>] s ≤ 𝓝[Icc 0 T] s := by
    refine le_inf (nhdsWithin_le_nhds) (le_principal_iff.2 ?_)
    exact hIcc.mono fun t ht => ⟨hs.trans ht.1.le, ht.2⟩
  have hg : Tendsto (fun t => ‖M t ω - M s ω‖) (𝓝[>] s) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((D.contM ω s hs').tendsto.mono_left hle)
  have hz : Tendsto (fun t => ‖Z t ω - Z s ω‖) (𝓝[>] s) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (((D.contZ ω).tendsto s).mono_left nhdsWithin_le_nhds)
  have ht0 : Tendsto (fun t : ℝ => t - s) (𝓝[>] s) (𝓝 0) := by
    have : Continuous fun t : ℝ => t - s := by fun_prop
    simpa using (this.tendsto s).mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨δ₀, hδ₀, h0⟩ := osc D.contT hs' (Z s ω) hε2
  obtain ⟨δ₁, hδ₁, h1⟩ := osc (F := (X → ℝ) →L[ℝ] ℝ) D.cont₁ hs' (Z s ω) hε2
  obtain ⟨δ₂, hδ₂, h2⟩ := osc (F := (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ) D.cont₂ hs' (Z s ω) hε2
  let δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have e0 : δ ≤ δ₀ := min_le_left _ _
  have e1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hIcc, hg.eventually_lt_const (show 0 < δ / 4 by positivity), hz.eventually_lt_const (show 0 < δ / 4 by positivity), ht0.eventually_lt_const hδ] with t ht hgt hzt htt
  have htT : t ∈ Icc 0 T := ⟨hs.trans ht.1.le, ht.2⟩
  have hst : 0 < t - s := sub_pos.2 ht.1
  have hr : ‖∫ u in s..t, β u ω‖ < δ / 2 := by
    have : ∫ u in s..t, β u ω = (Z t ω - Z s ω) - (M t ω - M s ω) := by rw [hω s hs' t htT]; abel
    rw [this]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hsum : ‖M t ω - M s ω‖ + ‖∫ u in s..t, β u ω‖ < δ := by linarith
  have hts : |t - s| < δ := by rwa [abs_of_pos hst]
  have h := taylorError_le (G := G) (Gt := Gt) (G₁ := G₁) (G₂ := G₂) (z := Z s ω) (g := M t ω - M s ω) (r := ∫ u in s..t, β u ω) (ε := ε / 2) ht.1.le
    (fun u hu => (D.derivT u ⟨hs.trans hu.1, hu.2.trans ht.2⟩ (Z s ω)).mono (Icc_subset_Icc hs ht.2)) (D.deriv₁ t htT) (D.deriv₂ t htT)
    (fun u hu => h0 u ⟨hs.trans hu.1, hu.2.trans ht.2⟩ (by rw [abs_of_nonneg (sub_nonneg.2 hu.1)]; linarith [hu.2]) _ (by simpa using hδ₀))
    (fun w hw => h1 t htT (hts.trans_le e1) w (hw.trans_lt (hsum.trans_le e1))) (fun w hw => h2 t htT (hts.trans_le e2) w (hw.trans_lt (hsum.trans_le e2)))
  have hden : 0 < (t - s) + ‖M t ω - M s ω‖ ^ 2 + ‖∫ u in s..t, β u ω‖ := by positivity
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hden, div_lt_iff₀ hden]
  exact h.trans_lt (mul_lt_mul_of_pos_right (by linarith) hden)

/-- The Taylor error divided by its natural size has bounded moments. -/
private theorem err_moments (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {s : ℝ} (hs : 0 ≤ s) (hsT : s < T) :
    BddMoments P (Ioc s T) fun t ω => err M Z β G Gt G₁ G₂ s t ω / ((t - s) + ‖M t ω - M s ω‖ ^ 2 + ‖∫ u in s..t, β u ω‖) := by
  have hs' : s ∈ Icc 0 T := ⟨hs, hsT.le⟩
  have hpair (t : ℝ) (ht : t ∈ Ioc s T) : (s, t) ∈ Pairs T := ⟨hs, ht.1, ht.2⟩
  have mz (t : ℝ) (_ : t ∈ Ioc s T) : AEStronglyMeasurable (fun ω => ‖Z s ω‖ ^ 1) P := ((D.measZ s).norm.pow_const 1).aestronglyMeasurable
  have mg (t : ℝ) (ht : t ∈ Ioc s T) : AEStronglyMeasurable (fun ω => ‖M t ω - M s ω‖ ^ 1) P := ((D.measG (hpair t ht)).norm.pow_const 1).aestronglyMeasurable
  have mr (t : ℝ) (ht : t ∈ Ioc s T) : AEStronglyMeasurable (fun ω => ‖∫ u in s..t, β u ω‖ ^ 1) P := ((D.measR (hpair t ht)).norm.pow_const 1).aestronglyMeasurable
  have bg : BddMoments P (Ioc s T) fun t ω => ‖M t ω - M s ω‖ ^ 1 := (D.momG.comp (f := fun t : ℝ => (s, t)) hpair).npow 1
  have br : BddMoments P (Ioc s T) fun t ω => ‖∫ u in s..t, β u ω‖ ^ 1 := (D.momR.comp (f := fun t : ℝ => (s, t)) hpair).npow 1
  have bz : BddMoments P (Ioc s T) fun (_ : ℝ) ω => ‖Z s ω‖ ^ 1 := (D.momZ.comp (J' := Ioc s T) (f := fun _ : ℝ => s) fun _ _ => hs').npow 1
  have b := ((bz.add bg mz mg).add br (fun t ht => (mz t ht).add (mg t ht)) mr).poly (fun t ht => ((mz t ht).add (mg t ht)).add (mr t ht)) (2 * C) p
  refine b.mono (fun t ht => ?_) fun t ht => ae_of_all _ fun ω => ?_
  · exact ((D.meas_err (hpair t ht)).div ((((D.measG (hpair t ht)).norm.pow_const 2).const_add (t - s)).add (D.measR (hpair t ht)).norm)).aestronglyMeasurable
  · have htT : t ∈ Icc 0 T := ⟨hs.trans ht.1.le, ht.2⟩
    have hst : 0 < t - s := sub_pos.2 ht.1
    have hC := D.hC
    have hden : 0 < (t - s) + ‖M t ω - M s ω‖ ^ 2 + ‖∫ u in s..t, β u ω‖ := by positivity
    have h := taylorError_le (G := G) (Gt := Gt) (G₁ := G₁) (G₂ := G₂) (z := Z s ω) (g := M t ω - M s ω) (r := ∫ u in s..t, β u ω) ht.1.le
      (fun u hu => (D.derivT u ⟨hs.trans hu.1, hu.2.trans ht.2⟩ (Z s ω)).mono (Icc_subset_Icc hs ht.2)) (D.deriv₁ t htT) (D.deriv₂ t htT)
      (fun u hu => osc_growth hC D.growT hs' ⟨hs.trans hu.1, hu.2.trans ht.2⟩ (Z s ω) (norm_nonneg _) (norm_nonneg _) _ (by simp only [sub_self, norm_zero]; positivity))
      (osc_growth hC D.grow₁ hs' htT (Z s ω) (norm_nonneg _) (norm_nonneg _)) (osc_growth (F := (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ) (H := G₂) hC D.grow₂ hs' htT (Z s ω) (norm_nonneg _) (norm_nonneg _))
    have hn : ‖‖Z s ω‖ ^ 1 + ‖M t ω - M s ω‖ ^ 1 + ‖∫ u in s..t, β u ω‖ ^ 1‖ = ‖Z s ω‖ + ‖M t ω - M s ω‖ + ‖∫ u in s..t, β u ω‖ := by
      simp only [pow_one]
      exact Real.norm_of_nonneg (by positivity)
    rw [hn, norm_div, Real.norm_of_nonneg hden.le, div_le_iff₀ hden]
    exact h.trans (mul_le_mul_of_nonneg_right (Real.le_norm_self _) hden.le)

/-- The mean of the absolute Taylor error over `[s,t]` is `o(t-s)`. -/
public theorem error_small (D : ItoData P T S M Z β G Gt G₁ G₂ C p) {s : ℝ} (hs : 0 ≤ s) (hsT : s < T) :
    Tendsto (fun t => (∫ ω, |err M Z β G Gt G₁ G₂ s t ω| ∂P) / (t - s)) (𝓝[>] s) (𝓝 0) := by
  have hpair (t : ℝ) (ht : t ∈ Ioc s T) : (s, t) ∈ Pairs T := ⟨hs, ht.1, ht.2⟩
  have hIcc : ∀ᶠ t in 𝓝[>] s, t ∈ Ioc s T := Ioc_mem_nhdsGT hsT
  have mg (t : ℝ) (ht : t ∈ Ioc s T) : AEStronglyMeasurable (fun ω => ‖(√(t - s))⁻¹ • (M t ω - M s ω)‖ ^ 2) P :=
    (((D.measG (hpair t ht)).const_smul (√(t - s))⁻¹).norm.pow_const 2).aestronglyMeasurable
  have mr (t : ℝ) (ht : t ∈ Ioc s T) : AEStronglyMeasurable (fun ω => ‖(t - s)⁻¹ • ∫ u in s..t, β u ω‖ ^ 1) P :=
    (((D.measR (hpair t ht)).const_smul (t - s)⁻¹).norm.pow_const 1).aestronglyMeasurable
  have bg : BddMoments P (Ioc s T) fun t ω => ‖(√(t - s))⁻¹ • (M t ω - M s ω)‖ ^ 2 := (D.momM.comp (f := fun t : ℝ => (s, t)) hpair).npow 2
  have br : BddMoments P (Ioc s T) fun t ω => ‖(t - s)⁻¹ • ∫ u in s..t, β u ω‖ ^ 1 :=
    ((bddMoments_integral D.measβ D.momβ D.intβ).comp (f := fun t : ℝ => (s, t)) hpair).npow 1
  have bW := ((BddMoments.const (P := P) (J := Ioc s T) (1 : ℝ)).add bg (fun _ _ => aestronglyMeasurable_const) mg).add br (fun t ht => aestronglyMeasurable_const.add (mg t ht)) mr
  have h : Tendsto (fun t => ∫ ω, |err M Z β G Gt G₁ G₂ s t ω / ((t - s) + ‖M t ω - M s ω‖ ^ 2 + ‖∫ u in s..t, β u ω‖)| *
      |1 + ‖(√(t - s))⁻¹ • (M t ω - M s ω)‖ ^ 2 + ‖(t - s)⁻¹ • ∫ u in s..t, β u ω‖ ^ 1| ∂P) (𝓝[>] s) (𝓝 0) := tendsto_integral_mul hIcc
    (fun t ht => ((D.meas_err (hpair t ht)).div ((((D.measG (hpair t ht)).norm.pow_const 2).const_add (t - s)).add (D.measR (hpair t ht)).norm)).aestronglyMeasurable)
    (fun t ht => (aestronglyMeasurable_const.add (mg t ht)).add (mr t ht)) (D.err_moments hs hsT) bW (D.err_path hs hsT)
  refine h.congr' ?_
  filter_upwards [hIcc] with t ht
  have hst : 0 < t - s := sub_pos.2 ht.1
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hden : 0 < (t - s) + ‖M t ω - M s ω‖ ^ 2 + ‖∫ u in s..t, β u ω‖ := by positivity
  have hW : 1 + ‖(√(t - s))⁻¹ • (M t ω - M s ω)‖ ^ 2 + ‖(t - s)⁻¹ • ∫ u in s..t, β u ω‖ ^ 1 = ((t - s) + ‖M t ω - M s ω‖ ^ 2 + ‖∫ u in s..t, β u ω‖) / (t - s) := by
    rw [norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_of_nonneg hst.le, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hst.le]
    field_simp
  dsimp only
  rw [hW, abs_div, abs_div, abs_of_pos hden, abs_of_pos hst]
  field_simp

end ItoData

end Phi44Eps.Proofs.MeanIto
