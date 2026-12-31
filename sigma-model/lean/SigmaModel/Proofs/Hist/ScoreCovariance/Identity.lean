module

public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.PartitionSmooth.Closed.HistoryPartitionSmooth
public import SigmaModel.Proofs.Hist.ScoreCovariance.DensityDerivative
public import SigmaModel.Proofs.Hist.ScoreCovariance.IdentityBound

/-!
# HistoryScoreIdentity (u.hist.score, P2:L1997–2001)

`∂ π[F] = π[∂F] + Cov_π(∂ log w, F)` for a complex test. The derivative of the weights is
bounded at fixed volume, uniformly over collections (`weight_bound`), and the normalized
integrals are differentiated by dominated convergence (`hasFDerivAt_normalized_integral`).

The finiteness, measurability and normalization of the history law, the compact set of
reconstructed states and the smoothness of the weights are `HistoryNormalisation`,
`HistoryInverseSupport` and `HistoryPartitionSmooth`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.CompactMinimumTools
open scoped Topology

namespace SigmaModel

open HistoryScoreIdentity

/-- u.hist.score, P2:L1997–2001. -/
theorem HistoryScoreIdentity.proof : HistoryScoreIdentity.Stmt := by
  have hSmooth := HistoryPartitionSmooth.proof
  have hNorm := HistoryNormalisation.proof
  have hSupport := HistoryInverseSupport.proof
  intro n hn C P c₀ cPath hC hc₀ hcP R hR _ X Y J _ _ _ _ _ _ d hp hs E hE F hFm hFC hFb
    r₀ hr₀ z v hv
  obtain ⟨hfin, -, hwm, -, -, hN⟩ :=
    hNorm n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hp hs E hE
  have hsm := ((hSmooth n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hp hs).1 E hE).2
  have hsup := (hSupport n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hp hs).2.1
  set q₀ := joinState r₀ with hq₀
  set p₀ := sv q₀ with hp₀
  set e : X ⊕ Y → Amb n := Pi.single z v with he
  set U : Set (X ⊕ Y → Amb n) := ambientChart (splitState ⁻¹' d.chart) with hU
  have hUo : IsOpen U := isOpen_stateChart hp.domains.1
  -- a compact ambient ball and uniform bounds there
  obtain ⟨ρ, hρ0, hρ, hBU, K, hK, hKc, hmemK⟩ := exists_ball hp.domains.1 hr₀
  obtain ⟨K', hK', hK'c, hundo⟩ := hsup K hK hKc
  obtain ⟨Mw, Mw', hMw⟩ := weight_bound hp hs (E := E) hK hKc hK' hK'c hundo
  obtain ⟨MF, hMF0, hMF⟩ := hFb K hK hKc
  set Wf : (X ⊕ Y → Amb n) → d.Collection → ℂ :=
    fun u γ => normalizedExtension (fun q => F (splitState q, γ)) u with hWf
  have hWfd : ∀ γ, ∀ u ∈ U, DifferentiableAt ℝ (fun w => Wf w γ) u := fun γ u hu =>
    ((hFC γ).contDiffAt (hUo.mem_nhds hu)).differentiableAt one_ne_zero
  have hWwd : ∀ γ, ∀ u ∈ U, DifferentiableAt ℝ (fun w => ambWeight E w γ) u := fun γ u hu =>
    ((hsm γ).contDiffAt (hUo.mem_nhds hu)).differentiableAt (by simp)
  have hFv : ∀ q : Config (X ⊕ Y) n, splitState q ∈ K → ∀ γ, ‖F (splitState q, γ)‖ ≤ MF :=
    fun q hq γ => (le_add_of_nonneg_right (norm_nonneg _)).trans (hMF _ hq γ z v hv)
  have hFj : ∀ q : Config (X ⊕ Y) n, splitState q ∈ K → ∀ γ,
      ‖fderiv ℝ (fun w => Wf w γ) (sv q)‖ ≤ Fintype.card (X ⊕ Y) * MF := by
    intro q hq γ
    refine opNorm_le_coords _ hMF0 fun x w hw => ?_
    have h := (le_add_of_nonneg_left (norm_nonneg _)).trans (hMF _ hq γ x w hw)
    unfold complexJet jet at h
    rw [join_split, iteratedFDeriv_one_apply] at h
    simp only [Matrix.cons_val_fin_one] at h
    exact h
  set s : Set (X ⊕ Y → Amb n) := Metric.ball p₀ ρ with hsdef
  have hsB : s ⊆ Metric.closedBall p₀ ρ := Metric.ball_subset_closedBall
  have hsn : s ∈ 𝓝 p₀ := Metric.ball_mem_nhds _ hρ0
  have hp₀s : p₀ ∈ s := Metric.mem_ball_self hρ0
  have hnear : ∀ u ∈ s, ‖u - sv q₀‖ ≤ 1 / 2 := fun u hu =>
    (mem_closedBall_iff_norm.mp (hsB hu)).trans hρ
  have hunitU : ∀ u ∈ s, ∀ hne : ∀ x, u x ≠ 0, sv (unitAt u hne) ∈ U := fun u hu hne =>
    chart_ambient_coe _ (show splitState (unitAt u hne) ∈ d.chart from
      hKc (hmemK u (hsB hu) hne))
  have hWwb : ∀ u ∈ s, ∀ γ, ‖ambWeight E u γ‖ ≤ Mw ∧
      ‖fderiv ℝ (fun w => ambWeight E w γ) u‖ ≤ 2 * Mw' := by
    intro u hu γ
    have hne := (hBU (hsB hu)).1
    have hm := hMw γ (unitAt u hne) (hmemK u (hsB hu) hne)
    refine ⟨?_, (norm_fderiv_le_of_near q₀ (hnear u hu) hne
      (hWwd γ _ (hunitU u hu hne))).trans (mul_le_mul_of_nonneg_left hm.2 (by norm_num))⟩
    rw [ambWeight, ext_of_regular _ hne, Real.norm_eq_abs]
    exact hm.1
  have hWfb : ∀ u ∈ s, ∀ γ, ‖Wf u γ‖ ≤ MF ∧
      ‖fderiv ℝ (fun w => Wf w γ) u‖ ≤ 2 * (Fintype.card (X ⊕ Y) * MF) := by
    intro u hu γ
    have hne := (hBU (hsB hu)).1
    have hm := hmemK u (hsB hu) hne
    refine ⟨?_, (norm_fderiv_le_of_near q₀ (hnear u hu) hne
      (hWfd γ _ (hunitU u hu hne))).trans
        (mul_le_mul_of_nonneg_left (hFj _ hm γ) (by norm_num))⟩
    simp only [hWf, ext_of_regular _ hne]
    exact hFv _ hm γ
  -- measurability
  have hwm' : ∀ r : State X Y n, Measurable fun γ : d.Collection => d.weight E r γ :=
    fun r => hwm.comp (measurable_const.prodMk measurable_id)
  have hWwm : ∀ u, StronglyMeasurable (ambWeight E u) := by
    intro u
    by_cases h : ∀ x, u x ≠ 0
    · have : ambWeight E u = fun γ : d.Collection => d.weight E (splitState (unitAt u h)) γ :=
        funext fun γ => ext_of_regular _ h
      exact this ▸ (hwm' _).stronglyMeasurable
    · have : ambWeight E u = fun _ : d.Collection => (0 : ℝ) :=
        funext fun γ => ext_of_not_regular _ h
      exact this ▸ stronglyMeasurable_const
  have hWfm : ∀ u, StronglyMeasurable (Wf u) := by
    intro u
    by_cases h : ∀ x, u x ≠ 0
    · have : Wf u = fun γ => F (splitState (unitAt u h), γ) :=
        funext fun γ => ext_of_regular _ h
      exact this ▸ (hFm.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    · have : Wf u = fun _ => 0 := funext fun γ => ext_of_not_regular _ h
      exact this ▸ stronglyMeasurable_const
  -- the data at the base state
  have hw₀ : ambWeight E p₀ = fun γ : d.Collection => d.weight E r₀ γ :=
    funext fun γ => ext_sv _ q₀
  have hf₀ : Wf p₀ = fun γ => F (r₀, γ) := funext fun γ => ext_sv _ q₀
  have hZv : (∫ γ, ambWeight E p₀ γ ∂(d.weights E).reference) = d.Z E r₀ := by
    rw [hw₀]
    rfl
  have hZ0 : 0 < ∫ γ, ambWeight E p₀ γ ∂(d.weights E).reference :=
    hZv ▸ lt_of_lt_of_le zero_lt_one (hN r₀ hr₀).2.1
  obtain ⟨D, hD, hDe⟩ := hasFDerivAt_normalized_integral (d.weights E).reference
    (W := ambWeight E) (f := Wf) hsn hWwm hWfm (fun γ => ambWeight_nonneg E _ γ) hZ0
    (fun γ u hu => hWwd γ u (hBU (hsB hu))) (fun γ u hu => hWfd γ u (hBU (hsB hu)))
    hWwb hWfb e (d.score E r₀ z v) (fun γ => score_mul_weight (hWwd γ _ (hBU (hsB hp₀s))) z v)
  have hlaw : ((d.weights E).reference.withDensity fun γ => ENNReal.ofReal
      (ambWeight E p₀ γ / ∫ η, ambWeight E p₀ η ∂(d.weights E).reference)) = d.π E r₀ := by
    rw [hZv, hw₀]
    rfl
  rw [hlaw, hf₀] at hDe
  -- the integral of the test is the quotient near the base point
  have hΦ : normalizedExtension ((fun r => ∫ γ, F (r, γ) ∂d.π E r) ∘ splitState) =ᶠ[𝓝 p₀]
      fun u => (∫ γ, ambWeight E u γ ∂(d.weights E).reference)⁻¹ •
        ∫ γ, ambWeight E u γ • Wf u γ ∂(d.weights E).reference := by
    filter_upwards [hsn] with u hu
    have hne := (hBU (hsB hu)).1
    have hZu : 0 < d.Z E (splitState (unitAt u hne)) :=
      lt_of_lt_of_le zero_lt_one (hN _ (hKc (hmemK u (hsB hu) hne))).2.1
    have h1 : ambWeight E u = fun γ : d.Collection =>
        d.weight E (splitState (unitAt u hne)) γ := funext fun γ => ext_of_regular _ hne
    have h2 : Wf u = fun γ => F (splitState (unitAt u hne), γ) :=
      funext fun γ => ext_of_regular _ hne
    rw [ext_of_regular _ hne, h1, h2]
    exact (integral_density (hwm' _)
      (fun γ => HistoryScoreCovariance.weight_nonneg d _ _ _) hZu _).1
  have hjet : ∀ γ, complexJet (fun r' => F (r', γ)) r₀ ![z] ![v] =
      fderiv ℝ (fun w => Wf w γ) p₀ e := by
    intro γ
    unfold complexJet jet
    rw [iteratedFDeriv_one_apply]
    simp only [Matrix.cons_val_fin_one]
    rfl
  have hlhs : complexJet (fun r' => ∫ γ, F (r', γ) ∂d.π E r') r₀ ![z] ![v] = D e := by
    unfold complexJet jet
    rw [iteratedFDeriv_one_apply]
    simp only [Matrix.cons_val_fin_one]
    change fderiv ℝ (normalizedExtension
      ((fun r => ∫ γ, F (r, γ) ∂d.π E r) ∘ splitState)) p₀ e = _
    rw [hΦ.fderiv_eq, hD.fderiv]
  simp only [hjet]
  rw [hlhs]
  exact hDe

end SigmaModel
