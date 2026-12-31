module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Uniform inverse bounds over a compact set of regular values

The general part of `JoinContInverseBounds` (P2:L4129–4152): for a `C²` map `F` on an open
set `U` and a compact set `K` of regular values whose preimages stay in a compact subset of `U`,
the roots of `F x = y`, `y ∈ K`, are uniformly bounded in number and separated, `F` has uniform
derivative bounds and a uniform inverse Lipschitz bound near each root, and `‖F x - y‖` is
bounded below away from the roots.
-/

public section

namespace SigmaModel.JoinContInverseBounds

open Filter Topology

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform bounds for `F` on the closed ball of radius `s` about `z`. -/
@[expose] def GoodBall (F : E → G) (U : Set E) (s C : ℝ) (z : E) : Prop :=
  Metric.closedBall z s ⊆ U ∧
  (∀ x ∈ Metric.closedBall z s,
    ‖fderiv ℝ F x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 F x‖ ≤ C ∧ ∀ h : E, ‖h‖ / C ≤ ‖fderiv ℝ F x h‖) ∧
  ∀ x ∈ Metric.closedBall z s, ∀ x' ∈ Metric.closedBall z s, ‖x - x'‖ ≤ C * ‖F x - F x'‖

theorem GoodBall.mono {F : E → G} {U : Set E} {s s' C C' : ℝ} {z : E}
    (h : GoodBall F U s C z) (hs : s' ≤ s) (hC : 0 < C) (hCC : C ≤ C') :
    GoodBall F U s' C' z := by
  have hsub := Metric.closedBall_subset_closedBall (x := z) hs
  refine ⟨hsub.trans h.1, fun x hx => ?_, fun x hx x' hx' => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.2.1 x (hsub hx)
    refine ⟨h1.trans hCC, h2.trans hCC, fun w => le_trans ?_ (h3 w)⟩
    exact div_le_div_of_nonneg_left (norm_nonneg w) hC hCC
  · exact (h.2.2 x (hsub hx) x' (hsub hx')).trans
      (mul_le_mul_of_nonneg_right hCC (norm_nonneg _))

/-- Near a point with invertible derivative the bounds hold, with the same constants at all
nearby centres. -/
theorem exists_goodBall_near {F : E → G} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    {x₀ : E} (hx₀ : x₀ ∈ U) (A : E ≃L[ℝ] G) (hA : (A : E →L[ℝ] G) = fderiv ℝ F x₀) :
    ∃ s C : ℝ, 0 < s ∧ 1 ≤ C ∧ ∀ z ∈ Metric.closedBall x₀ s, GoodBall F U s C z := by
  have hcd : ContDiffAt ℝ 2 F x₀ := hF.contDiffAt (hU.mem_nhds hx₀)
  set N : ℝ := ‖(A.symm : G →L[ℝ] E)‖ + 1 with hN
  have hN0 : 0 < N := by positivity
  set C : ℝ := max 1 (max (‖fderiv ℝ F x₀‖ + 1)
    (max (‖iteratedFDeriv ℝ 2 F x₀‖ + 1) (2 * N))) with hC
  have hC1 : ‖fderiv ℝ F x₀‖ + 1 ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC2 : ‖iteratedFDeriv ℝ 2 F x₀‖ + 1 ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hC3 : 2 * N ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hd1 : ContinuousAt (fderiv ℝ F) x₀ := hcd.continuousAt_fderiv two_ne_zero
  have hd2 : ContinuousAt (iteratedFDeriv ℝ 2 F) x₀ := hcd.continuousAt_iteratedFDeriv le_rfl
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ ‖fderiv ℝ F x‖ < ‖fderiv ℝ F x₀‖ + 1 ∧
      ‖iteratedFDeriv ℝ 2 F x‖ < ‖iteratedFDeriv ℝ 2 F x₀‖ + 1 ∧
      ‖fderiv ℝ F x - fderiv ℝ F x₀‖ < 1 / (2 * N) := by
    refine Filter.Eventually.and (hU.mem_nhds hx₀) (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ ?_))
    · exact hd1.norm.eventually_lt_const (lt_add_one _)
    · exact hd2.norm.eventually_lt_const (lt_add_one _)
    · have h0 : Tendsto (fun x => ‖fderiv ℝ F x - fderiv ℝ F x₀‖) (𝓝 x₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hd1
      exact h0.eventually_lt_const (by positivity)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hAlow : ∀ h : E, ‖h‖ ≤ N * ‖A h‖ := by
    intro h
    have h1 := (A.symm : G →L[ℝ] E).le_opNorm (A h)
    rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by rw [hN]; linarith) (norm_nonneg _))
  refine ⟨ε / 3, C, by positivity, le_max_left _ _, fun z hz => ?_⟩
  have hsub : Metric.closedBall z (ε / 3) ⊆ Metric.ball x₀ ε := by
    refine Metric.closedBall_subset_ball' ?_
    have := Metric.mem_closedBall.mp hz
    linarith
  refine ⟨fun x hx => (hball x (hsub hx)).1, fun x hx => ?_, fun x hx x' hx' => ?_⟩
  · obtain ⟨_, h1, h2, h3⟩ := hball x (hsub hx)
    refine ⟨h1.le.trans hC1, h2.le.trans hC2, fun h => ?_⟩
    have hdiff : ‖fderiv ℝ F x h - A h‖ ≤ 1 / (2 * N) * ‖h‖ := by
      have : fderiv ℝ F x h - A h = (fderiv ℝ F x - fderiv ℝ F x₀) h := by
        rw [← hA]; rfl
      rw [this]
      exact ContinuousLinearMap.le_of_opNorm_le _ h3.le h
    have htri : ‖A h‖ ≤ ‖fderiv ℝ F x h‖ + ‖fderiv ℝ F x h - A h‖ := norm_le_norm_add_norm_sub _ _
    have hlow : ‖h‖ / N ≤ ‖A h‖ := by
      rw [div_le_iff₀' hN0]; exact hAlow h
    have heq : 1 / (2 * N) * ‖h‖ = ‖h‖ / N - ‖h‖ / (2 * N) := by
      field_simp; ring
    have hcomp : ‖h‖ / C ≤ ‖h‖ / (2 * N) :=
      div_le_div_of_nonneg_left (norm_nonneg h) (by positivity) hC3
    linarith
  · have hmv := (convex_ball x₀ ε).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := F)
      (φ := fderiv ℝ F x₀) (C := 1 / (2 * N)) (x := x') (y := x)
      (fun w hw => (hF.contDiffAt (hU.mem_nhds (hball w hw).1)).differentiableAt two_ne_zero)
      (fun w hw => (hball w hw).2.2.2.le) (hsub hx') (hsub hx)
    rw [← hA, ContinuousLinearEquiv.coe_coe] at hmv
    have htri : ‖A (x - x')‖ ≤ ‖F x - F x'‖ + ‖F x - F x' - A (x - x')‖ :=
      norm_le_norm_add_norm_sub _ _
    have hlow := hAlow (x - x')
    have h2 : N * ‖A (x - x')‖ ≤ N * (‖F x - F x'‖ + 1 / (2 * N) * ‖x - x'‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0.le
    have h3 : N * (‖F x - F x'‖ + 1 / (2 * N) * ‖x - x'‖)
        = N * ‖F x - F x'‖ + ‖x - x'‖ / 2 := by
      field_simp
    have h4 : 2 * N * ‖F x - F x'‖ ≤ C * ‖F x - F x'‖ :=
      mul_le_mul_of_nonneg_right hC3 (norm_nonneg _)
    linarith

/-- The bounds are uniform over a compact set of points with invertible derivative. -/
theorem exists_goodBall_of_isCompact {F : E → G} {U Z : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F U) (hZ : IsCompact Z) (hZU : Z ⊆ U)
    (hreg : ∀ x ∈ Z, ∃ A : E ≃L[ℝ] G, (A : E →L[ℝ] G) = fderiv ℝ F x) :
    ∃ s C : ℝ, 0 < s ∧ 1 ≤ C ∧ ∀ z ∈ Z, GoodBall F U s C z := by
  refine hZ.induction_on (p := fun T => ∃ s C : ℝ, 0 < s ∧ 1 ≤ C ∧ ∀ z ∈ T, GoodBall F U s C z)
    ⟨1, 1, one_pos, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨s, C, hs, hC, h⟩
    exact ⟨s, C, hs, hC, fun z hz => h z (hST hz)⟩
  · rintro S T ⟨s, C, hs, hC, h⟩ ⟨s', C', hs', hC', h'⟩
    refine ⟨min s s', max C C', lt_min hs hs', le_max_of_le_left hC, fun z hz => ?_⟩
    rcases hz with hz | hz
    · exact (h z hz).mono (min_le_left _ _) (one_pos.trans_le hC) (le_max_left _ _)
    · exact (h' z hz).mono (min_le_right _ _) (one_pos.trans_le hC') (le_max_right _ _)
  · intro x hx
    obtain ⟨A, hA⟩ := hreg x hx
    obtain ⟨s, C, hs, hC, h⟩ := exists_goodBall_near hU hF (hZU hx) A hA
    exact ⟨Metric.closedBall x s,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hs), s, C, hs, hC, h⟩

/-- Away from the roots, `‖F x - y‖` is bounded below, uniformly for `y` in `K`. -/
theorem exists_le_norm_sub_away_from_roots [CompleteSpace E] {F : E → G} {U Q : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    {K : Set G} (hK : IsCompact K) {e : ℝ} (he : 0 < e)
    (hprop : ∀ x ∈ U, ∀ y ∈ K, ‖F x - y‖ < e → x ∈ Q)
    (hreg : ∀ x ∈ U, F x ∈ K → ∃ A : E ≃L[ℝ] G, (A : E →L[ℝ] G) = fderiv ℝ F x)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ K, ∀ x ∈ U, (∀ z ∈ U, F z = y → ρ ≤ dist x z) → d ≤ ‖F x - y‖ := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ n : ℕ, (0 : ℝ) < min e (1 / ((n : ℝ) + 1)) := fun n => lt_min he (by positivity)
  choose y hy x hx hsep hlt using fun n : ℕ => hcon _ (hpos n)
  have hmem : ∀ n, (x n, y n) ∈ Q ×ˢ K := fun n =>
    ⟨hprop _ (hx n) _ (hy n) ((hlt n).trans_le (min_le_left _ _)), hy n⟩
  obtain ⟨⟨a, b⟩, ⟨haQ, hbK⟩, φ, hφ, hlim⟩ := (hQ.prod hK).tendsto_subseq hmem
  have hxa : Tendsto (fun n => x (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have hyb : Tendsto (fun n => y (φ n)) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
  have haU := hQU haQ
  have hcd : ContDiffAt ℝ 1 F a := hF.contDiffAt (hU.mem_nhds haU)
  have hzero : Tendsto (fun n => F (x (φ n)) - y (φ n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    exact (hlt (φ n)).le.trans (min_le_right _ _)
  have hFab : F a = b := by
    have h1 : Tendsto (fun n => F (x (φ n)) - y (φ n)) atTop (𝓝 (F a - b)) :=
      (hcd.continuousAt.tendsto.comp hxa).sub hyb
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 hzero)
  obtain ⟨A, hA⟩ := hreg a haU (hFab ▸ hbK)
  have hs : HasStrictFDerivAt F (A : E →L[ℝ] G) a := hA ▸ hcd.hasStrictFDerivAt one_ne_zero
  set g := hs.localInverse F A a with hg
  have hzlim : Tendsto (fun n => g (y (φ n))) atTop (𝓝 a) := by
    have h1 : Tendsto g (𝓝 (F a)) (𝓝 (g (F a))) := hs.localInverse_continuousAt
    rw [show g (F a) = a from hs.localInverse_apply_image, hFab] at h1
    exact h1.comp hyb
  have hright : ∀ᶠ n in atTop, F (g (y (φ n))) = y (φ n) := by
    have h1 : ∀ᶠ w in 𝓝 (F a), F (g w) = w := hs.eventually_right_inverse
    rw [hFab] at h1
    exact hyb.eventually h1
  have hfar : ∀ᶠ n in atTop, ρ ≤ dist (x (φ n)) (g (y (φ n))) := by
    filter_upwards [hright, hzlim.eventually (hU.mem_nhds haU)] with n h1 h2
    exact hsep (φ n) _ h2 h1
  have h0 := ge_of_tendsto (hxa.dist hzlim) hfar
  rw [dist_self] at h0
  exact absurd h0 (not_le.mpr hρ)

/-- **Uniform inverse bounds over a compact set of regular values.** `Q` is a compact subset
of `U` containing every point of `U` that `F` maps within `e` of `K`. -/
theorem exists_uniform_inverse_bounds [CompleteSpace E] {F : E → G} {U Q : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    {K : Set G} (hK : IsCompact K) {e : ℝ} (he : 0 < e)
    (hprop : ∀ x ∈ U, ∀ y ∈ K, ‖F x - y‖ < e → x ∈ Q)
    (hreg : ∀ x ∈ U, F x ∈ K → ∃ A : E ≃L[ℝ] G, (A : E →L[ℝ] G) = fderiv ℝ F x) :
    ∃ (M : ℕ) (ρ d C : ℝ), 0 < ρ ∧ 0 < d ∧ 1 ≤ C ∧
    ∀ y ∈ K, ∃ roots : Finset E, roots.card ≤ M ∧
      (∀ x, x ∈ roots ↔ x ∈ U ∧ F x = y) ∧
      (∀ z ∈ roots, Metric.closedBall z (4 * ρ) ⊆ U ∧
        (∀ x ∈ Metric.closedBall z (4 * ρ),
          ‖fderiv ℝ F x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 F x‖ ≤ C ∧
          ∀ h : E, ‖h‖ / C ≤ ‖fderiv ℝ F x h‖) ∧
        ∀ x ∈ Metric.closedBall z ρ, ‖x - z‖ / C ≤ ‖F x - y‖) ∧
      (∀ z ∈ roots, ∀ z' ∈ roots, z ≠ z' → 4 * ρ ≤ dist z z') ∧
      ∀ x ∈ U, (∀ z ∈ roots, ρ ≤ dist x z) → d ≤ ‖F x - y‖ := by
  set Z : Set E := Q ∩ F ⁻¹' K with hZdef
  have hZ : IsCompact Z := hQ.of_isClosed_subset
    ((hF.continuousOn.mono hQU).preimage_isClosed_of_isClosed hQ.isClosed hK.isClosed)
    Set.inter_subset_left
  have hmemZ : ∀ x ∈ U, F x ∈ K → x ∈ Z := fun x hx hFx =>
    ⟨hprop x hx (F x) hFx (by simpa using he), hFx⟩
  obtain ⟨s, C, hs, hC, hgood⟩ := exists_goodBall_of_isCompact hU hF hZ
    (Set.inter_subset_left.trans hQU) (fun x hx => hreg x (hQU hx.1) hx.2)
  have hρ : 0 < s / 4 := by positivity
  have h4 : 4 * (s / 4) = s := by ring
  obtain ⟨d, hd, hfar⟩ := exists_le_norm_sub_away_from_roots hU (hF.of_le one_le_two) hQ hQU hK
    he hprop hreg hρ
  obtain ⟨T, -, hT, hcover⟩ := hZ.finite_cover_balls (half_pos hs)
  refine ⟨T.ncard, s / 4, d, C, hρ, hd, hC, fun y hy => ?_⟩
  set S : Set E := {x | x ∈ U ∧ F x = y} with hS
  have hSZ : ∀ z ∈ S, z ∈ Z := fun z hz => hmemZ z hz.1 (hz.2 ▸ hy)
  have huniq : ∀ z ∈ S, ∀ z' ∈ S, dist z z' ≤ s → z = z' := by
    intro z hz z' hz' hzz
    have h := (hgood z (hSZ z hz)).2.2 z (Metric.mem_closedBall_self hs.le) z'
      (by rwa [Metric.mem_closedBall, dist_comm])
    rw [hz.2, hz'.2, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hcentre : ∀ z, ∃ c, z ∈ S → c ∈ T ∧ dist z c < s / 2 := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp (hcover (hSZ z hz))
      exact ⟨c, fun _ => ⟨hc, hzc⟩⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose c hc using hcentre
  have hinj : Set.InjOn c S := by
    intro z hz z' hz' h
    refine huniq z hz z' hz' ?_
    have h1 := (hc z hz).2
    have h2 := (hc z' hz').2
    rw [← h] at h2
    linarith [dist_triangle_right z z' (c z)]
  have himg : c '' S ⊆ T := Set.image_subset_iff.mpr fun z hz => (hc z hz).1
  have hfin : S.Finite := Set.Finite.of_finite_image (hT.subset himg) hinj
  have hmem : ∀ x, x ∈ hfin.toFinset ↔ x ∈ U ∧ F x = y := fun x => hfin.mem_toFinset
  refine ⟨hfin.toFinset, ?_, hmem, fun z hz => ?_, fun z hz z' hz' hne => ?_,
    fun x hx hsep => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card S hfin]
    exact Set.ncard_le_ncard_of_injOn c (fun z hz => (hc z hz).1) hinj hT
  · have hzS : z ∈ S := (hmem z).mp hz
    have hg := hgood z (hSZ z hzS)
    rw [h4]
    refine ⟨hg.1, hg.2.1, fun x hx => ?_⟩
    have hx' : x ∈ Metric.closedBall z s :=
      Metric.closedBall_subset_closedBall (by linarith) hx
    have h := hg.2.2 x hx' z (Metric.mem_closedBall_self hs.le)
    rw [hzS.2] at h
    rwa [div_le_iff₀' (one_pos.trans_le hC)]
  · rw [h4]
    by_contra hlt
    exact hne (huniq z ((hmem z).mp hz) z' ((hmem z').mp hz') (not_le.mp hlt).le)
  · exact hfar y hy x hx fun z hz hFz => hsep z ((hmem z).mpr ⟨hz, hFz⟩)

end SigmaModel.JoinContInverseBounds
