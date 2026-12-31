module

public import SigmaModel.Proofs.Stiff.WallLimit.Setup

/-!
# ConditionalWallLimit: the block means do not vanish (P2:L2516–2517)

The observation cost is not continuous where a block mean vanishes, since the normalized mean
jumps there. The convexity hypothesis contains smoothness of the approximating potential at the
base field, so every block mean is nonzero for every tangent coordinate.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.CompactLocalCentres
open scoped Topology Matrix

namespace SigmaModel.ConditionalWallLimit

noncomputable section

variable {d : ℕ} {g : Grid}

/-- The cost against a normalized vector is discontinuous at a simple zero of the vector. -/
theorem not_continuousAt_hat {m : ℝ → Amb (d+1)} {D v : Amb (d+1)} (hm : HasDerivAt m D 0)
    (h0 : m 0 = 0) (hD : D ≠ 0) (hv : ‖v‖ = 1) :
    ¬ ContinuousAt (fun t => ‖v - hat (m t)‖^2/2) 0 := by
  intro hc
  have hs : Tendsto (fun t => t⁻¹ • m t) (𝓝[≠] (0 : ℝ)) (𝓝 D) := by
    have := hm.tendsto_slope_zero
    simpa [h0] using this
  have hhat : ContinuousAt (hat : Amb (d+1) → Amb (d+1)) D :=
    (Setup.contDiffAt_hat (d := d) (n := 0) contDiffAt_id hD).continuousAt
  have hpos : ∀ t : ℝ, 0 < t → hat (m t) = hat (t⁻¹ • m t) := by
    intro t ht
    have h1 : 0 < t⁻¹ := inv_pos.2 ht
    rw [hat, hat, norm_smul, Real.norm_of_nonneg h1.le, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ h1.ne', one_mul]
  have hneg : ∀ t : ℝ, t < 0 → hat (m t) = -hat (t⁻¹ • m t) := by
    intro t ht
    have h1 : t⁻¹ < 0 := inv_lt_zero.2 ht
    rw [hat, hat, norm_smul, Real.norm_of_nonpos h1.le, smul_smul, mul_inv, mul_right_comm,
      inv_neg, neg_mul, inv_mul_cancel₀ h1.ne, neg_one_mul, neg_smul, neg_neg]
  have hR : Tendsto (fun t => ‖v - hat (m t)‖^2/2) (𝓝[>] (0 : ℝ))
      (𝓝 (‖v - hat D‖^2/2)) := by
    have h := ((tendsto_const_nhds (x := v)).sub
      (hhat.tendsto.comp (hs.mono_left (nhdsGT_le_nhdsNE 0)))).norm.pow 2 |>.div_const 2
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, hpos t ht]
  have hL : Tendsto (fun t => ‖v - hat (m t)‖^2/2) (𝓝[<] (0 : ℝ))
      (𝓝 (‖v + hat D‖^2/2)) := by
    have h := ((tendsto_const_nhds (x := v)).add
      (hhat.tendsto.comp (hs.mono_left (nhdsLT_le_nhdsNE 0)))).norm.pow 2 |>.div_const 2
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, hneg t ht, sub_neg_eq_add]
  have e1 := tendsto_nhds_unique hR (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have e2 := tendsto_nhds_unique hL (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have h00 : hat (0 : Amb (d+1)) = 0 := smul_zero _
  rw [h0, h00, sub_zero, hv] at e1 e2
  have hD1 : ‖hat D‖ = 1 := by
    rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hD)]
  rw [norm_sub_sq_real, hv, hD1] at e1
  rw [norm_add_sq_real, hv, hD1] at e2
  linarith

/-- A curve of one site coordinate along which the spin moves with nonzero speed. -/
theorem exists_spin_curve (hd : 2 ≤ d) {T : Amb (d+1)} (e : Amb d →ₗᵢ[ℝ] Amb (d+1))
    (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) (v₀ : Amb d) :
    ∃ (ζ : ℝ → Amb d) (D : Amb (d+1)), Continuous ζ ∧
      cutCoord χ τ (ζ 0) = cutCoord χ τ v₀ ∧ D ≠ 0 ∧
      HasDerivAt (fun t => spinAt T e (cutCoord χ τ (ζ t))) D 0 := by
  by_cases h0 : cutCoord χ τ v₀ = 0
  · obtain ⟨a, ha⟩ : ∃ a : Amb d, ‖a‖ = 1 :=
      ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
    refine ⟨fun t => t • a, e a, continuous_id.smul continuous_const, ?_, ?_, ?_⟩
    · rw [h0]
      simp [cutCoord]
    · intro h
      have := congrArg norm h
      rw [e.norm_map, ha, norm_zero] at this
      exact one_ne_zero this
    have he : (fun t : ℝ => spinAt T e (cutCoord χ τ (t • a))) =ᶠ[𝓝 0]
        fun t => Real.sqrt (1 - t^2) • T + t • e a := by
      have hlt : ∀ᶠ t : ℝ in 𝓝 0, |t| < τ/32 :=
        (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const (by positivity)
      filter_upwards [hlt] with t ht
      have hn : ‖t • a‖ = |t| := by rw [norm_smul, ha, mul_one, Real.norm_eq_abs]
      have h1 : ‖t • a‖ / τ ≤ 1/32 := by
        rw [hn, div_le_iff₀ hτ]
        linarith
      rw [cutCoord, χ.one _ h1, one_smul, spinAt, hn, sq_abs, map_smul]
    refine HasDerivAt.congr_of_eventuallyEq ?_ he
    have hsq : HasDerivAt (fun t : ℝ => 1 - t^2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_sub 1
    have hr : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t^2)) 0 0 := by
      simpa using hsq.sqrt (by norm_num)
    have h := (hr.smul_const T).add ((hasDerivAt_id (0 : ℝ)).smul_const (e a))
    rwa [zero_smul, zero_add, one_smul] at h
  · have hv0 : v₀ ≠ 0 := fun h => h0 (by simp [h, cutCoord])
    have hk : χ.f (‖v₀‖ / τ) ≠ 0 := fun h => h0 (by simp [cutCoord, h])
    obtain ⟨b, hb, hbv⟩ : ∃ b : Amb d, ‖b‖ = ‖v₀‖ ∧ inner ℝ v₀ b = 0 := by
      have hrank := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₀)
      rw [finrank_span_singleton hv0, finrank_euclideanSpace_fin] at hrank
      have hne : (ℝ ∙ v₀)ᗮ ≠ ⊥ := by
        intro h
        rw [h, finrank_bot] at hrank
        omega
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hwv := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw
      refine ⟨(‖v₀‖ / ‖w‖) • w, ?_, ?_⟩
      · rw [norm_smul, norm_div, norm_norm, norm_norm,
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw0)]
      · rw [real_inner_smul_right, hwv, mul_zero]
    set k := χ.f (‖v₀‖ / τ) with hkd
    refine ⟨fun t => Real.cos t • v₀ + Real.sin t • b, e (k • b),
      (Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const), by simp, ?_, ?_⟩
    · intro h
      have h1 : k • b = 0 := e.injective (h.trans e.map_zero.symm)
      rcases smul_eq_zero.1 h1 with h2 | h2
      · exact hk h2
      · exact hv0 (norm_eq_zero.1 (by rw [← hb, h2, norm_zero]))
    have hn : ∀ t, ‖Real.cos t • v₀ + Real.sin t • b‖ = ‖v₀‖ := by
      intro t
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hbv, mul_zero,
        mul_zero, mul_zero, add_zero, norm_smul, norm_smul, hb, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← add_mul, Real.cos_sq_add_sin_sq,
        one_mul]
    have he : (fun t => spinAt T e (cutCoord χ τ (Real.cos t • v₀ + Real.sin t • b))) =
        fun t => Real.sqrt (1 - ‖k • v₀‖^2) • T +
          (Real.cos t • e (k • v₀) + Real.sin t • e (k • b)) := by
      funext t
      have h1 : cutCoord χ τ (Real.cos t • v₀ + Real.sin t • b) =
          Real.cos t • (k • v₀) + Real.sin t • (k • b) := by
        rw [cutCoord, hn, ← hkd, smul_add, smul_comm k (Real.cos t),
          smul_comm k (Real.sin t)]
      have h2 : ‖Real.cos t • (k • v₀) + Real.sin t • (k • b)‖ = ‖k • v₀‖ := by
        rw [smul_comm (Real.cos t) k, smul_comm (Real.sin t) k, ← smul_add, norm_smul, hn,
          norm_smul]
      rw [spinAt, h1, h2, map_add, map_smul e (Real.cos t), map_smul e (Real.sin t)]
    rw [he]
    have h := (((Real.hasDerivAt_cos 0).smul_const (e (k • v₀))).add
      ((Real.hasDerivAt_sin 0).smul_const (e (k • b)))).const_add
        (Real.sqrt (1 - ‖k • v₀‖^2) • T)
    rwa [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, zero_add, one_smul] at h

/-- A curve of coordinates that moves one site only. -/
theorem exists_site_curve {X : Type} [DecidableEq X] (z : EuclidCoords X d) (x₀ : X)
    (ζ : ℝ → Amb d) (hζ : Continuous ζ) :
    ∃ Z : ℝ → EuclidCoords X d, Continuous Z ∧
      ∀ t x, euclidSite (Z t) x = if x = x₀ then ζ t else euclidSite z x := by
  refine ⟨fun t p => if p.1 = x₀ then ζ t p.2 else z p, ?_, fun t x => ?_⟩
  · refine continuous_pi fun p => ?_
    by_cases h : p.1 = x₀
    · simp only [h, ite_true]
      exact (PiLp.continuous_apply 2 _ p.2).comp hζ
    · simp only [h, ite_false]
      exact continuous_const
  · ext a
    by_cases h : x = x₀
    · simp [euclidSite, h]
    · simp [euclidSite, h]

namespace Setup

variable (S : Setup g d)

/-- The unit configuration of a field of unit vectors. -/
@[expose] def unitCfg {X : Type} (v : X → Amb (d+1)) (h : ∀ x, ‖v x‖ = 1) : Config X (d+1) :=
  fun x => ⟨v x, by simp [h x]⟩

theorem Zl_coe (q : Config g.X (d+1)) (V : Config g.Y (d+1)) :
    S.Zl (Sum.elim (fun x => (q x : Amb (d+1))) (fun Y => (V Y : Amb (d+1)))) =
      S.D.Z (q, V) := by
  have h : (Sum.elim (fun x => (q x : Amb (d+1))) (fun Y => (V Y : Amb (d+1)))) =
      fun z => (joinState (q, V) z : Amb (d+1)) := by
    funext z
    cases z <;> rfl
  rw [Zl, h, normalizedExtension_coe]
  rfl

theorem elim_mem_history {v : g.X → Amb (d+1)} {w : g.Y → Amb (d+1)}
    (hv : v ∈ ambientChart (chart S.D.tests.τ))
    (hw : w ∈ ambientChart (chart (4 * S.D.tests.τ))) :
    Sum.elim v w ∈ ambientChart (splitState ⁻¹' S.D.HistoryDomain) := by
  obtain ⟨hv0, hvc⟩ := hv
  obtain ⟨hw0, hwc⟩ := hw
  have h0 : ∀ z, Sum.elim v w z ≠ 0 := fun z => by
    cases z
    · exact hv0 _
    · exact hw0 _
  exact ⟨h0, hvc, hwc⟩

theorem Zl_pos {v : g.X → Amb (d+1)} {w : g.Y → Amb (d+1)}
    (hv : v ∈ ambientChart (chart S.D.tests.τ))
    (hw : w ∈ ambientChart (chart (4 * S.D.tests.τ))) : 0 < S.Zl (Sum.elim v w) := by
  have h := S.elim_mem_history hv hw
  obtain ⟨h0, hc⟩ := h
  rw [Zl, normalizedExtension, dite_eq_left h0]
  exact S.history.2.2.1 _ hc

theorem contDiffAt_Zl {v : g.X → Amb (d+1)} {w : g.Y → Amb (d+1)}
    (hv : v ∈ ambientChart (chart S.D.tests.τ))
    (hw : w ∈ ambientChart (chart (4 * S.D.tests.τ))) :
    ContDiffAt ℝ (⊤ : ℕ∞) S.Zl (Sum.elim v w) :=
  S.Z_smooth.contDiffAt (S.isOpen_history.mem_nhds (S.elim_mem_history hv hw))

theorem contDiffAt_U {v : g.X → Amb (d+1)} (hv : v ∈ ambientChart (chart S.D.tests.τ)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension S.D.incoming.U) v :=
  S.stepRegular.1.contDiffAt ((isOpen_ambientChart _ (isOpen_chart _)).mem_nhds hv)

theorem w0_dom4 : S.w0 ∈ ambientChart (chart (4 * S.D.tests.τ)) :=
  S.dom4 (ambientChart_coe _ S.V S.V_mem)

theorem q_eq (z : EuclidCoords g.X d) : S.D.q S.V S.E z = S.spin S.w0 (S.cut z) := by
  funext x
  simp only [ConditionalData.q, spin, tanF_w0, frm_w0, S.site_cut]

theorem centreCoord_eq (x : g.X) : S.D.centreCoord S.V S.E x = S.cco S.w0 x := by
  simp only [ConditionalData.centreCoord, cco, frameCoord, frm_w0, cenF_w0]

theorem continuous_radial_site (z0 : Amb d) (x : g.X) :
    Continuous fun z : EuclidCoords g.X d => radialChord S.D.radial (euclidSite z x) z0 := by
  have hc := continuous_site (d := d) x
  have hG : Continuous fun z : EuclidCoords g.X d => radialG S.D.radial ‖euclidSite z x‖ :=
    (radialG_continuousOn S.D.radial).comp_continuous hc.norm fun z => norm_nonneg _
  exact (continuous_const.add (continuous_const.mul hG)).sub (continuous_const.inner hc)

/-- The observation cost at the base field. -/
@[expose] def obsCost (z : EuclidCoords g.X d) : ℝ :=
  ∑ Y, ‖(S.V Y : Amb (d+1)) - hat (S.meanF S.w0 (S.cut z) Y)‖^2/2

theorem continuous_obsCost : Continuous S.obsCost := by
  obtain ⟨γ, N₀, _, hconv⟩ := S.convex
  have hWM : Continuous (S.D.WM S.V S.E N₀) := (hconv N₀ le_rfl).2.1.1.continuous
  have hτ := S.tau_pos
  have hτ1 := S.tau_lt
  have hu : ∀ z x, ‖euclidSite (S.cut z) x‖ ≤ S.D.tests.τ/16 := S.norm_site_cut_le
  have hu1 : ∀ z x, ‖euclidSite (S.cut z) x‖ < 1 := fun z x => (hu z x).trans_lt (by linarith)
  have hmem : ∀ z, S.spin S.w0 (S.cut z) ∈ ambientChart (chart S.D.tests.τ) := fun z =>
    S.spin_w0_chart (hu z)
  have hspin : ∀ (z : EuclidCoords g.X d) (x : g.X), ‖S.spin S.w0 (S.cut z) x‖ = 1 := by
    intro z x
    simp only [spin, tanF_w0, frm_w0, S.E_eq]
    exact norm_spinAt _ (S.norm_pred x) (S.pred_tangent x) (hu1 z x).le
  have hq : Continuous fun z => S.spin S.w0 (S.cut z) := by
    refine continuous_pi fun x => ?_
    have h : (fun z => S.spin S.w0 (S.cut z) x) = fun z =>
        Real.sqrt (1 - ‖euclidSite (S.cut z) x‖^2) • S.D.pred S.V x +
          S.eiso x (euclidSite (S.cut z) x) := by
      funext z
      simp only [spin, spinAt, tanF_w0, frm_w0, S.E_eq]
    rw [h]
    have hs : Continuous fun z => euclidSite (S.cut z) x :=
      (continuous_site x).comp S.continuous_cut
    exact ((Real.continuous_sqrt.comp (continuous_const.sub (hs.norm.pow 2))).smul
      continuous_const).add ((S.eiso x).continuous.comp hs)
  have hU : Continuous fun z => normalizedExtension S.D.incoming.U (S.spin S.w0 (S.cut z)) :=
    continuous_iff_continuousAt.2 fun z =>
      ((S.contDiffAt_U (hmem z)).continuousAt.tendsto.comp (hq.tendsto z) :)
  have helim : Continuous fun z => (Sum.elim (S.spin S.w0 (S.cut z)) S.w0 :
      g.X ⊕ g.Y → Amb (d+1)) := by
    refine continuous_pi fun i => ?_
    cases i with
    | inl x => exact (continuous_apply x).comp hq
    | inr Y => exact continuous_const
  have hZ : Continuous fun z => Real.log (S.Zl (Sum.elim (S.spin S.w0 (S.cut z)) S.w0)) := by
    have h : Continuous fun z => S.Zl (Sum.elim (S.spin S.w0 (S.cut z)) S.w0) :=
      continuous_iff_continuousAt.2 fun z =>
        ((S.contDiffAt_Zl (hmem z) S.w0_dom4).continuousAt.tendsto.comp (helim.tendsto z) :)
    exact h.log fun z => (S.Zl_pos (hmem z) S.w0_dom4).ne'
  have hquad : ∀ f : EuclidCoords g.X d → g.X → Amb d, (∀ x, Continuous fun z => f z x) →
      Continuous fun z => S.D.quad S.E (f z) := by
    intro f hf
    refine (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_const.mul ?_).div_const 2
    simp only [S.E_eq]
    exact ((S.eiso x).continuous.comp (hf x)).inner ((S.eiso y).continuous.comp (hf y))
  have hcutc : ∀ x : g.X, Continuous fun z : EuclidCoords g.X d =>
      cutCoord S.D.trunc S.D.tests.τ (euclidSite z x) := by
    intro x
    have h : (fun z : EuclidCoords g.X d => cutCoord S.D.trunc S.D.tests.τ (euclidSite z x)) =
        fun z => euclidSite (S.cut z) x := funext fun z => (S.site_cut z x).symm
    rw [h]
    exact (continuous_site x).comp S.continuous_cut
  have hlog : Continuous fun z : EuclidCoords g.X d =>
      ∑ x : g.X, Real.log (1 - ‖cutCoord S.D.trunc S.D.tests.τ (euclidSite z x)‖^2) := by
    refine continuous_finsetSum _ fun x _ => ?_
    refine (continuous_const.sub ((hcutc x).norm.pow 2)).log fun z => ?_
    change 1 - ‖cutCoord S.D.trunc S.D.tests.τ (euclidSite z x)‖^2 ≠ 0
    rw [← S.site_cut]
    have := pow_lt_one₀ (norm_nonneg _) (hu1 z x) two_ne_zero
    exact (sub_pos.2 this).ne'
  have hsite : ∀ x, Continuous fun z : EuclidCoords g.X d =>
      penExtension S.D.tests S.D.penCut
          (radialChord S.D.radial (euclidSite z x) (S.cco S.w0 x)) +
        wallApprox S.D.tests S.D.wallCut N₀
          (radialChord S.D.radial (euclidSite z x) (S.cco S.w0 x)) / S.D.b := by
    intro x
    have hs := S.continuous_radial_site (S.cco S.w0 x) x
    have hp := (penExtension_contDiff S.kd_pos S.D.penCut).continuous
    have hw : Continuous (wallApprox S.D.tests S.D.wallCut N₀) := by
      have h : wallApprox S.D.tests S.D.wallCut N₀ =
          prim (wallWeight S.D.tests S.D.wallCut N₀) := funext (wallApprox_eq _ _ _)
      rw [h]
      exact (prim_contDiff (wallWeight_contDiff (wallFacts S.valid) _ _)).continuous
    exact (hp.comp hs).add ((hw.comp hs).div_const _)
  have hrest : Continuous fun z =>
      normalizedExtension S.D.incoming.U (S.spin S.w0 (S.cut z)) +
        S.D.quad S.E (euclidSite z) -
        S.D.quad S.E (fun x => cutCoord S.D.trunc S.D.tests.τ (euclidSite z x)) +
        (∑ x, Real.log (1 - ‖cutCoord S.D.trunc S.D.tests.τ (euclidSite z x)‖^2)) /
          (2 * S.D.b) +
        (-Real.log (S.Zl (Sum.elim (S.spin S.w0 (S.cut z)) S.w0)) / S.D.b +
          ∑ x, (penExtension S.D.tests S.D.penCut
              (radialChord S.D.radial (euclidSite z x) (S.cco S.w0 x)) +
            wallApprox S.D.tests S.D.wallCut N₀
              (radialChord S.D.radial (euclidSite z x) (S.cco S.w0 x)) / S.D.b)) :=
    (((hU.add (hquad _ fun x => continuous_site x)).sub (hquad _ hcutc)).add
      (hlog.div_const _)).add ((hZ.neg.div_const _).add
        (continuous_finsetSum _ fun x _ => hsite x))
  refine (hWM.sub hrest).congr fun z => ?_
  have h0 : ∀ x, S.spin S.w0 (S.cut z) x ≠ 0 := by
    intro x h
    have := hspin z x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  set q := unitCfg _ (hspin z) with hqd
  have hqc : (fun x => (q x : Amb (d+1))) = S.spin S.w0 (S.cut z) := rfl
  have hW : normalizedExtension (fun q => S.D.incoming.U q + g.Wzero S.D.φ q S.V)
      (S.spin S.w0 (S.cut z)) =
      normalizedExtension S.D.incoming.U (S.spin S.w0 (S.cut z)) + S.obsCost z := by
    rw [← hqc, normalizedExtension_coe, normalizedExtension_coe]
    rfl
  have hZq : normalizedExtension (fun q => S.D.Z (q, S.V)) (S.spin S.w0 (S.cut z)) =
      S.Zl (Sum.elim (S.spin S.w0 (S.cut z)) S.w0) := by
    rw [← hqc, normalizedExtension_coe]
    exact (S.Zl_coe q S.V).symm
  simp only [Pi.sub_apply, ConditionalData.WM, Pi.add_apply, ConditionalData.W,
    ConditionalData.J, S.q_eq, S.centreCoord_eq, hW, hZq]
  ring

/-- No block mean vanishes at the base field. -/
theorem mean_ne (z : EuclidCoords g.X d) (Y : g.Y) :
    (∀ x, g.Q S.D.φ Y x = 0) ∨ S.meanF S.w0 (S.cut z) Y ≠ 0 := by
  refine or_iff_not_imp_left.2 fun hQ h0 => ?_
  obtain ⟨x₀, hx₀⟩ := not_forall.1 hQ
  have hblock : ∀ Y', Y' ≠ Y → g.Q S.D.φ Y' x₀ = 0 := by
    intro Y' hY
    have hidx : ∀ Y'', g.index x₀ ≠ Y'' → g.Q S.D.φ Y'' x₀ = 0 := by
      intro Y'' h
      rw [Grid.Q, Grid.raw, ite_eq_right h, zero_div]
    have h1 : g.index x₀ = Y := by
      by_contra h
      exact hx₀ (hidx Y h)
    exact hidx Y' (h1 ▸ hY.symm)
  obtain ⟨ζ, D, hζ, hζ0, hD, hder⟩ := exists_spin_curve S.two_le (T := S.D.pred S.V x₀)
    (S.eiso x₀) S.D.trunc S.tau_pos (euclidSite z x₀)
  obtain ⟨Z, hZc, hsite⟩ := exists_site_curve z x₀ ζ hζ
  have hspin : ∀ t x, S.spin S.w0 (S.cut (Z t)) x =
      if x = x₀ then spinAt (S.D.pred S.V x₀) (S.eiso x₀)
        (cutCoord S.D.trunc S.D.tests.τ (ζ t)) else S.spin S.w0 (S.cut z) x := by
    intro t x
    simp only [spin, S.site_cut, hsite]
    by_cases h : x = x₀
    · subst h
      simp only [ite_true, tanF_w0, frm_w0, S.E_eq]
    · simp only [ite_eq_right h]
  have hspin0 : ∀ x, S.spin S.w0 (S.cut (Z 0)) x = S.spin S.w0 (S.cut z) x := by
    intro x
    rw [hspin]
    by_cases h : x = x₀
    · subst h
      rw [ite_eq_left rfl, hζ0]
      simp only [spin, S.site_cut, tanF_w0, frm_w0, S.E_eq]
    · rw [ite_eq_right h]
  have hmean0 : S.meanF S.w0 (S.cut (Z 0)) Y = 0 := by
    rw [← h0]
    exact Finset.sum_congr rfl fun x _ => by rw [hspin0]
  have hmean : HasDerivAt (fun t => S.meanF S.w0 (S.cut (Z t)) Y)
      (g.Q S.D.φ Y x₀ • D) 0 := by
    have h : ∀ x ∈ Finset.univ, HasDerivAt
        (fun t => g.Q S.D.φ Y x • S.spin S.w0 (S.cut (Z t)) x)
        (if x = x₀ then g.Q S.D.φ Y x₀ • D else 0) 0 := by
      intro x _
      by_cases hx : x = x₀
      · subst hx
        rw [ite_eq_left rfl]
        refine (hder.const_smul (g.Q S.D.φ Y x)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => ?_)
        simp only [Pi.smul_apply, hspin, ite_true]
      · rw [ite_eq_right hx]
        refine (hasDerivAt_const (0 : ℝ) (g.Q S.D.φ Y x • S.spin S.w0 (S.cut z) x)
          ).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp only [hspin, ite_eq_right hx]
    have hs := HasDerivAt.fun_sum h
    rw [Finset.sum_ite_eq' Finset.univ x₀, ite_eq_left (Finset.mem_univ _)] at hs
    exact hs
  have hother : ∀ t Y', Y' ≠ Y →
      S.meanF S.w0 (S.cut (Z t)) Y' = S.meanF S.w0 (S.cut (Z 0)) Y' := by
    intro t Y' hY
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = x₀
    · rw [hx, hblock Y' hY, zero_smul, zero_smul]
    · rw [hspin, hspin, ite_eq_right hx, ite_eq_right hx]
  have hcont : ContinuousAt
      (fun t => ‖(S.V Y : Amb (d+1)) - hat (S.meanF S.w0 (S.cut (Z t)) Y)‖^2/2) 0 := by
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ Y' ∈ Finset.univ.erase Y,
        ‖(S.V Y' : Amb (d+1)) - hat (S.meanF S.w0 (S.cut (Z 0)) Y')‖^2/2 := ⟨_, rfl⟩
    have he : (fun t => ‖(S.V Y : Amb (d+1)) - hat (S.meanF S.w0 (S.cut (Z t)) Y)‖^2/2) =
        fun t => S.obsCost (Z t) - R := by
      funext t
      have h1 : ‖(S.V Y : Amb (d+1)) - hat (S.meanF S.w0 (S.cut (Z t)) Y)‖^2/2 +
          ∑ Y' ∈ Finset.univ.erase Y,
            ‖(S.V Y' : Amb (d+1)) - hat (S.meanF S.w0 (S.cut (Z t)) Y')‖^2/2 =
          S.obsCost (Z t) :=
        Finset.add_sum_erase Finset.univ (fun Y' =>
          ‖(S.V Y' : Amb (d+1)) - hat (S.meanF S.w0 (S.cut (Z t)) Y')‖^2/2) (Finset.mem_univ Y)
      have h2 : ∑ Y' ∈ Finset.univ.erase Y,
          ‖(S.V Y' : Amb (d+1)) - hat (S.meanF S.w0 (S.cut (Z t)) Y')‖^2/2 = R := by
        rw [hR]
        exact Finset.sum_congr rfl fun Y' hY => by
          rw [hother t Y' (Finset.ne_of_mem_erase hY)]
      rw [← h1, h2, add_sub_cancel_right]
    rw [he]
    exact ((S.continuous_obsCost.comp hZc).sub continuous_const).continuousAt
  refine not_continuousAt_hat hmean hmean0 (smul_ne_zero hx₀ hD) ?_ hcont
  simp

/-- The good set is a neighbourhood of the base over all cut coordinates. -/
theorem eventually_good_base : ∀ᶠ w in 𝓝 S.w0, ∀ u ∈ S.cutSet, S.Good w u := by
  refine S.eventually_good fun u hu Y => ?_
  obtain ⟨z, _, rfl⟩ := hu
  exact S.mean_ne z Y

end Setup

end

end SigmaModel.ConditionalWallLimit
