module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Stiff.Inverse.Velocity
public import SigmaModel.Proofs.Stiff.Interpolation.Chart
public import SigmaModel.Proofs.Compact.Quartic.Quadratic
public import SigmaModel.Proofs.JoinCont.NormalizeCollar.Normalization

/-!
# ConditionalInverse: the first variation of the truncated spin readout
P2:L2465–2467, P2:L2494 and P2:L2586.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff ConditionalInterpolation
open scoped NNReal

noncomputable section

private theorem frameMap_norm {d : ℕ} (T : Amb (d+1)) (e : Amb d →L[ℝ] Amb (d+1)) :
    ‖frameMap T e‖ ≤ ‖T‖ + ‖e‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [frameMap_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [norm_smul, mul_comm ‖p.1‖]; gcongr; exact norm_fst_le p)
    ((e.le_opNorm p.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))))

/-- The height and truncated coordinate have jointly bounded derivatives. -/
theorem height_charts {d : ℕ} (χ : PassProfile (1/32) (1/16)) (τ : ℝ)
    (hτ : 0 < τ) (hτ₁ : τ < 1) :
    ∃ K : ℝ≥0,
      (∀ z : Amb d, ‖heightChart χ τ z‖ ≤ 1) ∧
      LipschitzWith K (heightChart (d := d) χ τ) ∧
      (∀ z : Amb d, ‖fderiv ℝ (heightChart χ τ) z‖ ≤ K) ∧
      LipschitzWith K (fderiv ℝ (heightChart (d := d) χ τ)) := by
  obtain ⟨K, hK, h₁, h₂⟩ := height_bounds χ (d := d) hτ hτ₁
  let K' : ℝ≥0 := ⟨K, hK⟩
  have hs := height_smooth χ (d := d) hτ hτ₁
  refine ⟨K', ?_, ?_, h₁, ?_⟩
  · intro z
    change max ‖Real.sqrt (1 - ‖cutCoord χ τ z‖^2)‖ ‖cutCoord χ τ z‖ ≤ 1
    apply max_le
    · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (by nlinarith)
    · exact (cut_norm_le χ hτ z).trans (by linarith)
  · exact lipschitzWith_of_nnnorm_fderiv_le (hs.differentiable (by simp)) (fun z => h₁ z)
  · have htwo : (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    have hs' := hs.of_le htwo
    exact lipschitzWith_of_nnnorm_fderiv_le
      ((hs'.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by simp))
      (fun z => h₂ z)

/-- Chart comparison constants from isometry at the base and bounds on the frame variation. -/
theorem velocity_chart_of_height {d : ℕ} (χ : PassProfile (1/32) (1/16)) (τ : ℝ)
    {K A : ℝ≥0} (h0 : ∀ z : Amb d, ‖heightChart χ τ z‖ ≤ 1)
    (h₁ : LipschitzWith K (heightChart (d := d) χ τ))
    (h₂ : ∀ z : Amb d, ‖fderiv ℝ (heightChart χ τ) z‖ ≤ K)
    (h₃ : LipschitzWith K (fderiv ℝ (heightChart (d := d) χ τ)))
    (T h : Amb (d+1)) (e e' : Amb d →L[ℝ] Amb (d+1))
    (hT : ‖T‖ = 1) (he : ‖e‖ ≤ 1) (hA : ‖h‖ + ‖e'‖ ≤ A) :
    ∃ Q : VelocityChart (Amb d) (Amb (d+1)) (2*K) (max 1 K * A),
      Q.direct = (fun u => frameMap h e' (heightChart χ τ u)) ∧
      Q.diff = (fun u => (frameMap T e).comp (fderiv ℝ (heightChart χ τ) u)) := by
  have hB : ‖frameMap T e‖ ≤ 2 := (frameMap_norm T e).trans (by linarith)
  have hC : ‖frameMap h e'‖ ≤ A := (frameMap_norm h e').trans hA
  have hk (z₁ z₂ : Amb d) :
      ‖heightChart χ τ z₁ - heightChart χ τ z₂‖ ≤ (K : ℝ) * ‖z₁-z₂‖ := by
    simpa only [dist_eq_norm] using h₁.dist_le_mul z₁ z₂
  have hk' (z₁ z₂ : Amb d) :
      ‖fderiv ℝ (heightChart χ τ) z₁ - fderiv ℝ (heightChart χ τ) z₂‖ ≤
        (K : ℝ) * ‖z₁-z₂‖ := by
    simpa only [dist_eq_norm] using h₃.dist_le_mul z₁ z₂
  have hmax : (max 1 K * A : ℝ≥0) = max 1 (K : ℝ) * A := by simp
  refine ⟨⟨fun u => frameMap h e' (heightChart χ τ u),
    fun u => (frameMap T e).comp (fderiv ℝ (heightChart χ τ) u), ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro z
    rw [hmax]
    calc
      _ ≤ ‖frameMap h e'‖ * ‖heightChart χ τ z‖ := (frameMap h e').le_opNorm _
      _ ≤ (A : ℝ) * 1 := mul_le_mul hC (h0 z) (norm_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [le_max_left (1 : ℝ) (K : ℝ), NNReal.coe_nonneg A]
  · refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [dist_eq_norm, ← map_sub, dist_eq_norm, hmax]
    calc
      _ ≤ ‖frameMap h e'‖ * ‖heightChart χ τ z₁ - heightChart χ τ z₂‖ :=
        (frameMap h e').le_opNorm _
      _ ≤ (A : ℝ) * ((K : ℝ) * ‖z₁-z₂‖) :=
        mul_le_mul hC (hk _ _) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm (A : ℝ) (K : ℝ)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (K : ℝ)) (by positivity))
          (norm_nonneg _)
  · intro z
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hB (h₂ z) (norm_nonneg _) (by norm_num))
  · refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub, dist_eq_norm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hB (hk' _ _) (norm_nonneg _) (by norm_num)).trans_eq (by push_cast; ring))

open Filter in
open scoped Topology in
/-- The literal velocity is the inhomogeneous variation minus the sitewise chart differential. -/
theorem velocity_eq_readout {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (v : Variation g d)
    (r : EuclidCoords g.X d → EuclidTensor g.X d 1)
    (z : EuclidCoords g.X d) (x : g.X) (e : Amb d →L[ℝ] Amb (d+1)) (he : E x = e)
    (hτ : 0 < D.tests.τ) (hτ₁ : D.tests.τ < 1)
    (T' : Amb (d+1))
    (hT' : HasDerivAt
      (fun t => normalizedExtension (fun V' => D.pred V' x) (v.field V t)) T' 0) :
    D.velocity V E v r z x =
      frameMap T' (v.frameDot x) (heightChart D.trunc D.tests.τ (euclidSite z x)) -
        frameMap (D.pred V x) e
          (fderiv ℝ (heightChart D.trunc D.tests.τ) (euclidSite z x)
            (euclidSite (fun c => r z (fun _ => c)) x)) := by
  let H := heightChart (d := d) D.trunc D.tests.τ
  let u := H (euclidSite z x)
  let P := fun t => normalizedExtension (fun V' => D.pred V' x) (v.field V t)
  have heq : (fun t => normalizedExtension (fun V' => D.q V' (v.frames E t) z x)
      (v.field V t)) =ᶠ[𝓝 0] (fun t => u.1 • P t + E x u.2 + t • v.frameDot x u.2) := by
    have hnonzero (Y : g.Y) : ∀ᶠ t : ℝ in 𝓝 0, v.field V t Y ≠ 0 := by
      have hc : Continuous (fun t : ℝ => v.field V t Y) := by unfold Variation.field; fun_prop
      have hn : (V Y : Amb (d+1)) ≠ 0 := by
        have hv : ‖(V Y : Amb (d+1))‖ = 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using (V Y).2
        exact norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
      have h₀ : (0 : ℝ) ∈ {t | v.field V t Y ≠ 0} := by
        simpa [Variation.field] using hn
      exact (isOpen_ne_fun hc continuous_const).mem_nhds h₀
    filter_upwards [eventually_all.mpr hnonzero] with t ht
    unfold P normalizedExtension
    simp only [dite_eq_left ht, ConditionalData.q, spinAt, Variation.frames, ← add_assoc]
    rfl
  have hq :
      deriv (fun t => normalizedExtension (fun V' => D.q V' (v.frames E t) z x)
        (v.field V t)) 0 = frameMap T' (v.frameDot x) u := by
    rw [heq.deriv_eq, frameMap_apply]
    have h := ((hT'.const_smul u.1).add_const (E x u.2)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (v.frameDot x u.2))
    change HasDerivAt (fun t => u.1 • P t + E x u.2 + t • v.frameDot x u.2)
      (u.1 • T' + (1 : ℝ) • v.frameDot x u.2) 0 at h
    simpa only [one_smul] using h.deriv
  have hqFun : (fun z => D.q V E z x) = (fun z => frameMap (D.pred V x) e (H (siteL x z))) := by
    funext w
    rw [frameMap_apply, siteL_apply]
    change Real.sqrt (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite w x)‖^2) • D.pred V x +
      E x (cutCoord D.trunc D.tests.τ (euclidSite w x)) = _
    rw [he]
    rfl
  have hH : Differentiable ℝ H :=
    (height_smooth D.trunc hτ hτ₁).differentiable (by simp)
  have hdiff : fderiv ℝ (fun w => D.q V E w x) z (fun c => r z (fun _ => c)) =
      frameMap (D.pred V x) e (fderiv ℝ H (euclidSite z x)
        (euclidSite (fun c => r z (fun _ => c)) x)) := by
    rw [hqFun, first_comp (H := fun p => frameMap (D.pred V x) e p)
      (Q := fun a => H (siteL x a)) (frameMap (D.pred V x) e).differentiableAt
      (hH.differentiableAt.comp z (siteL x).differentiableAt), ContinuousLinearMap.fderiv,
      first_comp (H := H) hH.differentiableAt (siteL x).differentiableAt,
      ContinuousLinearMap.fderiv, siteL_apply, siteL_apply]
  rw [ConditionalData.velocity, hq, hdiff]

open Filter in
open scoped Topology in
/-- The normalized predictor derivative follows the coarse prediction row. -/
theorem derivative_pred {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (v : Variation g d) (x : g.X) {a r B : ℝ}
    (hr : r ≤ a) (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hx : 3/4 < ‖g.predict D.φ D.incoming.K V x‖)
    (hw : ∀ Y, inner ℝ (V Y : Amb (d+1)) (v.w Y) = 0) :
    ∃ T' : Amb (d+1), ‖T'‖ ≤ (8/3)*B * D.H r v.w x ∧
      HasDerivAt (fun t => normalizedExtension (fun V' => D.pred V' x)
        (v.field V t)) T' 0 := by
  let p := fun t : ℝ => ∑ Y, g.P D.φ D.incoming.K x Y • hat (v.field V t Y)
  let h := ∑ Y, g.P D.φ D.incoming.K x Y • v.w Y
  have hpd : HasDerivAt p h 0 := by
    apply HasDerivAt.fun_sum
    intro Y _
    have hf : HasDerivAt (fun t => v.field V t Y) (v.w Y) 0 := by
      simpa [Variation.field] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (v.w Y)).const_add (V Y : Amb (d+1))
    have hzero : v.field V 0 Y = (V Y : Amb (d+1)) := by simp [Variation.field]
    have hV : (V Y : Amb (d+1)) ≠ 0 := CompactQuartic.spin_ne_zero (V Y)
    have hd : DifferentiableAt ℝ hat (v.field V 0 Y) := by
      rw [hzero]
      exact (CompactQuartic.hat_smooth hV).differentiableAt (by simp)
    have ha := hd.hasFDerivAt.comp_hasDerivAt 0 hf
    rw [hzero, CompactQuartic.hat_fderiv_unit] at ha
    have := hw Y
    have ht : CompactQuartic.tangentProjection (V Y) (v.w Y) = v.w Y := by
      simp [CompactQuartic.tangentProjection, this]
    rw [ht] at ha
    exact ha.const_smul (g.P D.φ D.incoming.K x Y)
  have hp₀ : p 0 = g.predict D.φ D.incoming.K V x := by
    unfold p Grid.predict
    apply Finset.sum_congr rfl
    intro Y _
    rw [Variation.field, zero_smul, add_zero]
    simp [hat]
  have hp0 : p 0 ≠ 0 := by rw [hp₀]; exact norm_pos_iff.mp (by linarith)
  have hpd' := ((CompactQuartic.hat_smooth hp0).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt 0 hpd
  refine ⟨fderiv ℝ hat (p 0) h, ?_, ?_⟩
  · have hlin : ‖h‖ ≤ B * D.H r v.w x := by
      refine (norm_sum_le ..).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, ConditionalData.H, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro Y _
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have h₀ : |g.P D.φ D.incoming.K x Y| ≤ B * Real.exp (-a * siteDist (g.index x) Y) :=
        (le_add_of_nonneg_right (by positivity)).trans (hP x Y 0)
      have hB : 0 ≤ B := by
        apply nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h₀) (Real.exp_pos _)
      apply h₀.trans
      apply mul_le_mul_of_nonneg_left _ hB
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (by positivity))
    have hnorm : ‖fderiv ℝ hat (p 0)‖ ≤ 8/3 := by
      have h₀ : (3/4 : ℝ) < ‖p 0‖ := hp₀ ▸ hx
      change ‖fderiv ℝ NormedSpace.normalize (p 0)‖ ≤ 8/3
      calc
        _ ≤ 2 / (3/4 : ℝ) := JoinContNormalizeCollar.norm_fderiv_normalize_le (by norm_num) h₀
        _ = _ := by norm_num
    exact ((fderiv ℝ hat (p 0)).le_opNorm h).trans
      ((mul_le_mul hnorm hlin (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  · refine hpd'.congr_of_eventuallyEq ?_
    have hev (Y : g.Y) : ∀ᶠ t : ℝ in 𝓝 0, v.field V t Y ≠ 0 := by
      have hc : Continuous (fun t : ℝ => v.field V t Y) := by unfold Variation.field; fun_prop
      have hn : (V Y : Amb (d+1)) ≠ 0 := CompactQuartic.spin_ne_zero (V Y)
      have h₀ : (0 : ℝ) ∈ {t | v.field V t Y ≠ 0} := by
        simpa [Variation.field] using hn
      exact (isOpen_ne_fun hc continuous_const).mem_nhds h₀
    filter_upwards [eventually_all.mpr hev] with t ht
    rw [normalizedExtension, dite_eq_left ht]
    rfl

/-- A uniform chart constant and the readout for each admissible variation. -/
theorem conditional_readout {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) {r a B CE : ℝ}
    (hr : 0 ≤ r) (hra : r ≤ a) (hB : 0 ≤ B) (hCE : 0 ≤ CE)
    (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hx : ∀ x, 3/4 < ‖g.predict D.φ D.incoming.K V x‖)
    (hE : Stiff.IsFrame (D.pred V) E)
    (hτ : 0 < D.tests.τ) (hτ₁ : D.tests.τ < 1) {K : ℝ≥0}
    (h0 : ∀ z : Amb d, ‖heightChart D.trunc D.tests.τ z‖ ≤ 1)
    (h₁ : LipschitzWith K (heightChart (d := d) D.trunc D.tests.τ))
    (h₂ : ∀ z : Amb d, ‖fderiv ℝ (heightChart D.trunc D.tests.τ) z‖ ≤ K)
    (h₃ : LipschitzWith K (fderiv ℝ (heightChart (d := d) D.trunc D.tests.τ))) :
    ∀ (v : Variation g d), v.Valid D V E CE r → ∀ x,
      ∃ Q : VelocityChart (Amb d) (Amb (d+1)) (2*K)
          ((max 1 K * ((8/3)*B + CE).toNNReal) * (D.H r v.w x).toNNReal),
        ∀ u z, D.velocity V E v u z x =
          Q.direct (euclidSite z x) - Q.diff (euclidSite z x)
            (euclidSite (fun c => u z (fun _ => c)) x) := by
  intro v hv x
  obtain ⟨T', ht', hderiv⟩ := derivative_pred D V v x hra hP (hx x) hv.1
  obtain ⟨hT, ⟨e, he⟩, _⟩ := hE x
  let A : ℝ := ((8/3)*B + CE) * D.H r v.w x
  have hH : 0 ≤ D.H r v.w x := Finset.sum_nonneg fun Y _ =>
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg (v.w Y))
  have hA : 0 ≤ A := mul_nonneg (by linarith) hH
  have hCe : ‖v.frameDot x‖ ≤ CE * D.H r v.w x := (hv.2.1 x).trans
    (mul_le_mul_of_nonneg_left (by
      apply Finset.sum_le_sum
      intro Y _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg (v.w Y))
      apply Real.exp_le_exp.mpr
      have hd : 0 ≤ (siteDist (g.index x) Y : ℝ) := by positivity
      nlinarith [mul_nonneg hr hd]) hCE)
  have he₁ : ‖e.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simp
  have htA : ‖T'‖ + ‖v.frameDot x‖ ≤ A.toNNReal := by
    rw [Real.coe_toNNReal _ hA]
    dsimp only [A]
    rw [add_mul]
    exact add_le_add ht' hCe
  obtain ⟨Q, hdir, hdiff⟩ := velocity_chart_of_height D.trunc D.tests.τ h0 h₁ h₂ h₃
    (D.pred V x) T' e.toContinuousLinearMap (v.frameDot x) hT he₁ htA
  have hMul : (max 1 K * ((8/3)*B + CE).toNNReal) * (D.H r v.w x).toNNReal =
      max 1 K * A.toNNReal := by
    rw [mul_assoc, ← Real.toNNReal_mul (show 0 ≤ (8/3)*B + CE by positivity)]
  rw [hMul]
  refine ⟨Q, fun u z => ?_⟩
  rw [hdir, hdiff]
  exact velocity_eq_readout D V E v u z x e.toContinuousLinearMap he hτ hτ₁ T' hderiv

end

end SigmaModel.ConditionalInverse
