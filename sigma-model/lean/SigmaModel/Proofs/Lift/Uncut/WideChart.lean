module

public import SigmaModel.Proofs.Lift.FlatScore.ChartData
public import SigmaModel.Proofs.Lift.FlatCost.MeanBranch
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth
public import SigmaModel.Proofs.Spin.Auxiliary.ChartJets

/-! Uniform smooth common-chart data on an open neighborhood of the coherence box,
L3881, L3888 and L4016 (LiftUncutSmooth). -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore Filter Set
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L]

/-- Geometry conditions shared by every finite order of the common chart. -/
structure ChartReady (D : LiftStepData n L) : Prop where
  positive : 0 < D.strength
  log_ge : 3 ≤ Real.log D.strength
  scale_small : scale D < (8 * (n + 2 : ℝ))⁻¹

omit [NeZero L] in
theorem ChartReady.hs {D : LiftStepData n L} (h : ChartReady D) :
    1 ≤ Real.log D.strength := by linarith [h.log_ge]

omit [NeZero L] in
theorem ChartReady.hb {D : LiftStepData n L} (h : ChartReady D) :
    1 ≤ D.strength := by
  rw [← Real.exp_log h.positive]
  exact Real.one_le_exp (by linarith [h.log_ge])

private theorem wide_parent_raw {D : LiftStepData n L} (e : Sph n) (j : Coarse D)
    (r : ℕ) (p : D.CommonCoords) (hs : 1 ≤ Real.log D.strength) (hp : ‖p.1‖ ≤ radius D) :
    JetAt r (parentRaw D e j) p n := by
  have hR : 0 < radius D := pow_pos (zero_lt_one.trans_le hs) _
  have hval : ‖parentRaw D e j p‖ ≤ n := by
    change ‖(radius D)⁻¹ • projection e (siteVector j p.1)‖ ≤ n
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc
      _ ≤ (radius D)⁻¹ * (1 * (n * ‖p.1‖)) := by
        refine mul_le_mul_of_nonneg_left ((projection e).le_opNorm _ |>.trans ?_)
          (inv_nonneg.mpr hR.le)
        exact mul_le_mul (projection_norm e) ((siteVector j).le_opNorm p.1 |>.trans
          (mul_le_mul_of_nonneg_right (siteVector_norm j) (norm_nonneg _))) (norm_nonneg _)
          zero_le_one
      _ ≤ (radius D)⁻¹ * (n * radius D) := by rw [one_mul]; gcongr
      _ = _ := by field_simp
  refine ⟨(parentRaw D e j).contDiff.contDiffAt, fun k _ => ?_⟩
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hval
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (parentRaw D e j) =
      fun _ => parentRaw D e j from funext fun _ => (parentRaw D e j).fderiv]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (parentRaw_opNorm D e j hs).trans
        (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hs)))
    | succ k => simp [iteratedFDeriv_succ_const]

private theorem height_jets (n r : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (u : E → Amb n) (p : E) (t : ℝ), |t| ≤ 1 → |t| * ‖u p‖ ≤ 1/2 →
      JetAt r u p A →
      JetAt r (fun v => height t (u v)) p B ∧
      JetAt r (fun v => heightCorrection t (u v)) p B := by
  let S : Set (ℝ × Amb n) := (Set.Icc (-1) 1 ×ˢ Metric.closedBall 0 A) ∩
    {p | |p.1| * ‖p.2‖ ≤ 1/2}
  have hS : IsCompact S := (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le (continuous_fst.abs.mul continuous_snd.norm) continuous_const)
  let H (v : ℝ × Amb n) := height v.1 v.2
  let G (v : ℝ × Amb n) := heightCorrection v.1 v.2
  have hH v (hv : v ∈ S) : ContDiffAt ℝ r H v := by
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hv.2 2
    rw [mul_pow, sq_abs] at h
    have hpos : 0 < 1 - v.1 ^ 2 * ‖v.2‖ ^ 2 := by linarith
    have hs : ContDiff ℝ r (fun p : ℝ × Amb n => 1 - p.1 ^ 2 * ‖p.2‖ ^ 2) :=
      contDiff_const.sub ((contDiff_fst.pow 2).mul (contDiff_snd.norm_sq ℝ))
    exact hs.contDiffAt.sqrt hpos.ne'
  have hG v (hv : v ∈ S) : ContDiffAt ℝ r G v :=
    ((contDiff_snd.norm_sq ℝ).neg.contDiffAt).div
      (contDiffAt_const.add (hH v hv)) (by dsimp [H, height]; positivity)
  obtain ⟨C, hC, h⟩ := JetAt.compact hS hH
  obtain ⟨C', hC', h'⟩ := JetAt.compact hS hG
  refine ⟨r.factorial * (C+C') * A ^ r, by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) (by linarith))
      (one_le_pow₀ hA), ?_⟩
  intro E _ _ u p t ht ht' hu
  have hmem : (t,u p) ∈ S := by
    refine ⟨⟨abs_le.mp ht, ?_⟩, ht'⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hu.norm_le 0 (Nat.zero_le _)
  have hpair := ((JetAt.const r t p).mono (show ‖t‖ ≤ A from ht.trans hA)).pair hu
  rw [max_self] at hpair
  have hh := hpair.comp (h _ hmem)
  have hh' := hpair.comp (h' _ hmem)
  rw [max_eq_right hA] at hh hh'
  exact ⟨hh.mono (by gcongr; linarith), hh'.mono (by gcongr; linarith)⟩

/-- The shortest rotation has bounded jets when its two spin arguments make
a nonnegative angle in the common graph chart. -/
theorem rotation_jet (n r : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (e : Sph n) (v : E → Amb n) (p : E),
      ‖v p‖ = 1 → 0 ≤ inner ℝ (e : Amb n) (v p) → JetAt r v p A →
      JetAt r (fun q => shortestRotation e (v q)) p B := by
  let S := (Metric.sphere (0 : Amb n) 1 ×ˢ Metric.sphere (0 : Amb n) 1) ∩
    {p : Amb n × Amb n | 0 ≤ inner ℝ p.1 p.2}
  have hS : IsCompact S := ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
    (isClosed_le continuous_const (continuous_fst.inner continuous_snd))
  have hU : IsOpen {p : Amb n × Amb n | -1 < inner ℝ p.1 p.2} :=
    isOpen_lt continuous_const (continuous_fst.inner continuous_snd)
  obtain ⟨C, hC, h⟩ := JetAt.compact (r := r) hS
    (fun p hp => ((ShortestRotationSmooth.proof n).contDiffAt
      (hU.mem_nhds (by
        have hz : 0 ≤ inner ℝ p.1 p.2 := hp.2
        exact lt_of_lt_of_le (by norm_num) hz))).of_le (by simp))
  refine ⟨r.factorial * C * A^r, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) hC)
    (one_le_pow₀ hA), ?_⟩
  intro E _ _ e v p hv hi hj
  have he : JetAt r (fun _ : E => (e : Amb n)) p A :=
    (JetAt.const r (e : Amb n) p).mono (by simpa)
  have hh := (he.pair hj).comp (h (e,v p)
    ⟨⟨e.property, mem_sphere_zero_iff_norm.mpr hv⟩, hi⟩)
  simpa only [max_self, max_eq_right hA, Function.comp_def] using hh

/-- Parent and frame jets on the larger logarithmic box. The normalized parent
offset retains its factor of the noise times the clipping radius. -/
theorem parent_data (n r : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L), ChartReady D →
      ∀ (e : Sph n) (p : D.CommonCoords), ‖p.1‖ ≤ radius D →
        (∀ j : Coarse D, |scale D| * ‖parentRaw D e j p‖ < 1) ∧
        ∀ j : Coarse D, JetAt r (parentOffset D e j) p A ∧
          JetAt r (fun u => (D.chart.outputAt e u.1 j : Amb n)) p A ∧
          JetAt r (fun u => shortestRotation (e : Amb n)
            (D.chart.outputAt e u.1 j : Amb n)) p A := by
  let N := max 1 (n : ℝ)
  have hN : 1 ≤ N := le_max_left _ _
  obtain ⟨H, hH, hh⟩ := height_jets n r N hN
  let C := 1 + H + N + 2^r * H
  have hC : 1 ≤ C := by dsimp [C]; linarith [show 0 ≤ 2^r * H by positivity]
  obtain ⟨R, hR, hr⟩ := rotation_jet n r C hC
  refine ⟨C + R, hC.trans (le_add_of_nonneg_right (by linarith)), ?_⟩
  intro L _ D hb e p hp
  have hs := hb.hs
  have ht := hb.scale_small
  have ht₀ : 0 ≤ scale D := by unfold scale spinNoise radius; positivity
  have ht₁ : |scale D| ≤ 1 := by
    rw [abs_of_nonneg ht₀]
    exact ht.le.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hu (j : Coarse D) := (wide_parent_raw e j r p hs hp).mono
    (le_max_right 1 (n : ℝ))
  have hsmall (j : Coarse D) : |scale D| * ‖parentRaw D e j p‖ ≤ 1/8 := by
    rw [abs_of_nonneg ht₀]
    have hval : ‖parentRaw D e j p‖ ≤ n := by
      simpa only [norm_iteratedFDeriv_zero] using
        (wide_parent_raw e j r p hs hp).norm_le 0 (Nat.zero_le _)
    calc
      _ ≤ (8 * (n + 2 : ℝ))⁻¹ * (n + 2 : ℝ) :=
        mul_le_mul ht.le (by linarith) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hc : coherent D e p := fun j => (hsmall j).trans_lt (by norm_num)
  refine ⟨hc, fun j => ?_⟩
  obtain ⟨hheight, hcorr⟩ := hh (parentRaw D e j) p (scale D) ht₁
    ((hsmall j).trans (by norm_num)) (hu j)
  have he : JetAt r (fun _ : D.CommonCoords => (e : Amb n)) p 1 := by
    simpa using JetAt.const r (e : Amb n) p
  have htN : ‖scale D‖ ≤ 1 := ht₁
  have hOff : JetAt r (parentOffset D e j) p C := by
    have h := (hu j).add (((hcorr.smul (scale D)).mono
      (mul_le_of_le_one_left (by positivity) htN)).smul_fun he)
    refine h.mono ?_
    dsimp [C]
    linarith
  have hV : JetAt r (fun u => (D.chart.outputAt e u.1 j : Amb n)) p C := by
    have h := (hheight.smul_fun he).add ((hu j).smul (scale D))
    have h' : JetAt r (modelParent D e j) p _ := h
    refine (h'.congr ((coherent_at D hc).mono fun u hu =>
      modelParent_eq D (zero_lt_one.trans_le hs) (hu j).le)).mono ?_
    dsimp [C]
    rw [Real.norm_eq_abs] at htN
    have h₁ := mul_le_of_le_one_left (show 0 ≤ N from by linarith) htN
    change 2 ^ r * H * 1 + |scale D| * N ≤ 1 + H + N + 2 ^ r * H
    linarith
  have hi : 0 ≤ inner ℝ (e : Amb n) (D.chart.outputAt e p.1 j : Amb n) := by
    rw [modelParent_eq D (zero_lt_one.trans_le hs) (hc j).le]
    change 0 ≤ inner ℝ (e : Amb n) (graphPoint e (scale D) (parentRaw D e j p))
    rw [graphPoint_inner _ _ (parent_inner D e j p)]
    exact Real.sqrt_nonneg _
  have hRot := hr e (fun u : D.CommonCoords => (D.chart.outputAt e u.1 j : Amb n)) p
    (by simp) hi hV
  exact ⟨hOff.mono (le_add_of_nonneg_right (by linarith)),
    hV.mono (le_add_of_nonneg_right (by linarith)),
    hRot.mono (le_add_of_nonneg_left (by linarith))⟩

/-- Uniform read and clip jets on the open enlarged chart. -/
theorem wide_read_jets (n r : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L), ChartReady D →
      ∀ (e : Sph n) (p : D.CommonCoords), ‖p.1‖ ≤ radius D →
        ∀ x : Fine D, JetAt r (modelTangent D e x) p A ∧
          JetAt r (fun u => ((D.commonRead e u).1 x : Amb n)) p A := by
  obtain ⟨C, hC, hpdata⟩ := parent_data n r
  obtain ⟨K, hK, hk⟩ := inputClip_jets n r
  obtain ⟨B, hB, hh⟩ := height_jets n r K hK
  let A := 1 + 2 ^ r * C * K + C + 2 ^ r * C * B
  have hCK : 0 ≤ 2^r*C*K := by positivity
  have hCB : 0 ≤ 2^r*C*B := by positivity
  have hA : 1 ≤ A := by dsimp [A]; linarith
  refine ⟨A, hA, ?_⟩
  intro L _ D hb e p hp x
  have hs := hb.hs
  have ht := hb.scale_small
  have ht₀ : 0 ≤ scale D := by unfold scale spinNoise radius; positivity
  have ht₁ : |scale D| ≤ 1 := by
    rw [abs_of_nonneg ht₀]
    exact ht.le.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have htN : ‖scale D‖ ≤ 1 := ht₁
  obtain ⟨hc, hdat⟩ := hpdata L D hb e p hp
  obtain ⟨hOff, hV, hRot⟩ := hdat (D.chart.parent x)
  have hClip := hk L D e x p hs
  have hsmall : |scale D| * ‖inputClip D e x p‖ ≤ 1/2 := by
    rw [abs_of_nonneg ht₀]
    have hn := norm_unitClip_le (inputRaw D e x p)
    have h := mul_le_mul ht.le hn (norm_nonneg _) (by positivity)
    have hN : 0 < (8 * (n + 2 : ℝ)) := by positivity
    dsimp [inputClip]
    refine h.trans ?_
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hN).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨_, hH⟩ := hh (inputClip D e x) p (scale D) ht₁ hsmall hClip
  have hTan := hRot.bilinear hClip (ContinuousLinearMap.id ℝ (Amb n →L[ℝ] Amb n))
  have hTan' : JetAt r (modelTangent D e x) p (2^r * C * K) := by
    refine (hTan.mono ?_).congr ?_
    · have hnorm := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Amb n →L[ℝ] Amb n)
      calc
        _ ≤ 2^r * 1 * C * K := by gcongr
        _ = _ := by ring
    · filter_upwards [coherent_at D hc] with u hu
      change shortestRotation e (modelParent D e (D.chart.parent x) u) (inputClip D e x u) =
        shortestRotation e (D.chart.outputAt e u.1 (D.chart.parent x)) (inputClip D e x u)
      rw [modelParent_eq D (zero_lt_one.trans_le hs) (hu _).le]
  have hV' : JetAt r (modelParent D e (D.chart.parent x)) p C :=
    hV.congr ((coherent_at D hc).mono fun u hu =>
      (modelParent_eq D (zero_lt_one.trans_le hs) (hu _).le).symm)
  have hH' := (hH.smul (scale D)).mono (mul_le_of_le_one_left (by positivity) htN)
  have hξ : JetAt r (inputOffset D e x) p (C + 2^r*C*K + 2^r*B*C) :=
    (hOff.add hTan').add (hH'.smul_fun hV')
  have hsmall' : |scale D| * 2 ≤ 1 := by
    rw [abs_of_nonneg ht₀]
    have hN : 0 < (8 * (n + 2 : ℝ)) := by positivity
    have h := mul_le_mul_of_nonneg_right ht.le (show 0 ≤ (2:ℝ) by norm_num)
    refine h.trans ?_
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hN).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have he : JetAt r (fun _ : D.CommonCoords => (e : Amb n)) p 1 := by
    simpa using JetAt.const r (e : Amb n) p
  have hinput := ((hξ.smul (scale D)).mono
    (mul_le_of_le_one_left (by positivity) htN))
  have hread := (he.add hinput).congr ((coherent_at D hc).mono fun u hu =>
    actual_readout D (zero_lt_one.trans_le hs) hsmall' hu x)
  refine ⟨hTan'.mono ?_, hread.mono ?_⟩
  · dsimp [A]; linarith
  · dsimp [A]; ring_nf; rfl

end

end SigmaModel.LiftUncutSmoothProof

