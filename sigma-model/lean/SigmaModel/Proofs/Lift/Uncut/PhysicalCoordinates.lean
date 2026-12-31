module

public import SigmaModel.Proofs.Lift.Uncut.Velocity
public import SigmaModel.Proofs.Lift.Velocity.Chart
public import SigmaModel.Proofs.Lift.Pushforward.ParentChart

/-! Ambient coordinates of a positive coherent pair, L3875–L3881 and L4016. -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore Filter
open scoped Matrix RealInnerProductSpace Topology

noncomputable section

variable {n L : ℕ} [NeZero L]

abbrev JointSite (D : LiftStepData n L) := Fine D ⊕ Coarse D
abbrev AmbientPair (D : LiftStepData n L) := JointSite D → Amb n
abbrev Triple (n : ℕ) := Amb n × (Amb n × Amb n)

@[expose] def spinTriple (D : LiftStepData n L) (e : Sph n) (x : Fine D)
    (u : AmbientPair D) : Triple n :=
  (e, u (Sum.inr (D.chart.parent x)), u (Sum.inl x))

@[expose] def physicalInput (p : Triple n) : Amb n :=
  shortestRotation p.2.1 p.1 (spinProj p.2.1 p.2.2)

@[expose] def ambientOutput (D : LiftStepData n L) (e : Sph n) (u : AmbientPair D) :
    OutputCoord D → ℝ :=
  fun i => ((spinNoise D.strength)⁻¹ • spinProj e (u (Sum.inr i.1)) : Amb n) i.2

@[expose] def ambientInput (D : LiftStepData n L) (e : Sph n) (u : AmbientPair D) :
    InputCoord D → ℝ :=
  fun i => ((spinNoise D.strength)⁻¹ • physicalInput (spinTriple D e i.1 u) : Amb n) i.2

@[expose] def ambientCoords (D : LiftStepData n L) (e : Sph n)
    (u : AmbientPair D) : D.CommonCoords := (ambientOutput D e u, ambientInput D e u)

theorem spinProj_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → Amb n} {p : E}
    (hu : ContDiffAt ℝ (⊤ : ENat) u p) (hv : ContDiffAt ℝ (⊤ : ENat) v p) :
    ContDiffAt ℝ (⊤ : ENat) (fun y => spinProj (u y) (v y)) p :=
  hv.sub ((hu.inner ℝ hv).smul hu)

theorem rotation_smooth_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → Amb n} {p : E}
    (hu : ContDiffAt ℝ (⊤ : ENat) u p) (hv : ContDiffAt ℝ (⊤ : ENat) v p)
    (h : -1 < inner ℝ (u p) (v p)) :
    ContDiffAt ℝ (⊤ : ENat) (fun y => shortestRotation (u y) (v y)) p := by
  have hopen : IsOpen {q : Amb n × Amb n | -1 < inner ℝ q.1 q.2} :=
    isOpen_lt continuous_const (continuous_fst.inner continuous_snd)
  let R : Amb n × Amb n → Amb n →L[ℝ] Amb n := fun q => shortestRotation q.1 q.2
  have hh : (u p,v p) ∈ {q : Amb n × Amb n | -1 < inner ℝ q.1 q.2} := h
  have hR : ContDiffAt ℝ (⊤ : ENat) R (u p,v p) :=
    (ShortestRotationSmooth.proof n).contDiffAt (hopen.mem_nhds hh)
  exact hR.comp p (hu.prodMk hv)

theorem physicalInput_smooth (p : Triple n) (hp : -1 < inner ℝ p.2.1 p.1) :
    ContDiffAt ℝ (⊤ : ENat) physicalInput p :=
  (rotation_smooth_at contDiffAt_snd.fst contDiffAt_fst hp).clm_apply
    (spinProj_smooth contDiffAt_snd.fst contDiffAt_snd.snd)

theorem site_jet {I : Type} [Fintype I] (r : ℕ) (u : I → Amb n) (i : I)
    (hi : ‖u i‖ ≤ 1) :
    LiftFlatScore.JetAt r (fun v : I → Amb n => v i) u 1 := by
  let P : (I → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj i
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => by simpa [P] using norm_le_pi_norm v i
  refine ⟨P.contDiff.contDiffAt, fun k _ => ?_⟩
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hi
  | succ k =>
    change ‖iteratedFDeriv ℝ (k+1) P u‖ ≤ 1
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ P = fun _ => P from
      funext fun _ => P.fderiv]
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hP
    | succ k => simp [iteratedFDeriv_succ_const]

theorem triple_jet (D : LiftStepData n L) (e : Sph n) (x : Fine D)
    (r : ℕ) (p : Config (JointSite D) n) :
    LiftFlatScore.JetAt r (spinTriple D e x) (ambientConfig p) 1 := by
  have he : LiftFlatScore.JetAt r (fun _ : AmbientPair D => (e : Amb n))
      (ambientConfig p) 1 := by
    simpa using LiftFlatScore.JetAt.const r (e : Amb n) (ambientConfig p)
  have hV := site_jet r (ambientConfig p) (Sum.inr (D.chart.parent x)) (by simp [ambientConfig])
  have hq := site_jet r (ambientConfig p) (Sum.inl x) (by simp [ambientConfig])
  unfold spinTriple
  simpa only [max_self] using he.pair (hV.pair hq)

/-- Uniform jets of the physical input coordinate on the positive parent hemisphere. -/
theorem physicalInput_jets (n r : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Triple n, ‖p.1‖ = 1 → ‖p.2.1‖ = 1 → ‖p.2.2‖ = 1 →
      0 ≤ inner ℝ p.2.1 p.1 → LiftFlatScore.JetAt r physicalInput p K := by
  let U := Metric.sphere (0 : Amb n) 1
  let S : Set (Triple n) := (U ×ˢ (U ×ˢ U)) ∩ {p | 0 ≤ inner ℝ p.2.1 p.1}
  have hU : IsCompact U := isCompact_sphere _ _
  have hS : IsCompact S := (hU.prod (hU.prod hU)).inter_right
    (isClosed_le continuous_const (continuous_snd.fst.inner continuous_fst))
  obtain ⟨K, hK, hj⟩ := LiftFlatScore.JetAt.compact hS
    (fun p hp => (physicalInput_smooth p (lt_of_lt_of_le (by norm_num) hp.2)).of_le
      (by simp : (r : WithTop ENat) ≤ (⊤ : ENat)))
  exact ⟨K, hK, fun p he hv hq hi => hj p
    ⟨⟨mem_sphere_zero_iff_norm.mpr he, mem_sphere_zero_iff_norm.mpr hv,
      mem_sphere_zero_iff_norm.mpr hq⟩, hi⟩⟩

omit [NeZero L] in
private theorem noise_inv_le (D : LiftStepData n L) (hready : ChartReady D) :
    ‖(spinNoise D.strength)⁻¹‖ ≤ D.strength := by
  rw [spinNoise, inv_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_iff).mpr ⟨hready.positive.le, by nlinarith [hready.hb]⟩

theorem ambientCoords_smooth (D : LiftStepData n L) (e : Sph n)
    (p : Config (JointSite D) n)
    (hanti : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n)) :
    ContDiffAt ℝ (⊤ : ENat) (ambientCoords D e) (ambientConfig p) := by
  have hout : ContDiffAt ℝ (⊤ : ENat) (ambientOutput D e) (ambientConfig p) := by
    refine contDiffAt_pi.mpr fun i => ?_
    let P : AmbientPair D →L[ℝ] Amb n := ContinuousLinearMap.proj (Sum.inr i.1)
    have h : ContDiffAt ℝ (⊤ : ENat) (fun u => spinProj (e : Amb n) (P u))
        (ambientConfig p) := spinProj_smooth contDiffAt_const P.contDiff.contDiffAt
    change ContDiffAt ℝ (⊤ : ENat) (fun u =>
      ((spinNoise D.strength)⁻¹ • spinProj (e : Amb n) (P u) : Amb n) i.2) (ambientConfig p)
    exact (EuclideanSpace.proj i.2).contDiff.contDiffAt.comp _
      (h.const_smul (spinNoise D.strength)⁻¹)
  have hin : ContDiffAt ℝ (⊤ : ENat) (ambientInput D e) (ambientConfig p) := by
    refine contDiffAt_pi.mpr fun i => ?_
    let P : AmbientPair D →L[ℝ] Amb n := ContinuousLinearMap.proj (Sum.inr (D.chart.parent i.1))
    let Q : AmbientPair D →L[ℝ] Amb n := ContinuousLinearMap.proj (Sum.inl i.1)
    have ht : ContDiffAt ℝ (⊤ : ENat) (spinTriple D e i.1) (ambientConfig p) :=
      contDiffAt_const.prodMk (P.contDiff.contDiffAt.prodMk Q.contDiff.contDiffAt)
    have hpos : -1 < inner ℝ (spinTriple D e i.1 (ambientConfig p)).2.1
        (spinTriple D e i.1 (ambientConfig p)).1 := by
      rw [real_inner_comm]
      exact lt_trans (by norm_num) (hanti _)
    unfold ambientInput
    exact (EuclideanSpace.proj i.2).contDiff.contDiffAt.comp _
      (((physicalInput_smooth _ hpos).comp _ ht).const_smul (spinNoise D.strength)⁻¹)
  exact hout.prodMk hin

/-- The strength cost for pulling both common coordinates back to the spin variables is
at most one power, independent of the derivative or inverse order. -/
theorem ambientCoords_jets (n r : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L),
      ChartReady D → ∀ (e : Sph n) (p : Config (JointSite D) n),
      (∀ j : Coarse D, 0 ≤ inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n)) →
      LiftFlatScore.JetAt r (ambientCoords D e) (ambientConfig p) (K*D.strength) := by
  obtain ⟨B, hB, hj⟩ := physicalInput_jets n r
  let K := r.factorial * B
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) hB
  refine ⟨K, hK, ?_⟩
  intro L _ D hr e p hanti
  have hb := hr.positive
  let g := (spinNoise D.strength)⁻¹
  have hg : ‖g‖ ≤ D.strength := noise_inv_le D hr
  have hproj (i : Fin n) : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      change ‖v i‖ ≤ ‖v‖
      exact PiLp.norm_apply_le v i
  have hout := SpinAuxPotential.jet_pi (show 0 ≤ K*D.strength by positivity)
    fun i : OutputCoord D =>
      (((site_jet r (ambientConfig p) (Sum.inr i.1) (by simp [ambientConfig])).map
        (projection e)).smul g).map (EuclideanSpace.proj i.2) |>.mono (by
          calc
            _ ≤ 1 * (‖g‖ * (1 * 1)) := by
              gcongr
              · exact hproj _
              · exact projection_norm e
            _ ≤ K*D.strength := by
              rw [mul_one, mul_one, one_mul]
              exact hg.trans (le_mul_of_one_le_left hb.le hK))
  have hin := SpinAuxPotential.jet_pi (show 0 ≤ K*D.strength by positivity)
    fun i : InputCoord D => by
      let hp := spinTriple D e i.1 (ambientConfig p)
      have hpos : 0 ≤ inner ℝ hp.2.1 hp.1 := by
        rw [real_inner_comm]
        exact hanti (D.chart.parent i.1)
      have h := (triple_jet D e i.1 r p).comp (hj hp (by simp [hp,spinTriple])
        (by simp [hp,spinTriple,ambientConfig]) (by simp [hp,spinTriple,ambientConfig]) hpos)
      rw [max_self, one_pow, mul_one] at h
      exact ((h.smul g).map (EuclideanSpace.proj i.2)).mono (by
        calc
          _ ≤ 1 * (D.strength*K) := by gcongr; exact hproj _
          _ = _ := by ring)
  have hout' : LiftFlatScore.JetAt r (ambientOutput D e) (ambientConfig p) (K*D.strength) := hout
  have hin' : LiftFlatScore.JetAt r (ambientInput D e) (ambientConfig p) (K*D.strength) := hin
  unfold ambientCoords
  simpa only [max_self] using hout'.pair hin'

end

end SigmaModel.LiftUncutSmoothProof


