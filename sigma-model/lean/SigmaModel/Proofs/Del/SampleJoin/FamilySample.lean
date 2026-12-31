module

public import SigmaModel.Proofs.Del.SampleJoin.SamplingLevel
public import SigmaModel.Proofs.Del.SampleJoin.SmoothTransfer
public import SigmaModel.Proofs.Del.SampleJoin.Templates

/-!
# A common family estimate for DelSampleJoin

A compact family of continuum fields reads exactly on one lattice window.
D4 gives its energy differences and the derivative bound gives its chart and
cutoff margins, P2:L4482–4488 and P2:L4505–4517.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Set

structure ContinuumSampleFamily {T : Type} [PseudoMetricSpace T]
    (I : Set T) (r : ℝ) (anchor : JoinContField) (v : T → JoinContField) : Prop where
  compact : IsCompact I
  regular : ∀ u ∈ I, JoinContRegular (bufferRadius r) (v u)
  exterior : ∀ u ∈ I, EqOn (v u) anchor (Metric.ball (0 : E2) r)ᶜ
  derivative : ContinuousOn (fun p : T × E2 => fderiv ℝ (v p.1) p.2)
    (I ×ˢ joinContDisk (bufferRadius r + 1))

theorem sampleFamily_uniform (increment : DelSmoothIncrement.Stmt)
    {L : ℕ} {rules : Rules 3 L} (hrules : rules.Valid)
    {T : Type} [PseudoMetricSpace T] {I : Set T} {r : ℝ} (hr : 1 ≤ r)
    {anchor : JoinContField} {v : T → JoinContField} (F : ContinuumSampleFamily I r anchor v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ b₀ B : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧ 1 ≤ B ∧
      ∀ (J : SamplingLevel rules) {o : Site J.side J.side} {h δ : ℝ},
        ∀ p : PatchWindow rules.t o r h δ, p.anchor = anchor →
        h ≤ h₀ → b₀ ≤ J.stiffness → 0 < δ → B * h + 2 * δ ≤ min rules.t.τ rules.t.ε →
        (∀ u ∈ I, marginAt rules.t (pathBall o r h) δ (p.sample (v u)) ∧
          chordWindow o (Nat.ceil (100 * (pathRadius r + 10) / h))
            (max p.seed_threshold (B * h)) (p.sample (v u))) ∧
        ∀ u ∈ I, ∀ w ∈ I,
          |J.energy (p.sample (v w)) - J.energy (p.sample (v u)) -
            (joinContEnergy (v w) (joinContDisk (bufferRadius r)) -
              joinContEnergy (v u) (joinContDisk (bufferRadius r)))| ≤ ε := by
  have hsub : joinContRegion (200 * (r + 10)) ⊆ joinContRegion (bufferRadius r) := by
    apply Metric.ball_subset_ball
    unfold bufferRadius
    linarith
  have hreg (u : T) (hu : u ∈ I) : JoinContRegular (200 * (r + 10)) (v u) :=
    ⟨(F.regular u hu).1.mono hsub, fun x hx => (F.regular u hu).2 x (hsub hx)⟩
  have hoff (u : T) (hu : u ∈ I) (w : T) (hw : w ∈ I) :
      EqOn (v u) (v w) (joinContDisk r)ᶜ :=
    ((F.exterior u hu).trans (F.exterior w hw).symm).mono
      (compl_subset_compl.2 Metric.ball_subset_closedBall)
  have hbuffer : bufferRadius r + 1 = 200 * (r + 10) + 2 := by unfold bufferRadius; ring
  obtain ⟨h₀, b₀, hh₀, hb₀, hinc⟩ :=
    smoothFamily_increment increment hrules hr F.compact v hreg hoff
      (by rw [← hbuffer]; exact F.derivative) hε
  obtain ⟨B, hB, _, _, _, hder, _⟩ :=
    exists_spatial_modulus F.compact (isCompact_closedBall _ _) F.derivative
  refine ⟨h₀, b₀, B, hh₀, hb₀, hB, ?_⟩
  intro J o h δ p hanchor hh hb hδ hguard
  have hex (u : T) (hu : u ∈ I) : EqOn (v u) p.anchor (Metric.ball (0 : E2) r)ᶜ := by
    rw [hanchor]
    exact F.exterior u hu
  have hd' (u : T) (hu : u ∈ I) (x : E2) (hx : x ∈ joinContRegion (2 * r + 5)) :=
    hder u hu x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by unfold bufferRadius; linarith) hx))
  have hm (u : T) (hu : u ∈ I) :=
    p.sample_margin (F.regular u hu) (hex u hu) (hd' u hu) hguard
  have hc (u : T) (hu : u ∈ I) : p.sample (v u) ∈ chart rules.t.τ :=
    ((hm u hu) _ (by simpa using hδ)).1
  refine ⟨fun u hu => ⟨hm u hu, p.sample_chords (F.regular u hu) (hex u hu) (hd' u hu)⟩,
    fun u hu w hw => ?_⟩
  have hi := hinc J.H J.β J.R J.hs J.chain J.valid J.i hb h p.hg hh
    p.side_for_increment o u w hu hw
    (p.sample (v u)) (p.sample (v w)) (hc u hu) (hc w hw)
    (fun x hx => (p.sample_off (v u) x hx).symm.trans (p.sample_off (v w) x hx))
    (fun x hx => ⟨p.sample_reads (F.regular u hu) (hex u hu) x hx,
      p.sample_reads (F.regular w hw) (hex w hw) x hx⟩)
  have hle : 2 * r + 6 ≤ bufferRadius r := by unfold bufferRadius; linarith
  have he := paired_energy_extension (by linarith : r ≤ 2 * r + 6)
    hle (F.regular u hu) (F.regular w hw) (hoff w hw u hu)
  have hd : joinContEnergy (v w) (joinContDisk (bufferRadius r)) -
      joinContEnergy (v u) (joinContDisk (bufferRadius r)) =
      joinContEnergy (v w) (joinContDisk (2 * r + 6)) -
      joinContEnergy (v u) (joinContDisk (2 * r + 6)) := by linarith only [he]
  rwa [hd]

theorem PatchWindow.compactArc_of_sampledFamily {R : ℕ} [NeZero R]
    {t : Tests} {o : Site R R} {r h δ height K : ℝ} {E : Spins R 3 → ℝ}
    (p : PatchWindow t o r h δ) {v : ℝ → JoinContField} (hK : 0 ≤ K)
    (F : ContinuumSampleFamily (Icc 0 1) r p.anchor v)
    (hm : ∀ u ∈ Icc (0 : ℝ) 1, marginAt t (pathBall o r h) δ (p.sample (v u)) ∧
      E (p.sample (v u)) ≤ height)
    (hs : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ joinContDisk (bufferRadius r + 1), ‖v u x - v w x‖ ≤ K * |u - w|) :
    compactArc t (pathBall o r h) E height δ (Real.pi / 2 * (K + 1))
      (p.sample (v 0)) (p.sample (v 1)) := by
  apply compactArc_of_chordSpeed (by linarith : 0 < K + 1) (v := fun u => p.sample (v u))
  · intro u hu
    exact ⟨fun x hx => (p.sample_agreesOff (v 0) x hx).symm.trans
      (p.sample_agreesOff (v u) x hx), hm u hu⟩
  · intro u hu w hw x
    by_cases hx : x ∈ sampleSupport o r h
    · have hwin := p.support_subset_window hx
      rw [p.sample_reads (F.regular u hu) (F.exterior u hu) x hwin,
        p.sample_reads (F.regular w hw) (F.exterior w hw) x hwin]
      have hn := norm_nodePoint_le_of_mem_ceil p.hg
        (by linarith [p.radius] : 0 ≤ 100 * (r + 10)) hwin
      have hx' : nodePoint h o x ∈ joinContDisk (bufferRadius r + 1) :=
        Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]
          unfold bufferRadius
          linarith [p.hsmall])
      exact (hs u hu w hw _ hx').trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    · rw [← p.sample_off (v u) x hx, ← p.sample_off (v w) x hx, sub_self, norm_zero]
      exact mul_nonneg (by linarith) (abs_nonneg _)

end SigmaModel.DelSampleJoin
