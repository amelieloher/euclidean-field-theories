module

public import SigmaModel.Proofs.Del.SampleJoin.FamilyInstances
public import SigmaModel.Proofs.Del.SampleJoin.SampleChain

/-!
# Transferring vertices and smooth edges of DelSampleJoin

Compare each vertex to a common sampled reference. A smooth edge then
uses its first vertex as the reference along the edge, P2:L4505–4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Set

theorem vertex_transfer (increment : DelSmoothIncrement.Stmt)
    {L : ℕ} {rules : Rules 3 L} (hrules : rules.Valid)
    {r b e : ℝ} (hr : 1 ≤ r) (hb : 0 < b) (he : 0 < e)
    {anchor ref v : JoinContField}
    (hregRef : JoinContRegular (bufferRadius r + 1) ref)
    (hregV : JoinContRegular (bufferRadius r + 1) v)
    (heRef : EqOn ref anchor (Metric.ball (0 : E2) r)ᶜ)
    (heV : EqOn v anchor (Metric.ball (0 : E2) r)ᶜ) :
    ∃ h₀ b₀ : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧
      ∀ (J : SamplingLevel rules) {o : Site J.side J.side} {h δ : ℝ},
      ∀ W : PatchWindow rules.t o r h δ, W.anchor = anchor →
        h ≤ h₀ → b₀ ≤ J.stiffness → 0 < δ → b + 2 * δ ≤ min rules.t.τ rules.t.ε →
        W.seed_threshold ≤ b →
        marginAt rules.t (pathBall o r h) δ (W.sample v) ∧
        chordWindow o (Nat.ceil (100 * (pathRadius r + 10) / h)) b (W.sample v) ∧
        |J.energy (W.sample v) - J.energy (W.sample ref) -
          (joinContEnergy v (joinContDisk (bufferRadius r + 1)) -
            joinContEnergy ref (joinContDisk (bufferRadius r + 1)))| ≤ e := by
  have hle : bufferRadius r ≤ bufferRadius r + 1 := by linarith
  have F := samplePair_family (regular_restrict hle hregRef) (regular_restrict hle hregV) heRef heV
  obtain ⟨h₀, b₀, B, hh₀, hb₀, hB, hinc⟩ := sampleFamily_uniform increment hrules hr F he
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  refine ⟨min h₀ (b / B), b₀, lt_min hh₀ (by positivity), hb₀, ?_⟩
  intro J o h δ W hanchor hh hstiff hδ hguard hseed
  have hBh : B * h ≤ b := by
    rw [mul_comm]
    exact (le_div_iff₀ hB₀).mp (hh.trans (min_le_right _ _))
  obtain ⟨hM, hE⟩ := hinc J W hanchor (hh.trans (min_le_left _ _)) hstiff hδ
    (by linarith only [hBh, hguard])
  have ha := hM 1 (Or.inr rfl)
  rw [samplePair_one] at ha
  have hl := hE 0 (Or.inl rfl) 1 (Or.inr rfl)
  rw [samplePair_zero, samplePair_one] at hl
  have hup : r ≤ bufferRadius r := by unfold bufferRadius; linarith
  have hdiff := paired_energy_extension hup hle hregRef hregV
    ((heV.trans heRef.symm).mono (compl_subset_compl.2 Metric.ball_subset_closedBall))
  have hdiff' : joinContEnergy v (joinContDisk (bufferRadius r + 1)) -
      joinContEnergy ref (joinContDisk (bufferRadius r + 1)) =
      joinContEnergy v (joinContDisk (bufferRadius r)) -
      joinContEnergy ref (joinContDisk (bufferRadius r)) := by linarith only [hdiff]
  exact ⟨ha.1, fun f hf => (ha.2 f hf).trans (max_le hseed hBh), hdiff' ▸ hl⟩

theorem homotopy_transfer (increment : DelSmoothIncrement.Stmt)
    {L : ℕ} {rules : Rules 3 L} (hrules : rules.Valid)
    {r b e cap : ℝ} (hr : 1 ≤ r) (hb : 0 < b) (he : 0 < e)
    {anchor a w : JoinContField} {v : ℝ → JoinContField}
    (hv : JoinContHomotopy (bufferRadius r + 1) (Metric.ball 0 r) cap a w v)
    (hext : EqOn a anchor (Metric.ball (0 : E2) r)ᶜ) :
    ∃ h₀ b₀ len : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧ 0 < len ∧
      ∀ (J : SamplingLevel rules) {o : Site J.side J.side} {h δ : ℝ},
      ∀ W : PatchWindow rules.t o r h δ, W.anchor = anchor →
      h ≤ h₀ → b₀ ≤ J.stiffness → 0 < δ → b + 2 * δ ≤ min rules.t.τ rules.t.ε →
      compactArc rules.t (pathBall o r h) J.energy
        (J.energy (W.sample a) + (cap - joinContEnergy a (joinContDisk (bufferRadius r + 1))) + e)
        δ len (W.sample a) (W.sample w) := by
  have hR : bufferRadius r ≤ bufferRadius r + 1 := by linarith
  have F := homotopy_sample_family hR hv hext
  obtain ⟨h₀, b₀, B, hh₀, hb₀, hB, hinc⟩ := sampleFamily_uniform increment hrules hr F he
  obtain ⟨K, hK, hspeed⟩ := hv.2.2.2.2.2
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  refine ⟨min h₀ (b / B), b₀, Real.pi / 2 * (K + 1), lt_min hh₀ (by positivity), hb₀,
    by positivity, ?_⟩
  intro J o h δ W hanchor hh hstiff hδ hguard
  have hF : ContinuumSampleFamily (Icc 0 1) r W.anchor v := by rw [hanchor]; exact F
  have hBh : B * h ≤ b := by
    rw [mul_comm]
    exact (le_div_iff₀ hB₀).mp (hh.trans (min_le_right _ _))
  obtain ⟨hM, hE⟩ := hinc J W hanchor (hh.trans (min_le_left _ _)) hstiff hδ
    (by linarith only [hBh, hguard])
  have harc := W.compactArc_of_sampledFamily hK hF (E := J.energy)
    (height := J.energy (W.sample a) +
      (cap - joinContEnergy a (joinContDisk (bufferRadius r + 1))) + e) ?_ ?_
  · rwa [hv.1, hv.2.1] at harc
  · intro u hu
    refine ⟨(hM u hu).1, ?_⟩
    have hd := (abs_le.mp (hE 0 (by simp) u hu)).2
    rw [hv.1] at hd
    have hregA := (hv.2.2.1 0 (by simp)).1
    rw [hv.1] at hregA
    have ht := hv.2.2.1 u hu
    have hup : r ≤ bufferRadius r := by unfold bufferRadius; linarith
    have hdiff := paired_energy_extension hup hR hregA ht.1
      (ht.2.1.mono (compl_subset_compl.2 Metric.ball_subset_closedBall))
    linarith only [hd, hdiff, ht.2.2]
  · intro u hu w hw x hx
    exact hspeed u hu w hw x (Metric.closedBall_subset_ball (by linarith) hx)

end SigmaModel.DelSampleJoin
