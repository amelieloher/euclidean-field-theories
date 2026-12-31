module

public import SigmaModel.Proofs.Del.SampleJoin.JumpTransfer
public import SigmaModel.Proofs.Del.SampleJoin.TemplateTransfer

/-!
# Edge transfer with a common cap for DelSampleJoin

A smooth arc uses the sampled vertex estimates at its start. At a jump the
continuum gap places the flat lattice sample in the prescribed energy class,
P2:L4505–4517.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Set

structure ProfileControls {L : ℕ} (rules : Rules 3 L) (ψ : ℝ → ℝ)
    (frame : Sph 3 → Sph 3) (b e eps D s : ℝ) where
  moveTail : ℝ
  shrinkTail : ℝ
  minScale : ℝ
  stiffness : ℝ
  speed : ℝ
  error : 0 < e
  reserve : e ≤ eps / 2
  chord : 0 < b
  ratio : 1 ≤ D
  scale : 4 ≤ s
  largeScale : minScale ≤ s
  stiff : 1 ≤ stiffness
  speed_pos : 0 < speed
  moveError : moveTail / D ^ 2 ≤ e
  shrinkError : shrinkTail / D ^ 2 ≤ e
  move : MoveRule rules ψ moveTail
  shrink : ShrinkRule rules ψ frame e b shrinkTail D minScale stiffness speed

@[expose] noncomputable def templateEnergy (r : ℝ) (v : JoinContField) : ℝ :=
  joinContEnergy v (joinContDisk (bufferRadius r + 1))

@[expose] def TemplateVertex {L : ℕ} {rules : Rules 3 L} (J : SamplingLevel rules)
    {o : Site J.side J.side} {r h δ : ℝ} (W : PatchWindow rules.t o r h δ)
    (b e : ℝ) (ref v : JoinContField) : Prop :=
  marginAt rules.t (pathBall o r h) δ (W.sample v) ∧
  chordWindow o (Nat.ceil (100 * (pathRadius r + 10) / h)) b (W.sample v) ∧
  J.energy (W.sample v) ≤ J.energy (W.sample ref) + (templateEnergy r v - templateEnergy r ref) + e

theorem edge_transfer (increment : DelSmoothIncrement.Stmt)
    {L : ℕ} {rules : Rules 3 L} (hrules : rules.Valid) (hL : 1 ≤ L)
    {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {frame : Sph 3 → Sph 3} (hframe : Del.IsFrame frame)
    {r b e eps D s : ℝ} (hr : 1 ≤ r) (C : ProfileControls rules ψ frame b e eps D s)
    {anchor ref a w : JoinContField}
    (ha : JoinContRegular (bufferRadius r + 1) a)
    (hw : JoinContRegular (bufferRadius r + 1) w)
    (hea : EqOn a anchor (Metric.ball (0 : E2) r)ᶜ)
    (hew : EqOn w anchor (Metric.ball (0 : E2) r)ᶜ)
    (hEa : templateEnergy r a ≤ templateEnergy r ref + e)
    (hEw : templateEnergy r w ≤ templateEnergy r ref + e)
    (hedge : (∃ p, JoinContHomotopy (bufferRadius r + 1) (Metric.ball 0 r)
      (templateEnergy r ref + e) a w p) ∨
      JoinContInsertion ψ (10000 * (D + 1)) (bufferRadius r + 1) (Metric.ball 0 r) a w ∨
      JoinContInsertion ψ (10000 * (D + 1)) (bufferRadius r + 1) (Metric.ball 0 r) w a) :
    ∃ h₀ b₀ len : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧ 1 ≤ len ∧
      ∀ (k : ℕ), let h := (L : ℝ) ^ (-(k : ℤ))
      ∀ (J : SamplingLevel rules) {o : Site J.side J.side} {δ : ℝ},
      ∀ W : PatchWindow rules.t o r h δ, W.anchor = anchor →
      h ≤ h₀ → b₀ ≤ J.stiffness → 0 < δ → b + 2 * δ ≤ min rules.t.τ rules.t.ε →
      2 * δ ≤ s ^ (-4 : ℝ) →
      ∀ M : ℝ, J.energy (W.sample ref) ≤ M + e →
      TemplateVertex J W b e ref a → TemplateVertex J W b e ref w →
      ∃ n ≤ 3, SampleChain (J := J) W ψ D s frame M eps n (len * (1 + k))
        (W.sample a) (W.sample w) := by
  have hreserve := C.reserve
  have he := C.error
  rcases hedge with ⟨p, hp⟩ | hJmp | hJmp
  · obtain ⟨h₀, b₀, len, hh₀, hb₀, hlen, hinc⟩ :=
      homotopy_transfer increment hrules hr C.chord he hp hea
    refine ⟨h₀, b₀, max 1 len, hh₀, hb₀, le_max_left _ _, ?_⟩
    intro k h J o δ W hanchor hh hb hδ hguard _ M hE hv _
    have hB := hinc J W hanchor hh hb hδ hguard
    have hvE : J.energy (W.sample a) ≤ J.energy (W.sample ref) +
        (templateEnergy r a - templateEnergy r ref) + e := hv.2.2
    have hheight : J.energy (W.sample a) +
        (templateEnergy r ref + e - templateEnergy r a) + e ≤ M + 4 * eps := by
      linarith only [hE, hvE, hreserve, he]
    refine ⟨1, by decide, ?_⟩
    have hc := SampleChain.of_arc (ψ := ψ) (D := D) (s := s) (frame := frame)
      (W.sample_agreesOff a) (compactArc_mono_energy hheight hB)
    unfold SampleChain at hc ⊢
    refine hc.weaken ?_ (fun _ h => h) (fun _ _ _ h => h)
    exact (le_max_right _ _).trans (le_mul_of_one_le_right
      (zero_le_one.trans (le_max_left _ _)) (le_add_of_nonneg_right (Nat.cast_nonneg k)))
  · obtain ⟨h₀, b₀, len, hh₀, hb₀, hlen, hinc⟩ :=
      jump_transfer hL hψ hframe hr C.chord he hreserve C.ratio C.scale C.largeScale C.stiff
        C.speed_pos C.moveError C.shrinkError C.move C.shrink ha hw hea hJmp
    refine ⟨h₀, b₀, max 1 len, hh₀, hb₀, le_max_left _ _, ?_⟩
    intro k h J o δ W hanchor hh hb hδ hguard hδs M hE hva hvw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, gap⟩ := hJmp
    change templateEnergy r a + 4 * Real.pi ≤ templateEnergy r w at gap
    have hEa' : J.energy (W.sample a) ≤ M + 3 * e - 4 * Real.pi := by
      linarith only [hEa, hEw, hE, hva.2.2, gap]
    have hEw' : J.energy (W.sample w) ≤ M + 3 * e := by linarith only [hEw, hE, hvw.2.2]
    have hc := (hinc k J W hanchor hh hb hδ hguard hδs M hEa' hEw' hva.2.1).reverse
    refine ⟨3, le_rfl, ?_⟩
    unfold SampleChain at hc ⊢
    exact hc.weaken (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (fun _ h => h) (fun _ _ _ h => h)
  · obtain ⟨h₀, b₀, len, hh₀, hb₀, hlen, hinc⟩ :=
      jump_transfer hL hψ hframe hr C.chord he hreserve C.ratio C.scale C.largeScale C.stiff
        C.speed_pos C.moveError C.shrinkError C.move C.shrink hw ha hew hJmp
    refine ⟨h₀, b₀, max 1 len, hh₀, hb₀, le_max_left _ _, ?_⟩
    intro k h J o δ W hanchor hh hb hδ hguard hδs M hE hva hvw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, gap⟩ := hJmp
    change templateEnergy r w + 4 * Real.pi ≤ templateEnergy r a at gap
    have hEw' : J.energy (W.sample w) ≤ M + 3 * e - 4 * Real.pi := by
      linarith only [hEa, hEw, hE, hvw.2.2, gap]
    have hEa' : J.energy (W.sample a) ≤ M + 3 * e := by linarith only [hEa, hE, hva.2.2]
    have hc := hinc k J W hanchor hh hb hδ hguard hδs M hEw' hEa' hvw.2.1
    refine ⟨3, le_rfl, ?_⟩
    unfold SampleChain at hc ⊢
    exact hc.weaken (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (fun _ h => h) (fun _ _ _ h => h)

end SigmaModel.DelSampleJoin


