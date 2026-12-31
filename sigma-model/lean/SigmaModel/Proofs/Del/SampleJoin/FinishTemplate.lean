module

public import SigmaModel.Proofs.Del.SampleJoin.TemplateNetTransfer
public import SigmaModel.Proofs.Del.SampleJoin.Glue

/-!
# Connecting the transferred template to the endpoints of DelSampleJoin

The left blend supplies the lattice exterior for the template. The right
blend has the same exterior and reads the final template field on the patch.
The two short arcs complete the path, P2:L4500–4507 and P2:L4517–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Set

theorem finish_template {L : ℕ} {rules : Rules 3 L} {ψ : ℝ → ℝ} {frame : Sph 3 → Sph 3}
    {r b e eps D s h₀ b₀ len c ζ : ℝ} {N : ℕ} (he : 0 < e) (heps : e ≤ eps / 2)
    {left right : JoinContField} (hleft : JoinContRegular (bufferRadius r) left)
    (hright : JoinContRegular (bufferRadius r) right)
    (hext : EqOn left right (Metric.ball (0 : E2) r)ᶜ)
    (hT : TemplateRule rules ψ frame r b e eps D s h₀ b₀ len N
      (templateReference r left right) left right)
    (k : ℕ) (J : SamplingLevel rules) {o : Site J.side J.side} {δ : ℝ}
    {q q' : Spins J.side 3} :
    let h := (L : ℝ) ^ (-(k : ℤ))
    let P := pathBall o r h
    ∀ hnear : ∀ x, ‖nodePoint h o x‖ ≤ blendRadius r → ‖left (nodePoint h o x) - q x‖ ≤ 1 / 2,
    ∀ hnear' : ∀ x, ‖nodePoint h o x‖ ≤ blendRadius r → ‖right (nodePoint h o x) - q' x‖ ≤ 1 / 2,
    let ul := (radialBlend h (blendRadius r) o q left hnear).path 1
    let ur := (radialBlend h (blendRadius r) o q' right hnear').path 1
    compactArc rules.t P J.energy (J.energy q + e) δ (Real.pi / 2) q ul →
    compactArc rules.t P J.energy (J.energy q' + e) δ (Real.pi / 2) q' ur →
    agreesOff (sampleSupport o r h) q q' →
    1 ≤ r → 0 < h → h ≤ 1 → h ≤ h₀ → b₀ ≤ J.stiffness →
    1000 * (pathRadius r + 10) / h < J.side →
    0 ≤ c → Ecut rules.t.rate q ≤ c ^ Compact.p → c + 2 * δ ≤ rules.t.τ →
    Nat.ceil (pathRadius r / h) + 2 * rules.t.rcut + 2 ≤
      Nat.ceil (100 * (pathRadius r + 10) / h) →
    chordWindow o (Nat.ceil (100 * (pathRadius r + 10) / h)) ζ ul →
    0 < δ → ζ ≤ b → b + 2 * δ ≤ min rules.t.τ rules.t.ε → 2 * δ ≤ s ^ (-4 : ℝ) →
    BallPath rules.t P (Finset.univ.filter (fun p => testSquare D s p ⊆ P))
      ((J.chain.laws false).U J.i) ψ D s frame eps δ ((len + Real.pi) * (1 + k)) (N + 2) q q' := by
  intro h P hnear hnear' ul ur harc harc' hq hr hh hh₁ hh₀ hb₀ hR hc hEq hτ
    hcut hch hδ hζ hguard hδs
  have hread (x : Site J.side J.side) (hx : x ∈ readoutWindow o r h) :
      (ul x : Amb 3) = left (nodePoint h o x) :=
    radialBlend_reads_template (readout_node_in_plateau hh hh₁ hr hx)
      (hleft.2 _ (readout_node_in_buffer hh hh₁ hr hx))
  let W : PatchWindow rules.t o r h δ :=
    ⟨q, ul, hh, hh₁, hr, hR, c, hc, hEq, hτ, ζ, hch, by linarith only [hζ, hguard], hcut,
      (compactArc_endpoints harc).2.1, left, hread⟩
  have hs₀ : W.sample left = ul := W.sample_anchor hleft
  have hs₁ : W.sample right = ur := by
    rw [W.sample_eq_patch hright]
    exact patchSample_radialBlend_endpoint hq (fun x hx => hext (support_node_off hh hx))
      (fun _ hx => readout_node_in_plateau hh hh₁ hr (W.support_subset_window hx))
      (fun _ hx => hright.2 _ (W.node_mem (W.support_subset_window hx)))
  let M := max (J.energy q) (J.energy q')
  have hE₀ : J.energy ul ≤ M + e := ((compactArc_endpoints harc).2.2.2).trans
    (add_le_add (le_max_left _ _) le_rfl)
  have hE₁ : J.energy ur ≤ M + e := ((compactArc_endpoints harc').2.2.2).trans
    (add_le_add (le_max_right _ _) le_rfl)
  have hRef : J.energy (W.sample (templateReference r left right)) ≤ M + e := by
    rcases templateReference_cases r left right with he | he
    · rwa [he, hs₀]
    · rwa [he, hs₁]
  obtain ⟨n, hn, hmid⟩ := hT k J W rfl hh₀ hb₀ hδ hguard hζ hδs M hRef
  rw [hs₀, hs₁] at hmid
  have hM₀ : J.energy q ≤ M := le_max_left _ _
  have hM₁ : J.energy q' ≤ M := le_max_right _ _
  have h₀' : J.energy q + e ≤ M + 4 * eps := by linarith only [hM₀, he, heps]
  have h₁' : J.energy q' + e ≤ M + 4 * eps := by linarith only [hM₁, he, heps]
  have hstart := SampleChain.of_arc (ψ := ψ) (D := D) (s := s) (frame := frame) (W := W)
    (a := q) (fun _ _ => rfl) (compactArc_mono_energy h₀' harc)
  have hend := SampleChain.of_arc (ψ := ψ) (D := D) (s := s) (frame := frame) (W := W)
    ((hs₁ ▸ W.sample_agreesOff right) : agreesOff P q ur)
    (compactArc_reverse (compactArc_mono_energy h₁' harc'))
  unfold SampleChain at hstart hend hmid
  have hfull := (hstart.trans hmid).trans hend
  refine ChainWithin.ballPath (m := 1 + n + 1) (by omega) (hfull.weaken ?_
    (fun _ h => h) (fun _ _ _ h => h))
  nlinarith only [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) k)]

end SigmaModel.DelSampleJoin
