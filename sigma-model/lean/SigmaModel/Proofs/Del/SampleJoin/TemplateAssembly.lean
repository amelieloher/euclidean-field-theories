module

public import SigmaModel.Proofs.Del.SampleJoin.EdgeTransfer
public import SigmaModel.Proofs.Del.SampleJoin.TemplateChain
public import SigmaModel.Proofs.Del.SampleJoin.FiniteThresholds

/-!
# Transferring one complete template for DelSampleJoin

Collect all vertex and edge thresholds of the finite continuum chain and
concatenate the transferred pieces, P2:L4505–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Set

theorem uniform_vertex_transfer (increment : DelSmoothIncrement.Stmt)
    {L : ℕ} {rules : Rules 3 L} (hrules : rules.Valid)
    {r b e : ℝ} (hr : 1 ≤ r) (hb : 0 < b) (he : 0 < e)
    {anchor ref : JoinContField} (href : JoinContRegular (bufferRadius r + 1) ref)
    (hex : EqOn ref anchor (Metric.ball (0 : E2) r)ᶜ)
    {m : ℕ} (v : Fin m → JoinContField)
    (hv : ∀ i, JoinContRegular (bufferRadius r + 1) (v i) ∧
      EqOn (v i) anchor (Metric.ball (0 : E2) r)ᶜ) :
    ∃ h₀ b₀ : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧
      ∀ (J : SamplingLevel rules) {o : Site J.side J.side} {h δ : ℝ},
      ∀ W : PatchWindow rules.t o r h δ, W.anchor = anchor →
        h ≤ h₀ → b₀ ≤ J.stiffness → 0 < δ → b + 2 * δ ≤ min rules.t.τ rules.t.ε →
        W.seed_threshold ≤ b → ∀ i, TemplateVertex J W b e ref (v i) := by
  let P (i : Fin m) (h c _ : ℝ) :=
    ∀ (J : SamplingLevel rules) {o : Site J.side J.side} {δ : ℝ},
      ∀ W : PatchWindow rules.t o r h δ, W.anchor = anchor →
        c ≤ J.stiffness → 0 < δ → b + 2 * δ ≤ min rules.t.τ rules.t.ε →
        W.seed_threshold ≤ b → TemplateVertex J W b e ref (v i)
  have hproc (i : Fin m) (_ : i ∈ (univ : Set (Fin m))) :
      ∃ h₀ b₀ K : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧ 1 ≤ K ∧
        ∀ h c len : ℝ, h ≤ h₀ → b₀ ≤ c → K ≤ len → P i h c len := by
    obtain ⟨h₀, b₀, hh₀, hb₀, hi⟩ :=
      vertex_transfer increment hrules hr hb he href (hv i).1 hex (hv i).2
    refine ⟨h₀, b₀, 1, hh₀, hb₀, le_rfl, ?_⟩
    intro h c len hh hc _ J o δ W hanchor hs hδ hguard hseed
    obtain ⟨hm, hch, hE⟩ := hi J W hanchor hh (hc.trans hs) hδ hguard hseed
    refine ⟨hm, hch, ?_⟩
    unfold templateEnergy
    linarith only [(abs_le.mp hE).2]
  obtain ⟨h₀, b₀, len, hh₀, hb₀, hlen, h⟩ := finite_uniform_thresholds finite_univ P hproc
  refine ⟨h₀, b₀, hh₀, hb₀, ?_⟩
  intro J o h' δ W hanchor hh hs hδ hguard hseed i
  exact h i (mem_univ _) h' b₀ len hh le_rfl le_rfl J W hanchor hs hδ hguard hseed

@[expose] def TemplateRule {L : ℕ} (rules : Rules 3 L) (ψ : ℝ → ℝ) (frame : Sph 3 → Sph 3)
    (r b e eps D s h₀ b₀ len : ℝ) (N : ℕ) (ref left right : JoinContField) : Prop :=
  ∀ (k : ℕ), let h := (L : ℝ) ^ (-(k : ℤ))
  ∀ (J : SamplingLevel rules) {o : Site J.side J.side} {δ : ℝ},
  ∀ W : PatchWindow rules.t o r h δ, W.anchor = left →
    h ≤ h₀ → b₀ ≤ J.stiffness → 0 < δ → b + 2 * δ ≤ min rules.t.τ rules.t.ε →
    W.seed_threshold ≤ b → 2 * δ ≤ s ^ (-4 : ℝ) →
    ∀ M : ℝ, J.energy (W.sample ref) ≤ M + e →
    ∃ n ≤ N, SampleChain (J := J) W ψ D s frame M eps n (len * (1 + k))
      (W.sample left) (W.sample right)

theorem template_transfer (increment : DelSmoothIncrement.Stmt)
    {L : ℕ} {rules : Rules 3 L} (hrules : rules.Valid) (hL : 1 ≤ L)
    {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {frame : Sph 3 → Sph 3} (hframe : Del.IsFrame frame)
    {r b e eps D s : ℝ} (hr : 1 ≤ r) (C : ProfileControls rules ψ frame b e eps D s)
    {ref left right : JoinContField} (href : JoinContRegular (bufferRadius r + 1) ref)
    (hex : EqOn ref left (Metric.ball (0 : E2) r)ᶜ)
    {n : ℕ}
    (chain : JoinContChain ψ (10000 * (D + 1)) (bufferRadius r + 1) (Metric.ball 0 r)
      (templateEnergy r ref + e) n left right) :
    ∃ (N : ℕ) (h₀ b₀ len : ℝ), 0 < h₀ ∧ 1 ≤ b₀ ∧ 1 ≤ len ∧
      TemplateRule rules ψ frame r b e eps D s h₀ b₀ len N ref left right := by
  obtain ⟨m, v, weight, h0, h1, _, _, hV, hS⟩ := template_finite_chain chain
  obtain ⟨h₁, b₁, hh₁, hb₁, hvertex⟩ := uniform_vertex_transfer increment hrules
    hr C.chord C.error href hex v (fun i => ⟨(hV i).1, (hV i).2.2⟩)
  let P (i : Fin m) (h₀ b₀ len : ℝ) :=
    ∀ (k : ℕ), let h := (L : ℝ) ^ (-(k : ℤ))
    ∀ (J : SamplingLevel rules) {o : Site J.side J.side} {δ : ℝ},
    ∀ W : PatchWindow rules.t o r h δ, W.anchor = left →
      h ≤ h₀ → b₀ ≤ J.stiffness → 0 < δ → b + 2 * δ ≤ min rules.t.τ rules.t.ε →
      2 * δ ≤ s ^ (-4 : ℝ) →
      ∀ M : ℝ, J.energy (W.sample ref) ≤ M + e →
      TemplateVertex J W b e ref (v i.castSucc) → TemplateVertex J W b e ref (v i.succ) →
      ∃ n ≤ 3, SampleChain (J := J) W ψ D s frame M eps n (len * (1 + k))
        (W.sample (v i.castSucc)) (W.sample (v i.succ))
  have hproc (i : Fin m) (_ : i ∈ (univ : Set (Fin m))) :
      ∃ h₀ b₀ K : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧ 1 ≤ K ∧
        ∀ h c len : ℝ, h ≤ h₀ → b₀ ≤ c → K ≤ len → P i h c len := by
    have hA := hV i.castSucc
    have hB := hV i.succ
    obtain ⟨h₀, b₀, l, hh₀, hb₀, hl, hstep⟩ := edge_transfer increment hrules hL hψ hframe hr C
      hA.1 hB.1 hA.2.2 hB.2.2 hA.2.1 hB.2.1 (hS i)
    refine ⟨h₀, b₀, l, hh₀, hb₀, hl, ?_⟩
    intro h c len hh hc hlen k g J o δ W hanchor hg hs hδ hguard hδs M hE ha hw
    obtain ⟨n, hn, hstep'⟩ := hstep k J W hanchor (hg.trans hh) (hc.trans hs)
      hδ hguard hδs M hE ha hw
    refine ⟨n, hn, ?_⟩
    unfold SampleChain at hstep' ⊢
    exact hstep'.weaken (mul_le_mul_of_nonneg_right hlen (by positivity))
      (fun _ h => h) (fun _ _ _ h => h)
  obtain ⟨h₂, b₂, len, hh₂, hb₂, hlen, hedges⟩ := finite_uniform_thresholds finite_univ P hproc
  refine ⟨m * 3, min h₁ h₂, max b₁ b₂, max 1 ((m : ℝ) * len), lt_min hh₁ hh₂,
    hb₁.trans (le_max_left _ _), le_max_left _ _, ?_⟩
  intro k h J o δ W hanchor hh hs hδ hguard hseed hδs M hrefE
  have hvertex' := hvertex J W hanchor (hh.trans (min_le_left _ _))
    ((le_max_left _ _).trans hs) hδ hguard hseed
  have hvertices (i : Fin (m + 1)) :
      agreesOff (pathBall o r h) W.base (W.sample (v i)) ∧
      marginAt rules.t (pathBall o r h) δ (W.sample (v i)) ∧
      J.energy (W.sample (v i)) ≤ M + 4 * eps := by
    refine ⟨W.sample_agreesOff _, (hvertex' i).1, ?_⟩
    have hEi : templateEnergy r (v i) ≤ templateEnergy r ref + e := (hV i).2.1
    exact (hvertex' i).2.2.trans (by linarith only [hrefE, hEi, C.reserve, C.error])
  have hedge' (i : Fin m) := hedges i (mem_univ _) h₂ b₂ len le_rfl le_rfl le_rfl
    k J W hanchor (hh.trans (min_le_right _ _)) ((le_max_right _ _).trans hs) hδ hguard hδs
    M hrefE (hvertex' i.castSucc) (hvertex' i.succ)
  obtain ⟨n', hn', hchain⟩ := SampleChain.of_sequence (ψ := ψ) (D := D) (s := s) (frame := frame)
    (W.sample ∘ v) hvertices hedge'
  refine ⟨n', hn', ?_⟩
  have hchain' := hchain
  simp only [Function.comp_apply, h0, h1] at hchain'
  unfold SampleChain at hchain' ⊢
  exact hchain'.weaken (by rw [← mul_assoc]; exact
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    (fun _ h => h) (fun _ _ _ h => h)

end SigmaModel.DelSampleJoin
