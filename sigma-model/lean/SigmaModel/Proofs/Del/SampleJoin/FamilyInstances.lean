module

public import SigmaModel.Proofs.Del.SampleJoin.FamilySample

/-!
# Continuum families of vertices and arcs for DelSampleJoin

Two exact reads suffice to transfer vertex energies, and the homotopy interval
transfers the energy bounds between vertices, P2:L4505–4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Set

theorem regular_restrict {a b : ℝ} {v : JoinContField} (h : a ≤ b)
    (hv : JoinContRegular b v) : JoinContRegular a v := by
  have hs : joinContRegion a ⊆ joinContRegion b :=
    Metric.ball_subset_ball (by linarith)
  exact ⟨hv.1.mono hs, fun _ hx => hv.2 _ (hs hx)⟩

noncomputable def samplePair (v w : JoinContField) (u : ℝ) : JoinContField :=
  if u = 0 then v else w

theorem samplePair_zero (v w : JoinContField) : samplePair v w 0 = v := by simp [samplePair]

theorem samplePair_one (v w : JoinContField) : samplePair v w 1 = w := by simp [samplePair]

theorem samplePair_family {r : ℝ} {anchor v w : JoinContField}
    (hv : JoinContRegular (bufferRadius r) v) (hw : JoinContRegular (bufferRadius r) w)
    (hev : EqOn v anchor (Metric.ball (0 : E2) r)ᶜ)
    (hew : EqOn w anchor (Metric.ball (0 : E2) r)ᶜ) :
    ContinuumSampleFamily ({0, 1} : Set ℝ) r anchor (samplePair v w) := by
  let K := joinContDisk (bufferRadius r + 1)
  have hsub : K ⊆ joinContRegion (bufferRadius r) :=
    Metric.closedBall_subset_ball (by linarith)
  have hval (u : ℝ) (hu : u ∈ ({0, 1} : Set ℝ)) :
      samplePair v w u = v ∨ samplePair v w u = w := by
    rcases hu with h | h
    · exact Or.inl ((congrArg (samplePair v w) h).trans (samplePair_zero v w))
    · exact Or.inr ((congrArg (samplePair v w) (show u = 1 from h)).trans (samplePair_one v w))
  refine ⟨((finite_singleton (1 : ℝ)).insert 0).isCompact, ?_, ?_, ?_⟩
  · intro u hu
    rcases hval u hu with h | h <;> rw [h]
    · exact hv
    · exact hw
  · intro u hu
    rcases hval u hu with h | h <;> rw [h]
    · exact hev
    · exact hew
  · have hc (f : JoinContField) (hf : JoinContRegular (bufferRadius r) f) (u₀ : ℝ) :
        ContinuousOn (fun p : ℝ × E2 => fderiv ℝ f p.2) ({u₀} ×ˢ K) :=
      (hf.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).comp
        continuous_snd.continuousOn (fun p hp => hsub hp.2)
    have h₀ : ContinuousOn (fun p : ℝ × E2 => fderiv ℝ (samplePair v w p.1) p.2) ({0} ×ˢ K) :=
      (hc v hv 0).congr (fun p hp => by rw [show p.1 = 0 from hp.1, samplePair_zero])
    have h₁ : ContinuousOn (fun p : ℝ × E2 => fderiv ℝ (samplePair v w p.1) p.2) ({1} ×ˢ K) :=
      (hc w hw 1).congr (fun p hp => by rw [show p.1 = 1 from hp.1, samplePair_one])
    change ContinuousOn _ (({0} ∪ {1}) ×ˢ K)
    rw [union_prod]
    exact h₀.union_of_isClosed h₁ (isClosed_singleton.prod Metric.isClosed_closedBall)
      (isClosed_singleton.prod Metric.isClosed_closedBall)

theorem homotopy_sample_family {r R cap : ℝ} (hR : bufferRadius r ≤ R)
    {anchor u w : JoinContField} {v : ℝ → JoinContField}
    (hv : JoinContHomotopy R (Metric.ball 0 r) cap u w v)
    (he : EqOn u anchor (Metric.ball (0 : E2) r)ᶜ) :
    ContinuumSampleFamily (Icc 0 1) r anchor v := by
  have hsub : joinContDisk (bufferRadius r + 1) ⊆ joinContRegion R :=
    Metric.closedBall_subset_ball (by linarith)
  exact ⟨isCompact_Icc, fun a ha => regular_restrict hR (hv.2.2.1 a ha).1,
    fun a ha => (hv.2.2.1 a ha).2.1.trans he,
    hv.2.2.2.2.1.mono (prod_mono_right hsub)⟩

end SigmaModel.DelSampleJoin

