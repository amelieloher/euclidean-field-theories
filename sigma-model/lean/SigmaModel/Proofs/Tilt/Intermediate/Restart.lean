module

public import SigmaModel.Proofs.Tilt.Intermediate.Transfer
public import SigmaModel.Proofs.Tilt.Intermediate.Numbers
public import SigmaModel.Proofs.Tilt.DescentRecurrence.Proof
public import SigmaModel.Proofs.Tilt.PathSumAssembly.Average

/-!
# Restart at the end of the projected coupling (P2:L5661–5667)
The initial marginal and all endpoint costs survive projection and lifting.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltIntermediate

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true} {G : Finset (Anchor s)}

open TiltPathExpand (mem_steps)

/-- Apply the linear descent to the given projected coupling and return full runs. -/
theorem restart_bound (hr : r.Valid) (hE : E.Valid r)
    {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ}
    {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    {k lo hi : Fin (s.J+1)} (hk : k ≤ lo) (hlo : lo ≤ hi)
    {T : Measure (Cal.Run s true)} [IsProbabilityMeasure T] (hT : T ≪ E.P)
    (hG : 0 < G.card) {A : Finset (Site 0 0)} {H M : ℝ} {N : ℕ}
    (hN : ∀ d, lo ≤ d → d ≤ hi → pathRadius s.L 0 0 (offsetRadius A)
      (Cal.depth hi) (Cal.depth d) ≤ N)
    (hg : RunGainBounds r H M N E k hi T G)
    (F : Fin s.J → ℝ≥0∞) (B : ℝ≥0∞)
    (hf : ∀ (Q : G → Measure (DescentSample D)) [∀ x, IsProbabilityMeasure (Q x)],
      DescentLaws (r := r) E k lo hi T Q →
      ∀ l ∈ stepsIn s lo hi, ∀ a : Site 0 0,
        (∑ x : G, Q x (touchesFailure D l (placeAt l.succ x.val a))) / (G.card : ℝ≥0∞) ≤ F l)
    (π₀ : G → Measure (Cal.Run s true × Cal.Run s true))
    (hπ₀ : ∀ x, Bg.IsCoupling (E.Uk k T) E.P (π₀ x))
    (hb : ∀ a ∈ offsetBox N,
      (∑ x : G, ∫⁻ z, ENNReal.ofReal (dist (z.1.v lo (placeAt lo x.val a))
        (z.2.v lo (placeAt lo x.val a)))^(2:ℝ) ∂π₀ x) / (G.card : ℝ≥0∞) ≤ B^2) :
    ∃ π : G → Measure (Cal.Run s true × Cal.Run s true),
      (∀ x, Bg.IsCoupling (E.Uk k T) E.P (π x)) ∧ ∀ a ∈ A,
        (∑ x : G, ∫⁻ z, edist (z.1.v hi (placeAt hi x.val a))
          (z.2.v hi (placeAt hi x.val a)) ∂π x) / (G.card : ℝ≥0∞) ≤
          gainScale H M lo * B +
            ∑ l ∈ stepsIn s lo hi, gainScale H M l.succ * (2*(F l)^(1/2 : ℝ)) := by
  have hUk : IsProbabilityMeasure (E.Uk k T) :=
    (CalTiltProjection.proof r s hs D E hE T inferInstance hT k).2.1
  obtain ⟨Q, hQ⟩ := descent_of_coupling hr hE k lo hi hlo T κ (fun l => (hκ l).1) π₀ hπ₀
  have hQp (x : G) : IsProbabilityMeasure (Q x) := (hQ x).1
  have hπ := fun x => coupling_fields lo (hπ₀ x)
  obtain ⟨law⟩ := exists_descentLaws hr hE hκ k lo hi hk hlo T hT _ Q hπ hQ
  have hm (x : G) :=
    (TiltDescentMarginal.proof_of TiltRecordedReference.proof TiltDescentRuns.proof
      CalTiltProjection.proof) r hr s hs D E hE C P Cs κ hκ k lo hi hk hlo T hT _ (hπ x) _
      (hQ x)
  obtain ⟨π, hπ, hcost⟩ := lift_descent hE hi Q hm
  refine ⟨π, hπ, fun a ha => ?_⟩
  rw [hcost]
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hG
  have hGn : Nonempty G := ⟨⟨x₀, hx₀⟩⟩
  have hrec (x : G) := TiltDescentRecurrence.proof r hr s hs D E hE C P Cs κ hκ
    k lo hi hk hlo T hT _ (coupling_fields lo (hπ₀ x)) (Q x) (hQ x)
  have hL : 10 ≤ s.L := hE.1.2.1.symm ▸ hr.2.1
  refine chord_bound_of_moments hE.1 hL hr.2.2.2.1 Q x₀ rfl hlo (gainScale H M) F B hrec
    (descent_gain_bounds hE hk hT law hg hN) (fun l hl a _ => hf Q law l hl a) ?_
    a (PathSumAsm.mem_offsetRadius A ha)
  intro a ha
  rw [chord_secondMoment_of_coupling lo hi π₀ Q hQ a]
  exact hb a (PathSumAsm.offsetBox_mono (hN lo le_rfl hlo) ha)

end SigmaModel.TiltIntermediate
