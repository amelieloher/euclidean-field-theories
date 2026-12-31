module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Candidate
public import SigmaModel.Proofs.Moves.ObservationSelectors.MeanMatch

/-!
# Transport of the marked spin maps for CompactObservationSelectors
P2:L1710–1714, L1769.

Fine paths and both mean arguments agree on a lift of matched blocks. The spherical mark
is unchanged under the spatial correspondence.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture
open SigmaModel.MovesInitialSelectors

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {n : ℕ} {M : MeanTransport n} {φ : ℝ → ℝ} {hn : 3 ≤ n}
variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
variable {m : Match A A' s} (P : RulePatchMap g.index id g'.index id m)

theorem observedFlow_on_match (hg : g.Legal) (hg' : g'.Legal) (hφ : IsBump φ)
    (hP : P.GridOffsets) {η : g.X → ℝ} {η' : g'.X → ℝ}
    (hη : ∀ x, η x.val = η' (P.fine x).val)
    (z : Sph n) (t : ℝ) {r : State g n} {r' : State g' n} (hr : P.agree r r') :
    P.agree (observedFlow M φ hn η z t r) (observedFlow M φ hn η' z t r') := by
  have hFine (x : {x : g.X // g.index x ∈ neighbourhood A s}) :
      fineFlow hn η z t r.1 x.val = fineFlow hn η' z t r'.1 (P.fine x).val := by
    rw [fineFlow_apply, fineFlow_apply, hη x, hr.1 x]
  refine ⟨hFine, fun Y => ?_⟩
  simp only [observedFlow, MeanTransport.lift_apply, MeanTransport.carry_apply]
  have hY : (P.observation Y).val = (m.equiv Y).val := P.obs_block Y
  rw [hr.2 Y]
  have hmean := mean_on_match P hφ hg hg' hP hr.1 Y
  have hmean' := mean_on_match P hφ hg hg' hP hFine Y
  rw [hY, hmean, hmean']

theorem flowCandidate_marksAgree (hg : g.Legal) (hg' : g'.Legal) (hφ : IsBump φ)
    (hP : P.GridOffsets) {η : g.X → ℝ} {η' : g'.X → ℝ}
    (hη : ∀ x, η x.val = η' (P.fine x).val) (t₀ : ℝ)
    (w : State g n × Sph n → ℝ) (w' : State g' n × Sph n → ℝ)
    (hw : ∀ r r', P.agree r r' → ∀ z, w (r, z) = w' (r', z))
    (centre : g.Y) (centre' : g'.Y) (moving patch : Finset g.Y) (moving' patch' : Finset g'.Y) :
    MarksAgree P (flowCandidate M φ hn η t₀ w centre moving patch)
      (flowCandidate M φ hn η' t₀ w' centre' moving' patch') true := by
  refine ⟨Homeomorph.refl (Sph n), MeasurePreserving.id _, fun _ => rfl,
    fun r r' h (z : Sph n) => ?_⟩
  refine ⟨hw r r' h z, ?_, ?_, ?_⟩
  · exact observedFlow_on_match P hg hg' hφ hP hη z t₀ h
  · change P.agree ((flowCandidate M φ hn η t₀ w centre moving patch).map z |>.symm <| r)
      ((flowCandidate M φ hn η' t₀ w' centre' moving' patch').map z |>.symm <| r')
    rw [flowCandidate_inv (w := w) (centre := centre) (moving := moving) (patch := patch) z,
      flowCandidate_inv (w := w') (centre := centre') (moving := moving') (patch := patch') z]
    exact observedFlow_on_match P hg hg' hφ hP hη z (-t₀) h
  · intro _ t _ _
    exact observedFlow_on_match P hg hg' hφ hP hη z (t₀ * t) h

/-- Mean transport commutes with a spatial permutation that carries the averaging weights. -/
theorem observedFlow_conj {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X}
    (hQ : ∀ Y x, g.Q φ (σ Y) (f x) = g.Q φ Y x)
    {η η' : g.X → ℝ} (hη : ∀ x, η' (f x) = η x) (z : Sph n) (t : ℝ) (r : State g n) :
    observedFlow M φ hn η' z t (r.1 ∘ f.symm, r.2 ∘ σ.symm) =
      let q := observedFlow M φ hn η z t r
      (q.1 ∘ f.symm, q.2 ∘ σ.symm) := by
  have hfg (q : Config g.X n) :
      fineFlow hn η' z t (q ∘ f.symm) = fineFlow hn η z t q ∘ f.symm := by
    funext x
    obtain ⟨x, rfl⟩ := f.surjective x
    simp [fineFlow_apply, hη]
  have hm (q : Config g.X n) (Y : g.Y) :
      g.mean φ (q ∘ f.symm) (σ Y) = g.mean φ q Y := by
    unfold Grid.mean
    refine (Fintype.sum_equiv f.symm _ _ fun x => ?_)
    obtain ⟨x, rfl⟩ := f.surjective x
    simp [hQ]
  simp only [observedFlow, MeanTransport.lift_apply, hfg]
  refine Prod.ext rfl (funext fun Y => ?_)
  obtain ⟨Y, rfl⟩ := σ.surjective Y
  simp only [MeanTransport.carry_apply, Function.comp_apply, Equiv.symm_apply_apply, hm]

end
end SigmaModel.CompactObservationSelectors
