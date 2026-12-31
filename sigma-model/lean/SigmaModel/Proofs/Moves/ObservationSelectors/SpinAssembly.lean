module

public import SigmaModel.Proofs.Moves.ObservationSelectors.FlowDescent
public import SigmaModel.Proofs.Moves.ObservationSelectors.FlowRuleRegular

/-!
# Assembly of one lifted spin candidate
P2:L1594–1598, L1640–1649, L1686–1714.

The smoothed spin weight enters the same rule used for the endpoint and the
fractional-time maps. The observation transport preserves the noise chords.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {g : Grid} {n : ℕ} {M : MeanTransport n} {φ : ℝ → ℝ} {hn : 3 ≤ n}
variable {η : g.X → ℝ} {t₀ : ℝ} {w : State g n × Sph n → ℝ}
variable {centre : g.Y} {moving patch : Finset g.Y}
variable {d : Tests} {U : Config g.X n → ℝ} {p : Bounds} {y : g.X} {r : ℕ}

local notation "rule" => flowCandidate M φ hn η t₀ w centre moving patch

theorem pathMaps_flowCandidate_mono {B B' : ℝ} (h : B ≤ B') (hr : (rule).PathMaps B) :
    (rule).PathMaps B' := by
  refine ⟨hr.1, ?_, hr.2.2.1, ?_⟩
  · intro z t ht ht'
    obtain ⟨f, a, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hr.2.1 z t ht ht'
    exact ⟨f, a, h₁, h₂, h₃, h₄, h₅, fun s => (h₆ s).trans h⟩
  · intro z s t u ht ht' hu hu' x
    exact (hr.2.2.2 z s t u ht ht' hu hu' x).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

/-- A guarded, smooth local weight supplies all the properties of a spin candidate. -/
theorem spin_isCandidate (hτ : 0 < d.τ) (hτ₁ : d.τ < 1) (hφ : IsBump φ)
    (hmean : ∀ q ∈ chart (n := n) (R := g.fine) d.τ, ∀ Y, 3 / 4 < ‖g.mean φ q Y‖)
    (hb : 1 ≤ p.b) (hB : 1 ≤ p.B) (hm : moving ⊆ patch)
    (hmv : (ball y r).image g.index ⊆ moving)
    (H : GuardedFlow (M := M) (φ := φ) (hn := hn) (η := η) (t₀ := t₀) (w := w)
      (centre := centre) (moving := moving) (patch := patch) d U y r p)
    (hreg : (rule).SmoothMaps p.B ∧ (rule).PathMaps p.B)
    (hw : Measurable w) (h01 : ∀ a, 0 ≤ w a ∧ w a ≤ 1)
    (hlocal : ∀ (s s' : State g n), (∀ x, g.index x ∈ patch → s.1 x = s'.1 x) →
      ∀ z, w (s, z) = w (s', z))
    (hrot : ∀ (o : Amb n ≃ₗᵢ[ℝ] Amb n) (s : State g n) (z : Sph n),
      w ((rotConfig o s.1, rotConfig o s.2), rotSpin o z) = w (s, z))
    (h9 : ∀ z : Sph n, smoothBound (fun q : Config (g.X ⊕ g.Y) n => w (splitState q, z)) 9
      (p.B * p.b ^ p.B))
    (hall : ∀ k, ∃ D : ℝ, ∀ z : Sph n,
      smoothBound (fun q : Config (g.X ⊕ g.Y) n => w (splitState q, z)) k D) :
    Candidate φ d U p (rule) := by
  obtain ⟨hd, hc, hp, hs, hf⟩ := flowCandidate_certificates hτ hτ₁ hφ hmean H
  refine ⟨isSelector_flowCandidate hw (fun a => (h01 a).1), ?_, blockMaps_flowCandidate,
    rotationEquivariant_flowCandidate hrot, hreg.1, ?_, hd, hc, hreg.2, hp, hs, hf, ?_⟩
  · refine local_flowCandidate hm (fun x hx => H.cutoff x ?_) (fun s s' h _ => hlocal s s' h)
    exact fun h => hx (hmv (Finset.mem_image_of_mem _ h))
  · refine ⟨?_, fun s z => (h01 (s, z)).2.trans hB, h9, hall⟩
    exact smoothBound_const 1 _ 9 (by
      rw [abs_one]
      exact one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow hb (by linarith)))
  · exact fun _ h => MoveKind.noConfusion h

end
end SigmaModel.CompactObservationSelectors
