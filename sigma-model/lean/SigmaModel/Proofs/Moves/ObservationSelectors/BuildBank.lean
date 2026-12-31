module

public import SigmaModel.Proofs.Moves.ObservationSelectors.WeightRotation
public import SigmaModel.Proofs.Moves.ObservationSelectors.BankMatching
public import SigmaModel.Proofs.Moves.ObservationSelectors.GrowthScales

/-!
# One grid's bank of observation selectors
P2:L1686–1720, L1746–1754.

The two spin weights use a common radius bound. A noise rule is added for
each observation site, with the same constants in the shared mixture.
-/

public section

open Set MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors.SpinParameters

noncomputable section

variable {n : ℕ} {g : Grid} {P : SpinParameters} {d : Tests} {p : Bounds}
variable {U : Config g.X n → ℝ}
variable {Δ : Finset g.X → Config g.X n → Config g.X n → ℝ}
variable {hn : 3 ≤ n} {step ε E : ℝ} {r : ℕ}
variable (S : WeightSetup P d U Δ hn p step ε E r)

theorem readSize_le (P : SpinParameters) (hP : P.Valid) (d : Tests)
    (r Dsw : ℕ) (high : Bool) : P.readSize d r Dsw high ≤ r + P.extraRead d Dsw := by
  have := P.radius_le hP high
  unfold readSize extraRead
  omega

variable {M : MeanTransport n} {φ : ℝ → ℝ} {o : Sph n}

include S in
theorem spinRule_candidate (hφ : IsBump φ) (hB : 1 ≤ p.B)
    (hmean : ∀ q ∈ chart (n := n) (R := g.fine) d.τ, ∀ Y, 3 / 4 < ‖g.mean φ q Y‖)
    (high : Bool) (y : g.X)
    (hreg : (spinRule M φ o P d p step ε r Δ hn high y).SmoothMaps p.B ∧
      (spinRule M φ o P d p step ε r Δ hn high y).PathMaps p.B)
    {J : ℝ}
    (hjets : ∀ z : Sph n,
      let W := P.weightData d p.b step r p.Dsw Δ high y
      smoothBound (fun q : Config (g.X ⊕ g.Y) n => W.weight hn ε o (q ∘ Sum.inl) z) 9 J)
    (hJ : J ≤ p.B * p.b ^ p.B) :
    Candidate φ d U p (spinRule M φ o P d p step ε r Δ hn high y) := by
  let W := P.weightData d p.b step r p.Dsw Δ high y
  obtain ⟨C, agr, s, hΔ⟩ := S.inc
  have hA : W.supportSites ⊆ ball y P.k := Replace.Compare.ball_mono (P.radius_le S.valid high)
  have hR := rawSet_closed S o high y
  have hsmall : W.supportSites ⊆ W.readSet := by
    intro x hx
    exact W.buffer_subset (Compact.mem_nbhd.mpr ⟨x, hx, by simp [siteDist]⟩)
  let read : State g n × Sph n → Config g.X n × Sph n := fun a => (a.1.1, a.2)
  have hread : Continuous read := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hw := (W.measurable_weight hn S.eps_pos o hR).comp hread.measurable
  refine spin_isCandidate S.positive S.tau_lt hφ hmean S.strength hB
    (Finset.image_subset_image hsmall) (Finset.Subset.refl _) (guarded_spinRule S M φ o high y)
    hreg hw (fun a => W.weight_bounds hn S.eps_pos S.eps_le o hR a.1.1 a.2) ?_ ?_ ?_ ?_
  · intro s v hv z
    exact W.weight_congr hn ε o (fun x hx => hv x (Finset.mem_image_of_mem _ hx)) z
  · intro a q z
    exact W.weight_rot S.side S.range hΔ hA rfl (P.cutoff_eq_zero S.valid high y)
      S.eps_pos S.eps_le o hR a q.1 z
  · exact fun z => (hjets z).mono hJ
  · intro k
    obtain ⟨Jk, _, hJk⟩ := WeightData.exists_weight_jets hn k
    exact ⟨Jk * (1 + W.readSet.card) ^ k / ε ^ k,
      fun z => hJk g.fine W o hR ε S.eps_pos S.eps_le _ Sum.inl z⟩

variable (M φ o)

/-- The bank consists of the lifted spin candidates and the noise candidates. -/
@[expose] def buildBank (P : SpinParameters) (d : Tests) (p : Bounds)
    (step ε : ℝ) (r : ℕ) (Δ : Finset g.X → Config g.X n → Config g.X n → ℝ)
    (hn : 3 ≤ n) {U : Config g.X n → ℝ}
    (S : WeightSetup P d U Δ hn p step ε E r) (hd : d.Valid)
    (hTsmall : (8 * d.T) ^ (1 / Compact.p) < d.τ / 32)
    (N : g.Y → MoveRule g.X g.Y g.Y g.index id n) {m : ℝ}
    (hm : m ≤ P.directionMass)
    (hSpin : ∀ high y, Candidate φ d U p (spinRule M φ o P d p step ε r Δ hn high y))
    (hNoise : ∀ Y, Candidate φ d U p (N Y))
    (hMov : ∀ Y, (N Y).moving ⊆ {Y}) (hRead : ∀ Y, (N Y).patch ⊆ {Y})
    (hMass : ∀ q ∈ g.running φ d, ∀ Y,
      2 * d.δ ≤ g.noiseChord φ q.1 q.2 Y → m ≤ (N Y).mass q) :
    GridBank g n φ d U p (r + P.extraRead d p.Dsw) m where
  spin := spinRule M φ o P d p step ε r Δ hn
  noise := N
  spin_candidate := hSpin
  noise_candidate := hNoise
  spin_mov := fun high y => Finset.image_subset_image (Replace.Compare.ball_mono
    ((P.radius_le S.valid high).trans S.k_le))
  spin_read := fun high y => Finset.image_subset_image (Replace.Compare.ball_mono
    (P.readSize_le S.valid d r p.Dsw high))
  noise_mov := hMov
  noise_read := hRead
  ordinary_mass q hq e he hsw := hm.trans <|
    spinRule_mass S M φ o false e.1 (fun f => (chord_le_of_ecut hd hq.1 f).trans hTsmall.le)
      (fun h => Bool.noConfusion h) (fun _ => hsw) (S.tests.ordinary q.1 hq.1 e he)
  high_mass q hq x hx := by
    obtain ⟨y, hy, hs, hmS⟩ := S.tests.high q.1 hq.1 x hx
    refine ⟨y, Replace.Compare.ball_mono S.k_le hy, hm.trans ?_⟩
    exact spinRule_mass S M φ o true y (fun f => (chord_le_of_ecut hd hq.1 f).trans hTsmall.le)
      (fun _ => hs) (fun h => Bool.noConfusion h) hmS
  noise_mass := hMass

end
end SigmaModel.CompactObservationSelectors.SpinParameters
