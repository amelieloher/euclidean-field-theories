module

public import SigmaModel.Proofs.Moves.ObservationSelectors.ComputedAgreement
public import SigmaModel.Proofs.Moves.ObservationSelectors.BuildBank
public import SigmaModel.Proofs.Compact.LocalCentres.RegularGrid

/-!
# Reference-grid symmetries of the lifted spin candidates
P2:L1769.

Each generator carries the computed tests and the block means.
The fine reflection is a torus reflection followed by a translation.
-/

public section

open SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors.SpinParameters

noncomputable section

variable {n : ℕ} {g : Grid} {P : SpinParameters} {d : Tests} {p : Bounds}
variable {U : Config g.X n → ℝ} {Δ : Finset g.X → Config g.X n → Config g.X n → ℝ}
variable {hn : 3 ≤ n} {ε step E : ℝ} {r : ℕ}
variable (S : WeightSetup P d U Δ hn p step ε E r)
variable {M : MeanTransport n} {φ : ℝ → ℝ} {o : Sph n}

open CompactLocalCentres in
private theorem means_symmetry (hg : g.Legal) (hr : g.remainder = 0) (hφ : IsBump φ)
    {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X} (h : g.Symmetry σ f) (Y : g.Y) (x : g.X) :
    g.Q φ (σ Y) (f x) = g.Q φ Y x := by
  rcases h with ⟨a, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have h := congrFun (congrFun (regular_Q_translate g φ hg hr a) Y) x
    change g.Q φ (Y + a)
        (x + (((g.L * a.1.val : ℕ) : ZMod g.fine), ((g.L * a.2.val : ℕ) : ZMod g.fine))) =
      g.Q φ Y x at h
    rw [h₁, h₂]
    simpa only [Nat.cast_mul] using h
  · have h := congrFun (congrFun (regular_Q_reflect g φ hφ hg hr) Y) x
    change g.Q φ (-Y.1, Y.2) ((g.L : ZMod g.fine) - 1 - x.1, x.2) = g.Q φ Y x at h
    rwa [h₁, h₂]
  · have h := congrFun (congrFun (regular_Q_swap g φ) Y) x
    change g.Q φ (Y.2, Y.1) (x.2, x.1) = g.Q φ Y x at h
    rwa [h₁, h₂]

private theorem fineGrid_dist {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X} (h : g.Symmetry σ f)
    (x y : g.X) : siteMaxDist (f x) (f y) = siteMaxDist x y := by
  rcases h with ⟨a, _, h₁⟩ | ⟨_, h₁⟩ | ⟨_, h₁⟩
  · simp [h₁, siteMaxDist]
  · unfold siteMaxDist
    rw [h₁, h₁]
    simp only
    rw [show (g.L : ZMod g.fine) - 1 - x.1 - (g.L - 1 - y.1) = -(x.1 - y.1) by ring,
      ZMod.natAbs_valMinAbs_neg]
  · simpa only [h₁, siteMaxDist] using max_comm
      (x.2 - y.2).valMinAbs.natAbs (x.1 - y.1).valMinAbs.natAbs

include S in
private theorem weight_conj_torus
    (hI : ∀ (f : g.X ≃ g.X), TorusSymmetry f → ∀ (A : Finset g.X) (y : g.X),
      A ⊆ ball y P.k → ∀ z ∈ IncrementPairs (n := n) d.τ A r,
      Δ (A.map f.toEmbedding) (z.1 ∘ f.symm) (z.2 ∘ f.symm) = Δ A z.1 z.2)
    {f : g.X ≃ g.X} (hf : TorusSymmetry f) (high : Bool) (y : g.X)
    (q : Config g.X n) (z : Sph n) :
    ((P.weightData d p.b step r p.Dsw Δ high (f y)).weight hn ε o (q ∘ f.symm) z) =
      (P.weightData d p.b step r p.Dsw Δ high y).weight hn ε o q z := by
  obtain ⟨C, agr, s, hlocal⟩ := S.inc
  let T := WindowIso.of_equiv f y (P.readSize d r p.Dsw high) (torusSymmetry_siteDist hf)
    (fun x => torusSymmetry_siteMaxDist hf x y)
  symm
  refine weight_on_window T S.side S.side
    (computedAgree_of_symmetry hf S.valid S.positive S.small_time S.side S.range
      hlocal (hI f hf))
    S.eps_pos S.eps_le o (rawSet_closed S o high y) ?_ z
  intro x
  change q x.val = q (f.symm (f x.val))
  rw [f.symm_apply_apply]

include S in
theorem spinRule_marksConj
    (hG : g.Legal) (h0 : g.remainder = 0) (hφ : IsBump φ)
    {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X} (h : g.Symmetry σ f)
    (hI : ∀ (f : g.X ≃ g.X), TorusSymmetry f → ∀ (A : Finset g.X) (y : g.X),
      A ⊆ ball y P.k → ∀ z ∈ IncrementPairs (n := n) d.τ A r,
      Δ (A.map f.toEmbedding) (z.1 ∘ f.symm) (z.2 ∘ f.symm) = Δ A z.1 z.2)
    (high : Bool) (y : g.X) :
    MarksConj (fun q => (q.1 ∘ f.symm, q.2 ∘ σ.symm)) true
      (spinRule M φ o P d p step ε r Δ hn high y)
      (spinRule M φ o P d p step ε r Δ hn high (f y)) := by
  have hη (x : g.X) : P.cutoff high (f y) (f x) = P.cutoff high y x := by
    rcases high with _ | _
    · change logMoveCutoff _ _ _ = logMoveCutoff _ _ _
      rw [logMoveCutoff, logMoveCutoff, fineGrid_dist h]
    · change massMoveCutoff _ _ _ = massMoveCutoff _ _ _
      rw [massMoveCutoff, massMoveCutoff, fineGrid_dist h]
  refine flowCandidate_marksConj (means_symmetry hG h0 hφ h) hη (P.time high)
    (fun a => (P.weightData d p.b step r p.Dsw Δ high y).weight hn ε o a.1.1 a.2)
    (fun a => (P.weightData d p.b step r p.Dsw Δ high (f y)).weight hn ε o a.1.1 a.2)
    ?_ _ _ _ _ _ _
  intro q z
  rcases h with ⟨a, _, h₂⟩ | ⟨_, h₂⟩ | ⟨_, h₂⟩
  · exact weight_conj_torus S hI (Or.inl ⟨_, h₂⟩) high y q.1 z
  · let j : g.X ≃ g.X := Equiv.prodCongr (Equiv.neg _) (Equiv.refl _)
    let k : g.X ≃ g.X := Equiv.addRight (((g.L : ZMod g.fine) - 1), 0)
    have hj : TorusSymmetry j := Or.inr (Or.inl fun _ => rfl)
    have hk : TorusSymmetry k := Or.inl ⟨_, fun _ => rfl⟩
    have hf : f = j.trans k := by
      ext x
      · simp [h₂, j, k]
        ring
      · simp [h₂, j, k]
    change (P.weightData d p.b step r p.Dsw Δ high (f y)).weight hn ε o (q.1 ∘ f.symm) z =
      (P.weightData d p.b step r p.Dsw Δ high y).weight hn ε o q.1 z
    rw [hf]
    calc
      _ = (P.weightData d p.b step r p.Dsw Δ high (j y)).weight hn ε o (q.1 ∘ j.symm) z :=
        weight_conj_torus S hI hk high (j y) (q.1 ∘ j.symm) z
      _ = _ := weight_conj_torus S hI hj high y q.1 z
  · exact weight_conj_torus S hI (Or.inr (Or.inr h₂)) high y q.1 z

end
end SigmaModel.CompactObservationSelectors.SpinParameters
