module

public import SigmaModel.Proofs.Obs.EnergyLower.Cut

/-! Folded root kernels, kept and discarded, for EnergyLower (L1262). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEnergyLower

open ObsTorus EnergyLowerAt

variable {Γ G : Type} [AddGroup Γ] [AddCommGroup G]

omit [AddCommGroup G] in
theorem edge_root_invariant (P : PeriodQuotient Γ Lattice G)
    (v : Γ → Lattice) (hv : ∀ γ x, P.shift γ x = v γ + x) (ε : EdgeCoef) :
    P.edges.Invariant P.edges (edgeKer ε) := by
  intro γ e f
  change ε (P.shift γ f.1 - P.shift γ e.1) e.2 f.2 = _
  simp [hv, edgeKer]

omit [AddCommGroup G] in
theorem edge_distance_invariant (P : PeriodQuotient Γ Lattice G)
    (v : Γ → Lattice) (hv : ∀ γ x, P.shift γ x = v γ + x) (γ : Γ)
    (e f : EdgeOf Lattice) :
    euclNorm ((P.edges.shift γ e).1 - (P.edges.shift γ f).1) =
      euclNorm (e.1 - f.1) := by
  change euclNorm (P.shift γ e.1 - P.shift γ f.1) = _
  simp [hv]

private theorem root_cut (P : PeriodQuotient Γ Lattice G) (T : Periods G)
    (hp : P.proj = T.proj) (v : Γ → Lattice)
    (hv : ∀ γ x, P.shift γ x = v γ + x)
    {K : EdgeOf Lattice → EdgeOf Lattice → ℝ} {ε : EdgeCoef}
    (hK : K = edgeKer ε) {c B s : ℝ} (hc : 0 ≤ c)
    (h : KernelLe (fun e f => euclNorm (e.1 - f.1)) c K B B) :
    CutBounds (fun e f : EdgeOf G => T.dist e.1 f.1) (P.edges.fold P.edges K)
      (P.edges.fold P.edges (restrictKernel (fun e f => euclNorm (e.1 - f.1) ≤ s) K))
      c B B s := by
  apply cut_bounds P.edges P.edges hc (fun _ _ => euclNorm_nonneg _)
  · intro e f
    change T.dist (P.proj e.1) (P.proj f.1) ≤ _
    rw [hp]
    exact dist_sub_le T _ _
  · rw [hK]
    exact edge_root_invariant P v hv ε
  · exact edge_distance_invariant P v hv
  · exact h

variable {G' : Type} [AddCommGroup G'] {g : StepGrid} (T : Periods G) (T' : Periods G')
    (hg : g.IsLawful) (hT : T.IsCoarse g T') {O : StepOps Lattice Lattice}

include hg hT in
theorem fine_root_cut {ε : EdgeCoef} {c B s : ℝ} (hK : O.root = edgeKer ε)
    (hc : 0 ≤ c) (h : O.IsBounded g c B) :
    CutBounds (fun e f : EdgeOf G => T.dist e.1 f.1) (O.fold T T').root
      ((O.trunc g s).fold T T').root c B B s :=
  root_cut (fineSites T T' hg hT) T rfl (fun γ => g.mat *ᵥ γ.val)
    (fun _ _ => rfl) hK hc h.root

include hg in
theorem coarse_root_cut {ε : EdgeCoef} {c B s : ℝ} (hK : O.root' = edgeKer ε)
    (hc : 0 ≤ c) (h : O.IsBounded g c B) :
    CutBounds (fun e f : EdgeOf G' => T'.dist e.1 f.1) (O.fold T T').root'
      ((O.trunc g s).fold T T').root' c B B (s / g.side) := by
  have hl : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have he : (O.trunc g s).root' =
      restrictKernel (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1) ≤ s / g.side)
        O.root' := by
    funext e f
    simp only [StepOps.trunc, restrictKernel, le_div_iff₀ hl, mul_comm (euclNorm _)]
  have hcut := root_cut (coarseSites T') T' rfl (fun γ => γ.val)
    (fun _ _ => rfl) hK hc (s := s / g.side) h.root'
  change CutBounds _ _ ((coarseSites T').edges.fold (coarseSites T').edges
    (O.trunc g s).root') _ _ _ _
  rw [he]
  exact hcut

end SigmaModel.ObsEnergyLower
