module

public import SigmaModel.Proofs.Step.Taylor.Matching
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Exact algebraic data of a regular step used by ModelTaylor (L1937, L2081). -/

public section

namespace SigmaModel.ModelTaylorAux

/-- The matching identities and geometric consistency needed for a single model Taylor step. -/
structure ExactData (n : ℕ) (X : StepData) : Prop where
  sym : X.sym = Finset.univ ∨ X.sym = turnCodes
  sym_nonempty : X.sym.Nonempty
  c₀_nonneg : 0 ≤ X.S.c₀
  c₀_le : X.S.c₀ ≤ 1
  root : ∀ e f : EdgeOf Lattice, X.O.root' e f =
    X.S.edge (X.lvl + 1) (toPlane (f.1 - e.1)) e.2 f.2
  match₂ :
    let I := X.formalIn n
    let R := X.formalOut n
    I.second 0 = MvPowerSeries.C R.d₂ + R.α • I.energyCoef 2 +
      polySeries X.sym (R.poly 1 1) + polySeries X.sym (R.poly 1 2)
  match₄ :
    let I := X.formalIn n
    let R := X.formalOut n
    I.fourth 0 = MvPowerSeries.C R.d₄ + R.ζ • I.energyCoef 2 + R.α • I.energyCoef 4 +
      polySeries X.sym (R.poly 2 1) + polySeries X.sym (R.poly 2 2) +
      R.α • polySeries X.sym (R.poly 1 2) + polySeries X.sym (R.poly 2 3)
  translate : ∀ Y,
    Gram.IsMoved (· + Y) ((X.formalIn n).second 0) ((X.formalIn n).second Y) ∧
      Gram.IsMoved (· + Y) ((X.formalIn n).fourth 0) ((X.formalIn n).fourth Y)
  energy_sym : ∀ γ ∈ X.sym, ∀ j, Gram.IsMoved (symMap γ)
    ((X.formalIn n).energyCoef j) ((X.formalIn n).energyCoef j)

open LowKernelEstimates in
theorem exactData_regular {X : StepData} {Cl : StepClass} {n L : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ} {k : ℕ}
    (h : X.IsRegular Cl n L σ a W Kc P H k) (hCl : Cl.IsValid) : ExactData n X := by
  obtain ⟨hm₂, hm₄, ht⟩ := matching_at_regular h hCl
  obtain ⟨ε, κ, C, hgeom, hO, _⟩ := h.kernels
  have hc : X.S.c₀ = Cl.c₀ := by rw [hgeom]; rfl
  have hr (e f : EdgeOf Lattice) : X.O.root' e f =
      X.S.edge (X.lvl + 1) (toPlane (f.1 - e.1)) e.2 f.2 := by
    rw [hO.step.2.2.2.2, hgeom]
    simp [edgeKer, StepGeometry.ofRoots, LocSiteSums.toLattice_toPlane]
  obtain ⟨κ', C', ε₀, ε₁, hc₀, hAdapt⟩ := adapted_of_regular h hCl
  have hSym := (FormalSymmetry.proof Cl X.g X.O X.sym κ' C' ε₀ ε₁ hAdapt n X.poly
    (positiveRates σ) a (positiveRates_pos σ) (coef_inBox h.coef)).2
  rw [← hc₀] at hSym
  have hne : X.sym.Nonempty := by rcases h.sym with hs | hs <;> rw [hs] <;> decide
  refine ⟨h.sym, hne, by rw [hc]; linarith [hCl.d_pos, hCl.d_lt],
    (by rw [hc]; exact hCl.c₀_lt.le), hr, hm₂, hm₄, ht, ?_⟩
  intro γ hγ j
  exact (hSym γ hγ).2.2 j

/-- Exact data has no dependence on the cutoffs or the noise scale. -/
theorem exactData_uniform (n : ℕ) (Cl : StepClass) (hCl : Cl.IsValid) :
    Uniformly n Cl (fun _ _ X => ExactData n X) := by
  refine ⟨0, 1, 1, fun L hL σ a => ⟨1, le_rfl, fun W hW =>
    ⟨1, le_rfl, fun Kc hKc => ⟨1, le_rfl, fun P hP =>
      ⟨0, fun H hH k hk X hX => exactData_regular hX hCl⟩⟩⟩⟩⟩

end SigmaModel.ModelTaylorAux
