module

public import SigmaModel.Proofs.Step.FormalContraction.DiagonalOutput
public import SigmaModel.Proofs.Step.FormalContraction.KernelBounds
public import SigmaModel.Proofs.Step.PolynomialSums.PolynomialSums

/-!
# Diagonal data from the regular-step hypotheses
L1949–L1953, L1962 and L1970. The analytic summability inputs and affine
prediction are gathered for the diagonal comparison.
-/

public section

namespace SigmaModel.FormalContraction

open Classical

theorem adapted_diagonal_data (hExact : FormalExact.Stmt) (hBounds : FormalBounds.Stmt)
    (𝒞 : StepClass) (g : StepGrid) (sym : Finset (Bool × Bool × Bool))
    (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
    (ε ε' : EdgeCoef) (hO : O.IsAdapted 𝒞 g sym κ C ε ε') (n : ℕ)
    (σ : ℕ × ℕ → ℝ) (K N c B : ℝ) (hσ : ∀ p, 0 < σ p) (hK : 0 ≤ K)
    (hc : 0 < c) (hSmall : O.SmallOn g Periods.plane Periods.plane c B)
    (hRows : ∀ p, PredictionRows g O.pred (σ p) K)
    (hMass : ∀ x, HasSum (O.pred x) 1)
    (hAffine : ∀ x μ, HasSum (fun Y => O.pred x Y * g.centre Y μ) (x μ))
    (a a' : PolyCoef) (ha : InBox σ (fun _ => N) a) (ha' : InBox σ (fun _ => N) a') :
    DiagonalData ⟨n,g,Periods.plane,Periods.plane,O,𝒞.c₀,sym,a⟩ a' σ K N := by
  let I : FormalInput Lattice Lattice := ⟨n,g,Periods.plane,Periods.plane,O,𝒞.c₀,sym,a⟩
  let J : FormalInput Lattice Lattice := {I with poly := a'}
  let B' := max B N
  have hg := hO.regular.grid.lawful
  have hOs := smallOn_bound_mono hSmall (le_max_left B N)
  have hBa : InBox σ (fun _ => B') a := fun p hp => bound_mono (ha p hp) (le_max_right _ _)
  have hBa' : InBox σ (fun _ => B') a' := fun p hp => bound_mono (ha' p hp) (le_max_right _ _)
  have hi : formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane = I := by
    simp [formalInput,StepOps.fold_plane,I]
  have hsym := hO.symm.imp id And.left
  have hs : sym.Nonempty := Finset.card_pos.mp (by exact_mod_cast sym_card_pos hsym)
  have hspin := adapted_spin_jet hExact 𝒞 g O sym κ C ε ε' hO n a hMass c B' hc hOs
  rw [hi] at hspin
  have hSumI := FormalPolynomialSums.proof Lattice Lattice I c B' σ hc hσ hg
    (plane_coarse g) hOs hBa
  have hSumJ := FormalPolynomialSums.proof Lattice Lattice J c B' σ hc hσ hg
    (plane_coarse g) hOs hBa'
  obtain ⟨ρ,Kb,hρ,_,hbound⟩ := hBounds n g.side 𝒞.c₀ c B' σ hc hσ
  obtain ⟨hMeanI,hOriginI,_⟩ := hbound g sym hg rfl hs Lattice Lattice
    Periods.plane Periods.plane (plane_coarse g) O a hOs hBa
  obtain ⟨hMeanJ,hOriginJ,_⟩ := hbound g sym hg rfl hs Lattice Lattice
    Periods.plane Periods.plane (plane_coarse g) O a' hOs hBa'
  have hAff {F : Gram Lattice Lattice}
      (hF : F.NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) Kb) :
      Summable fun r : Fin 1 → Site 0 0 × Site 0 0 =>
        |coefFamily 1 F r * dispInner (r 0).1 (r 0).2| :=
    affine_abs_summable (div_nonneg hρ.le (by norm_num))
      (family_of_anchor_norm hρ (div_nonneg hρ.le (by norm_num)) le_rfl hF)
  exact ⟨rfl,rfl,hsym,hg,hσ,hK,hRows,hMass,hAffine,ha,ha',hspin.1,hspin.2,
    hSumI,hSumJ,hMeanI,hMeanJ,hAff (hOriginI 0).2.2.1,hAff (hOriginI 0).2.2.2.1,
    hAff (hOriginJ 0).2.2.1,hAff (hOriginJ 0).2.2.2.1⟩

end SigmaModel.FormalContraction
