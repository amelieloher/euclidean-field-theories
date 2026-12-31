module

public import SigmaModel.Proofs.Drift.TorusMatch.KineticJets
public import SigmaModel.Proofs.Drift.TorusMatch.DiagonalPolynomial
public import SigmaModel.Proofs.Drift.TorusMatch.TensorCalculus
import all SigmaModel.Proofs.Drift.FiniteJoint.EnergyJets
import all SigmaModel.Proofs.Drift.TorusIntegrals.Energy

/-!
# Homogeneous kinetic coefficients in the common chart, L2221–2224
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical DriftFiniteJoint DriftTorus DriftWard FormalBoundsEstimates

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y] {d : ℕ}

noncomputable def formalEnergyCoeff (I : FormalInput X Y) (m : ℕ)
    (v : Y → Amb d) : ℝ :=
  ∑ y, driftEvalFormalOuter (PowerSeries.coeff m (I.energyAt y)) v

noncomputable def formalSecondCoeff (I : FormalInput X Y) (v : Y → Amb d) : ℝ :=
  ∑ y, driftEvalFormalOuter (I.second y) v

noncomputable def formalFourthCoeff (I : FormalInput X Y) (v : Y → Amb d) : ℝ :=
  ∑ y, driftEvalFormalOuter (I.fourth y) v

variable {L s : ℕ} [NeZero L] [NeZero s]

private theorem zero_coef_bound : CoefBound (0 : PolyCoef) (fun _ _ => 1) 0 := by
  intro p hp
  constructor
  · norm_num
  · intro S
    simp

private theorem radial_energy_zero (κ : Lattice → ℝ) (v : Site s s → Amb d) :
    radialEnergy (Periods.square s s) κ 0 v 0 =
      fun t => kineticGram (foldKernel (Periods.square s s).lift
        (Periods.square s s).proj (convKer κ)) (scaledGram v t) := by
  funext t
  simp [radialEnergy,anchorPoly]

theorem kinetic_diagonal_eq {𝒞 : StepClass} {𝒯 : FormalTower}
    {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}
    (hreg : 𝒯.IsRegular 𝒞 κ C ε) (i : ℕ) (k : Fin 3) :
    let P := Periods.square s s
    let I := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) P
    let f (v : Site s s → Amb d) := driftFormalEnergy P Finset.univ (κ (i+1))
      0 (fun x => driftChartSpin (v x)) 0
    (formalEnergyCoeff I (2*k.val+2) : (Site s s → Amb d) → ℝ) =
      diagonalTerm (iteratedFDeriv ℝ (2*k.val+2) f 0) := by
  intro P I f
  have hκ : IsForm 𝒞.F (κ (i+1)) :=
    hreg.tower.next i ▸ (hreg.adapted i).regular.form'
  funext v
  have he := radialEnergy_coeff hκ zero_coef_bound v 0 k
  dsimp only at he
  rw [derivative_diag,radial_energy_zero] at he
  have hk := kinetic_coeff_match (L := L) hreg i v k
  exact hk.trans he.symm

end SigmaModel.DriftTorusMatch
