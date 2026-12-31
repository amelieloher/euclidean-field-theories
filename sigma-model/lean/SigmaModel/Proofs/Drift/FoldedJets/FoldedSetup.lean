module

public import SigmaModel.Proofs.Drift.FoldedJets.ConditionalData
public import SigmaModel.Proofs.Drift.FoldedJets.ParentSampleJets
public import SigmaModel.Proofs.Drift.FoldedJets.CommonCoefficients

/-!
# Data carried by the fixed-side conditional coefficient comparison,
L2219–2236 and L2296–2302.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

noncomputable section

structure FoldedSetup (s d : ℕ) [NeZero s] (Y : Type) [Fintype Y]
    [AddCommGroup Y] [DecidableEq Y] where
  I : FormalInput (Site s s) Y
  κ : Lattice → ℝ
  F : FormClass
  form : IsForm F κ
  exactData : ExactInputData I κ
  fine : I.fine = Periods.square s s
  sym : I.sym = Finset.univ
  σ : ℕ → ℕ → ℝ
  K : ℝ
  polyBound : CoefBound I.poly σ K
  T : DriftSeries d Lattice
  h : ℝ
  rate : 0 < h
  localJet : IsDriftJetLocal h T
  energyJet : IsDriftEnergyJet I.sym κ I.poly T
  dimension : 0 < d
  side : 3 ≤ s
  hn : I.n = d+1
  orders : ∀ y j, j < 4 → PowerSeries.coeff j (I.exponentAt y) = 0

namespace FoldedSetup

variable {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y] [AddCommGroup Y]
    [DecidableEq Y] (D : FoldedSetup s d Y)

def data := conditionalData D.I D.form D.exactData D.fine D.sym D.polyBound D.rate
  D.localJet D.energyJet D.dimension D.side

def noiseLegs (v : Y → Amb d) (z : Site s s × Fin (d+1) → ℝ) :
    Leg (Site s s) Y → Amb (d+1) :=
  legValue (pole d) (fun y => liftTail (v y)) fun x => WithLp.toLp 2 fun i => z (x,i)

theorem cov_zero : D.data.C 0 = Matrix.of D.I.ops.cov :=
  conditional_cov_zero D.I D.form D.exactData D.fine D.sym D.polyBound D.rate
    D.localJet D.energyJet D.dimension D.side

theorem phase_parent_coeff (v : Y → Amb d) (z : Site s s × Fin (d+1) → ℝ)
    (j : ℕ) (hj : j ≤ 4) :
    driftFiniteCoeff j (fun g => parentPhase D.I v D.κ g (parentSample D.I v z g)) =
      ∑ y, (D.I.term j y).eval (noiseLegs v z) := by
  have h := parent_phase_coefficients D.I v D.form D.exactData D.fine D.sym
    D.polyBound z j hj
  unfold driftFiniteCoeff
  rw [div_eq_inv_mul]
  exact h

theorem phase_parent_start (v : Y → Amb d) (z : Site s s × Fin (d+1) → ℝ) :
    parentPhase D.I v D.κ 0 (parentSample D.I v z 0) = 0 ∧
    deriv (fun g => parentPhase D.I v D.κ g (parentSample D.I v z g)) 0 = 0 := by
  have hz (j : ℕ) (hj : j < 2) : ∑ y, (D.I.term j y).eval (noiseLegs v z) = 0 := by
    unfold FormalInput.term
    simp [D.orders _ _ (by omega : j+2 < 4),Gram.eval]
  have h0 := D.phase_parent_coeff v z 0 (by decide)
  have h1 := D.phase_parent_coeff v z 1 (by decide)
  rw [hz 0 (by decide)] at h0
  rw [hz 1 (by decide)] at h1
  exact ⟨by simpa [driftFiniteCoeff] using h0,
    by simpa [driftFiniteCoeff,iteratedDeriv_one] using h1⟩

end FoldedSetup

end

end SigmaModel.DriftFoldedJets

