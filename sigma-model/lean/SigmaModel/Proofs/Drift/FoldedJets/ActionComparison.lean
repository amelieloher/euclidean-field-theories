module

public import SigmaModel.Proofs.Drift.FoldedJets.ConditionalCumulants
import SigmaModel.Proofs.Drift.JetDefects.Coefficients
import all SigmaModel.Proofs.Drift.FiniteConditional.Proof

/-!
# Equality of the nonconstant effective action coefficients and the formal
Step coefficients, L2231–2236 and L2296–2302.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets.FoldedSetup

open DriftFiniteJoint DriftFiniteConditionalAux

noncomputable section

variable {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y] [AddCommGroup Y]
    [DecidableEq Y] (D : FoldedSetup s d Y)

def formalEnergy (m : ℕ) (v : Y → Amb d) : ℝ :=
  ∑ y, driftEvalFormalOuter (PowerSeries.coeff m (D.I.energyAt y)) v

def formalSecond (v : Y → Amb d) : ℝ := ∑ y, driftEvalFormalOuter (D.I.second y) v

def formalFourth (v : Y → Amb d) : ℝ := ∑ y, driftEvalFormalOuter (D.I.fourth y) v

def effectiveCoeff (k : ℕ) (v : Y → Amb d) : ℝ :=
  driftFiniteCoeff k (fun t => driftFiniteEffectiveAction D.data.Q (D.data.T t) t v)

omit [AddCommGroup Y] [DecidableEq Y] in
private theorem area_neg_coeff (v : Y → Amb d) :
    driftFiniteCoeff 1 (fun t => driftFiniteAreaAction t v) +
      driftFiniteCoeff 1 (scaledArea v) = 0 ∧
    driftFiniteCoeff 2 (fun t => driftFiniteAreaAction t v) +
      driftFiniteCoeff 2 (scaledArea v) = 0 := by
  let a := -(∑ y, ‖v y‖^2)/2
  let b := -(∑ y, ‖v y‖^4)/4
  have he : (fun t => driftFiniteAreaAction t v) =
      fun t => (0:ℝ) + t*a + t^2*b := by
    funext t
    unfold driftFiniteAreaAction a b
    ring
  have h := DriftJetDefects.time_coefficients
    (contDiffAt_const (c := (0:ℝ))) (contDiffAt_const (c := a)) (contDiffAt_const (c := b))
  have ha : driftFiniteCoeff 1 (fun t => driftFiniteAreaAction t v) = a := by
    rw [he,h.1]
    simp
  have hb : driftFiniteCoeff 2 (fun t => driftFiniteAreaAction t v) = b := by
    rw [he,h.2]
    simp
  rw [ha,hb,(scaledArea_coeff v).2.1,(scaledArea_coeff v).2.2]
  unfold a b
  constructor <;> ring


theorem action_coefficients (v : Y → Amb d) :
    D.formalEnergy 4 v + D.formalSecond v = D.effectiveCoeff 1 v +
      driftFiniteCoeff 1 D.data.f ∧
    D.formalEnergy 6 v + D.formalFourth v = D.effectiveCoeff 2 v +
      driftFiniteCoeff 2 D.data.f := by
  obtain ⟨h₁,h₂⟩ := D.formal_cumulants v
  have he₁ := coarse_time_coeff D.I v 1
  have he₂ := coarse_time_coeff D.I v 2
  have ha := area_neg_coeff v
  have hc (j : ℕ) (hj : j ≤ 2) : driftFiniteCoeff j (D.data.e v) =
      driftFiniteCoeff j D.data.f + D.effectiveCoeff j v +
        driftFiniteCoeff j (fun t => driftFiniteAreaAction t v) := by
    have h := D.data.e_eq v
    have h' : D.data.e v = fun t => D.data.f t +
        driftFiniteEffectiveAction D.data.Q (D.data.T t) t v +
          driftFiniteAreaAction t v := funext h
    have hf : ContDiffAt ℝ j D.data.f 0 := D.data.smoothf.of_le (by exact_mod_cast hj)
    have hg : ContDiffAt ℝ j (fun t => driftFiniteEffectiveAction D.data.Q
        (D.data.T t) t v) 0 := (D.data.smoothEffective v).of_le (by exact_mod_cast hj)
    have ha : ContDiffAt ℝ j (fun t => driftFiniteAreaAction t v) 0 :=
      (Data.smoothArea v).of_le (by exact_mod_cast hj)
    rw [h',coeff_add (hf.add hg) ha,coeff_add hf hg]
    rfl
  change driftFiniteCoeff 1 (coarseTime D.I v) = D.formalEnergy 4 v at he₁
  change driftFiniteCoeff 2 (coarseTime D.I v) = D.formalEnergy 6 v at he₂
  change D.formalSecond v = _ at h₁
  change D.formalFourth v = _ at h₂
  rw [hc 1 (by decide),he₁] at h₁
  rw [hc 2 (by decide),he₂] at h₂
  exact ⟨by linarith [ha.1],by linarith [ha.2]⟩

end

end SigmaModel.DriftFoldedJets.FoldedSetup

