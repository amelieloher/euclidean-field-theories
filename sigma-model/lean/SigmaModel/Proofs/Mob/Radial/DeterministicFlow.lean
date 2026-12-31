module

public import SigmaModel.Proofs.Mob.Radial.Continuation
public import SigmaModel.Proofs.Mob.Radial.ReferenceInterval
public import SigmaModel.Proofs.Mob.Radial.Regularity
public import SigmaModel.Proofs.Spin.Prediction.Deterministic
public import SigmaModel.Statements.Spin.Setup

/-!
# Construction of the deterministic centered family
L5243–L5256. The same local actions as in the reference prediction
are used at all levels in the finite centered continuation.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinPredictionBounds CostAngleChord

/-- The contraction can use the local charts from the regular setup. -/
theorem chart_at {n L : ℕ} [NeZero L] {φ : ℝ → ℝ} {K : StepRules}
    {s : StepScales n} {Ag : ℕ → ℝ} {F : FormClass} {cg cs Cst A : ℝ}
    {σ : ℕ → ℕ → ℝ} {β M₀ : ℝ} {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
    {κ : ℕ → Lattice → ℝ} {C₀ : ℕ → Lattice → Lattice → ℝ}
    {O : ℕ → StepOps Lattice Lattice} {ε : ℕ → EdgeCoef}
    (hs : RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε)
    (_hL : s.L = L) (hr : LocRegularRules K φ L Ag A σ)
    (A₀ : ℝ) (d : ℕ) (i : ℕ)
    (R : (spinActionPatch (1+Real.log (B i)) 0 → Amb n) → ℝ)
    (hR : ContDiff ℝ (⊤ : ℕ∞) R)
    (hrot : ∀ q : Config (spinActionPatch (1+Real.log (B i)) 0) n,
      ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, R (ambientConfig (rotConfig g q)) = R (ambientConfig q))
    (hjet : ∀ (v : LocWord (spinActionPatch (1+Real.log (B i)) 0) n)
      (q : Config (spinActionPatch (1+Real.log (B i)) 0) n), v.IsUnit → v.length ≤ 6 →
      spinNoise (b i)^v.length * |rotWord v R (ambientConfig q)| ≤
      A₀ * spinNoise (b i)^6 * (1+Real.log (B i))^d)
    (hlo : 1+Real.log (b i)/2 ≤ 1+Real.log (B i)) (hhi : 1+Real.log (B i) ≤ 2*(1+Real.log (b i))) :
    SpinStepChart φ Ag F cs (max Cst 1) (b i) σ A A₀ d
      (spinLevelLaw L K i (O i) (κ i) (b i) (1+Real.log (B i)) cg R 1) (O i) := by
  refine ⟨rfl,rfl,hlo,hhi,K,i,κ i,C₀ i,ε i,ε (i+1),congrFun hr.2.1 i,
    hr.2.2.2.2.2 i,?_⟩
  exact spinLevelLaw_realization L K i (O i) (κ i) (C₀ i) (ε i) (ε (i+1))
    (b i) (1+Real.log (B i)) Ag F cg cs (max Cst 1) A₀ d R 1
    (regularStep_mono (hs.step i) (le_max_left _ _) (by positivity)) hR hrot hjet

end SigmaModel.MobRadialBounds
