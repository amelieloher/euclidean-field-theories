module

public import Phi44.Defs.S7b.ModeShift
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Proofs.S7b.Ord24.ScalarBounds
public import Phi44.Proofs.S7b.Ord5.LocalJets
import Phi44.Proofs.S7b.Ord24.PreliminaryCubic
import Phi44.Proofs.S7b.Ord24.ZeroFieldEnvelope
import Phi44.Proofs.S7b.Ord5.LocalPieces

/-!
# The preliminary cubic estimate at the outgoing rate

Corollary 7.12 applied to the odd increment and three observations
gives the preliminary estimate of paper line 1518.
-/

open Filter MeasureTheory Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- At fixed parameters, the third derivative at the mode satisfies
the preliminary bound with a coefficient uniform in Λ′, ς and ε. -/
public theorem cubicBound (hmode : ModeShift.Stmt) (himage : StepImage.Derivatives.Stmt)
    (hparam : JointCumulant.DerivParameter.Stmt)
    {K : AdmConstants} {m : ℕ} {ε : ℝ} {H : TorusField (b * N) → ℝ}
    (hH : IsStepAdmissible K b m (b * N) ε H) (p : TorusField N)
    (φ : TorusField (b * N)) (hφ : IsMode b H p φ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hr : 0 < K.ϱ')
    (hbase : HasBoundedHigherDerivs H) (hco : ∀ z', HessianGE c (conditionalPotential b H z'))
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, HasBoundedHigherDerivs (shiftedEnergy H φ s 1) ∧
      ∀ z', HessianGE c (conditionalPotential b (shiftedEnergy H φ s 1) z'))
    {w : TorusField (b * N)} {wbar : TorusField N} (hAdm : AdmAtField K ε H φ w)
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ys : Fin 3 → TorusSite N,
      ScalarBound K.ϱ' (4 * K.ϱ') C w wbar (shiftedEnergy H φ s 1) 0 ys)
    (ys : Fin 3 → TorusSite N) :
    |derivEntry 3 (rgStep b N H) p ys| ≤
      (C * ordFiveLocalCost K.ϱ' * convexExpMass (4 * K.ϱ')) * ε *
        env (4 * K.ϱ') (fun x => √(wbar x)) ys := by
  let O := oddIncrement H φ
  have hO := (ordFive_local_odd hbase.contDiff hAdm hH.1.1 hr).1
  have hLocal : IsLocalFactor (K.ϱ' / 16) 5 (ε * ordFiveLocalCost K.ϱ')
      (fun x => w x ^ (1 / 2 : ℝ)) (fun z (_ : Fin 0 → TorusSite (b * N)) => O z) := by
    simpa only [Real.sqrt_eq_rpow] using hO
  apply preliminaryCubic hmode himage hparam hH p φ hφ hc hbase hco hs ys
  intro s ht
  have hh := bound_single (hW s ht ys) (Or.inr (Or.inl rfl)) (by norm_num : (1 / 2 : ℝ) ≤ 1) hLocal
  have he (Ω : Fin 3 → TorusField (b * N) → ℝ) : Fin.append ![O] Ω = Fin.cons O Ω := by
    funext i
    fin_cases i <;> rfl
  simp only [observedCumulant, ← Real.sqrt_eq_rpow, he] at hh
  refine hh.trans ?_
  have hmass := zeroFieldEnvelope (show 0 < 4 * K.ϱ' by positivity) le_rfl
    (fun x : TorusSite N => Real.sqrt_nonneg (wbar x)) ys
  calc
    _ ≤ C * (ε * ordFiveLocalCost K.ϱ') * (convexExpMass (4 * K.ϱ') *
        env (4 * K.ϱ') (fun x => √(wbar x)) ys) := by
      exact mul_le_mul_of_nonneg_left hmass (mul_nonneg hC hLocal.nonneg)
    _ = _ := by ring

end Phi44.Proofs.Ord24
