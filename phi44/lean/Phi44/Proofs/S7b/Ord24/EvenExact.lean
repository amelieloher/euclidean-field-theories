module

public import Phi44.Defs.S7b.ModeShift
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44.Proofs.S7b.Ord24.Exact
import Phi44.Proofs.S7b.Ord24.OddPath
import Phi44.Proofs.S7b.Ord5.ConditionalPath
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Ord5.Parameter
import Mathlib.Tactic.Ring

/-!
# Even-order image differences

At orders two and four, the odd path in e.exact gives the negative
double integral of the two-factor cumulant (paper lines 1427–1429).
-/

open Filter MeasureTheory Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- At even order, express the image derivative difference in terms
of the even endpoint and the double integral along the odd path. -/
public theorem evenImageDifference (hmode : ModeShift.Stmt) (himage : StepImage.Derivatives.Stmt)
    (hparam : JointCumulant.DerivParameter.Stmt)
    {K : AdmConstants} {m : ℕ} {ε : ℝ} {H : TorusField (b * N) → ℝ}
    (hH : IsStepAdmissible K b m (b * N) ε H) (p : TorusField N)
    (φ : TorusField (b * N)) (hφ : IsMode b H p φ)
    {c : ℝ} (hc : 0 < c)
    (hbase : HasBoundedHigherDerivs H) (hco : ∀ z', HessianGE c (conditionalPotential b H z'))
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, HasBoundedHigherDerivs (shiftedEnergy H φ s 1) ∧
      ∀ z', HessianGE c (conditionalPotential b (shiftedEnergy H φ s 1) z'))
    {k : ℕ} (hk : 2 ≤ k) (hEven : Even k) (ys : Fin k → TorusSite N)
    (hO : HasBoundedHigherDerivs (oddIncrement H φ)) :
    let V := fun t => shiftedEnergy H φ t 1
    let O := oddIncrement H φ
    let Ω := fun i z => (blockAvg b N *ᵥ z) (ys i)
    derivEntry k (rgStep b N H) p ys - derivEntry k (rgStep b N H) 0 ys =
      derivEntry k (rgStep b N (V 0)) 0 ys - derivEntry k (rgStep b N H) 0 ys -
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
          jointCumulant (conditionalLaw b (V t) 0) (Fin.cons O (Fin.cons O Ω)) := by
  let V := fun t => shiftedEnergy H φ t 1
  let O := oddIncrement H φ
  let Ω := fun i z => (blockAvg b N *ᵥ z) (ys i)
  let W := conditionalPotential b (V 0) 0
  have h₀ := hs 0 ⟨le_rfl, zero_le_one⟩
  have hW : ContDiff ℝ ∞ W := (ordFive_potential_hessian h₀.1.contDiff (0 : TorusField N)).1
  have hco₀ : HessianGE c (fun z => W z + 0 * O z) := by simpa only [zero_mul, add_zero] using h₀.2 0
  have hm := (hparam (TorusSite (b * N)) W O (c / 2) 0 (half_pos hc)
    (hW.of_le (by simp)) (hO.contDiff.of_le (by simp)) (ordFive_hasExpGrowth hO)
    (ordFive_hessian_near hW hO hc hco₀) k (by omega) Ω
    (fun i => ordFive_observation_growth (b := b) (ys i))).2.1
  simp only [zero_mul, add_zero] at hm
  have hpath (s : ℝ) (ht : s ∈ uIcc (0 : ℝ) 1) :=
    evenOrderOddPath hparam hbase.contDiff.continuous hH.1.2.1.2.1 φ hEven ys hc hO
      h₀.1.contDiff (fun s ht => (hs s ht).2 0) hm (by rwa [← uIcc_of_le zero_le_one])
  have he := exactImageDifference hmode himage hparam hH p φ hφ hc hbase hco hs hk ys
  dsimp only at he ⊢
  rw [he, intervalIntegral.integral_congr hpath, intervalIntegral.integral_neg, ← sub_eq_add_neg]

end Phi44.Proofs.Ord24
