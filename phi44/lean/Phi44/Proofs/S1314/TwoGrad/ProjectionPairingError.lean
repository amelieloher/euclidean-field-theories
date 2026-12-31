module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Proofs.S1314.TwoGrad.DivergenceBound
import Phi44.Proofs.S1314.TwoGrad.ConditionalPairing
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.ConditionalMatrix
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.WeakLinear

/-!
# Error from projection and corrector replacement in the pairing

The first term of line 5304 is bounded by the divergence times
the observation residual. The second term is stable under
replacement of the corrector multiple in the field norm.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Phi44.Proofs.TwoGrad

private theorem scalar_pairing_norm_le {X : Type*} {μ : Measure (X → ℝ)}
    {u v : (X → ℝ) → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ‖l2Inner μ u v‖ ≤ Real.sqrt (sqNorm μ u).toReal * Real.sqrt (sqNorm μ v).toReal := by
  rw [scalar_pairing_eq hu hv, scalar_norm_eq hu, scalar_norm_eq hv]
  exact norm_inner_le_norm _ _

private theorem condExpUp_sub_ae (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (e d : ℕ)
    (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ f g' : TorusField (C.extSide e) → ℂ,
      MemLp f 2 (C.extLaw e) → MemLp g' 2 (C.extLaw e) →
      (fun φ => C.condExpUp e d he f φ - C.condExpUp e d he g' φ) =ᵐ[C.extLaw (e + d)]
        C.condExpUp e d he (f - g') := by
  intro C f g' hf hg'
  have hP (f) (hf : MemLp f 2 (C.extLaw e)) :=
    condExpUp_ae_posterior hD hCons b Q M mass g hg e d he f hf
  filter_upwards [hP f hf, hP g' hg', hP (f - g') (hf.sub hg')] with φ h₁ h₂ h₃
  rw [h₁.2,h₂.2,h₃.2]
  have := (backwardLaw_marginal hD hCons b Q M mass g hg e d he).2.1 φ
  exact (integral_sub (h₁.1.integrable (by norm_num)) (h₂.1.integrable (by norm_num))).symm

/-- Matrix sums of a difference condition linearly. -/
private theorem projected_difference_ae (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (e d : ℕ)
    (he : e + d ≤ M + 1) {X Y : Type*} [Fintype X] :
    let C := depthChain b Q M mass g
    ∀ (A : Matrix Y X ℝ) (u w : TorusField (C.extSide e) → X → ℂ),
      (∀ x, MemLp (fun φ => u φ x) 2 (C.extLaw e)) →
      (∀ x, MemLp (fun φ => w φ x) 2 (C.extLaw e)) →
      let P (p : TorusField (C.extSide e) → X → ℂ) :=
        C.condExpUpField e d he (fun φ j => ∑ x, (A j x : ℂ) * p φ x)
      ∀ j, (fun φ => P u φ j - P w φ j) =ᵐ[C.extLaw (e + d)] fun φ => P (u - w) φ j := by
  intro C A u w hu hw P j
  let G (p : TorusField (C.extSide e) → X → ℂ) (φ : TorusField (C.extSide e)) :=
    ∑ x, (A j x : ℂ) * p φ x
  have hg₁ (p) (hp : ∀ x, MemLp (fun φ => p φ x) 2 (C.extLaw e)) : MemLp (G p) 2 (C.extLaw e) :=
    memLp_finsetSum _ fun x _ => (hp x).const_mul (A j x : ℂ)
  have heq : G (u - w) = G u - G w := by
    funext φ
    simp only [G, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have h := condExpUp_sub_ae hD hCons b Q M mass g hg e d he (G u) (G w) (hg₁ u hu) (hg₁ w hw)
  exact h.trans (congrArg (C.condExpUp e d he) heq.symm).eventuallyEq

/-- Error at line 5306, before incorporating the forward and
backward variance estimates. -/
public theorem spin_projection_pairing_error (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLaw : LevelLawChain.Stmt) (hOne : OneFormIdentity.Stmt) (hLift : LiftGradient.Weak.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (i : ℕ) (hi : i ≤ M) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw 0
    let ν := C.extLaw (0 + (i + 1))
    let hi' : 0 + (i + 1) ≤ C.M + 1 := by change 0 + (i + 1) ≤ M + 1; omega
    let A := C.blockSum 0 (i + 1) hi'
    ‖A‖ ≤ 1 →
    ∀ (F : TorusField (C.extSide 0) → ℂ) (GF : TorusField (C.extSide 0) → TorusSite (C.extSide 0) → ℂ),
    IsWeakGrad μ F GF →
    ∀ (f : TorusField (C.extSide (0 + (i + 1))) → ℂ)
      (v : TorusField (C.extSide (0 + (i + 1))) → TorusSite (C.extSide (0 + (i + 1))) → ℂ),
    IsWeakGrad ν f v →
    ∀ (u w : TorusField (C.extSide 0) → TorusSite (C.extSide 0) → ℂ)
      (U : TorusSite (C.extSide 0) → TorusField (C.extSide 0) → TorusSite (C.extSide 0) → ℂ),
    (∀ x, IsWeakGrad μ (fun φ => u φ x) (U x)) → (∀ x, MemLp (fun φ => w φ x) 2 μ) →
    let a := C.extEll 0 / C.extEll (0 + (i + 1))
    let Uw := C.condExpUpField 0 (i + 1) hi' (fun φ j => ∑ x, (A j x : ℂ) * w φ x)
    ‖l2InnerField μ u GF - (a : ℂ) * l2InnerField ν Uw v‖ ≤
      Real.sqrt (sqNorm μ (spinDivergence mass g u U)).toReal *
        Real.sqrt (sqNorm μ (fun φ => F φ - C.condExpDown 0 (i + 1) hi' f φ)).toReal +
      a * Real.sqrt (sqNormField μ (u - w)).toReal * Real.sqrt (sqNormField ν v).toReal := by
  intro C μ ν hi' A hA F GF hF f v hf u w U hu hw a Uw
  let Up (p : TorusField (C.extSide 0) → TorusSite (C.extSide 0) → ℂ) :=
    C.condExpUpField 0 (i + 1) hi' (fun φ j => ∑ x, (A j x : ℂ) * p φ x)
  have he := spin_pairing_through_observation hD hCons hLaw hOne hLift b Q M mass g hg i hi F GF hF f v hf u U hu
  let P := C.condExpDown 0 (i + 1) hi' f
  let D := spinDivergence mass g u U
  have he' : l2InnerField μ u GF = l2Inner μ D (fun φ => F φ - P φ) + (a : ℂ) * l2InnerField ν (Up u) v := he
  rw [he']
  have hu₀ (x) := (hu x).1
  have hD₀ : MemLp D 2 μ := (spinDivergence_pairing hOne mass g hg
    (hLaw b Q M mass g hg).1 u U hu).1
  have hP : MemLp P 2 μ := (condExpDown_memLp hD hCons b Q M mass g hg 0 (i + 1) hi' f hf.1).1
  have hU (p : TorusField (C.extSide 0) → TorusSite (C.extSide 0) → ℂ)
      (hp : ∀ x, MemLp (fun φ => p φ x) 2 μ) (j : TorusSite (C.extSide (0 + (i + 1)))) :
      MemLp (fun φ => Up p φ j) 2 ν := (condExpUp_memLp hD hCons b Q M mass g hg 0 (i + 1) hi' _
        (memLp_finsetSum _ fun x _ => (hp x).const_mul (A j x : ℂ))).1
  have hsub (j : TorusSite (C.extSide (0 + (i + 1)))) :
      (fun φ => Up u φ j - Uw φ j) =ᵐ[ν] fun φ => Up (u - w) φ j :=
    projected_difference_ae hD hCons b Q M mass g hg 0 (i + 1) hi' A u w hu₀ hw j
  have hPair : l2InnerField ν (Up u) v - l2InnerField ν Uw v = l2InnerField ν (Up (u - w)) v := by
    rw [spin_pair_swap (Up u) v, spin_pair_swap Uw v, ← map_sub]
    have hh := l2InnerField_lincomb hf.2.1 (hU u hu₀) (hU w hw) 1 (-1)
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hh
    rw [← hh, ← spin_pair_swap]
    exact integral_congr_ae ((ae_all_iff.mpr hsub).mono fun φ hφ =>
      Finset.sum_congr rfl fun x _ => congrArg (fun z : ℂ => star z * v φ x) (hφ x))
  rw [add_sub_assoc, ← mul_sub, hPair]
  have hA₀ : 0 ≤ a := by
    have hp : (0 : ℝ) < C.b := by exact_mod_cast C.b_pos
    dsimp only [a]
    rw [Nat.zero_add, ObservationChain.extEll, ObservationChain.extEll]
    positivity
  have hwN := backward_matrix_norm_le hD hCons b Q M mass g hg 0 (i + 1) hi' A (u - w)
    (fun x => (hu₀ x).sub (hw x)) hA
  simp only [one_pow,one_mul] at hwN
  calc
    _ ≤ ‖l2Inner μ D (fun φ => F φ - P φ)‖ + ‖(a : ℂ) * l2InnerField ν (Up (u - w)) v‖ :=
      norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₀]
      apply add_le_add (scalar_pairing_norm_le hD₀ (hF.1.sub hP))
      rw [mul_assoc]
      have h := (norm_l2InnerField_le (hU _ (fun x => (hu₀ x).sub (hw x))) hf.2.1).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hwN) (Real.sqrt_nonneg _))
      exact mul_le_mul_of_nonneg_left h hA₀

end Phi44.Proofs.TwoGrad
