module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.GradientPairings
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional

/-!
# Pairing the averaged corrector with the intermediate gradient

The identity before line 5323 sends the transpose of the
forward conditional block sum back to the row (G₁).
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

private theorem pairing_swap {X Y : Type*} [Fintype Y] {μ : Measure (X → ℝ)}
    (u v : (X → ℝ) → Y → ℂ) : l2InnerField μ u v = conj (l2InnerField μ v u) := by
  unfold l2InnerField
  rw [← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun φ => by simp only [map_sum,map_mul,Complex.conj_conj,mul_comm]

/-- Pairing with a real multiple of the reference profile
changes the averaged pairing by at most its field error. -/
public theorem averaged_pairing_error {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : Measure (X → ℝ)} (u v w : (X → ℝ) → Y → ℂ)
    (hu : ∀ i, MemLp (fun φ => u φ i) 2 μ) (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ)
    (hw : ∀ i, MemLp (fun φ => w φ i) 2 μ) {a m : ℝ} (ha : 0 ≤ a) :
    ‖(a : ℂ) * l2InnerField μ u w - (m : ℂ) * ((a : ℂ) * l2InnerField μ v w)‖ ≤
      a * Real.sqrt (sqNormField μ (fun φ i => u φ i - (m : ℂ) * v φ i)).toReal *
        Real.sqrt (sqNormField μ w).toReal := by
  let R (φ : X → ℝ) (i : Y) := u φ i - (m : ℂ) * v φ i
  have hR (i : Y) : MemLp (fun φ => R φ i) 2 μ := (hu i).sub ((hv i).const_mul _)
  have he : l2InnerField μ R w = l2InnerField μ u w - (m : ℂ) * l2InnerField μ v w := by
    rw [pairing_swap R w, pairing_swap u w, pairing_swap v w]
    have h := l2InnerField_lincomb hw hu hv 1 (-(m : ℂ))
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h
    change l2InnerField μ w R = _ at h
    rw [h,map_sub,map_mul,Complex.conj_ofReal]
  have hS : (a : ℂ) * l2InnerField μ u w - (m : ℂ) * ((a : ℂ) * l2InnerField μ v w) =
      (a : ℂ) * l2InnerField μ R w := by rw [he]; ring
  rw [hS,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_l2InnerField_le hR hw) ha

/-- Identify the reference pairing on level (i) with the
first gradient pairing on level (j), including the exact
normalization by the intermediate length. -/
public theorem first_gradient_lift_pairing (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (i d : ℕ)
    (hj : i+1+d ≤ M) :
    let C := depthChain b Q M mass g
    let j := i+1+d
    let h := show i+1+(d+1) ≤ C.M+1 by change i+1+(d+1) ≤ M+1; omega
    let a := ((b : ℝ)^i)⁻¹
    ∀ (u : TorusField (C.side i) → TorusSite (C.side i) → ℂ)
      (w : TorusField (C.side j) → TorusSite (C.side j) → ℂ),
      (∀ x, MemLp (fun φ => u φ x) 2 (C.extLaw (i+1))) →
      (∀ y, MemLp (fun φ => w φ y) 2 (C.extLaw (j+1))) →
      let B := C.blockSum (i+1) (d+1) h
      let W (φ : TorusField (C.side i)) (x : TorusSite (C.side i)) :=
        ∑ y, (B y x : ℂ) * C.condExpDown (i+1) (d+1) h (fun ψ => w ψ y) φ
      let G := C.condExpUpField (i+1) (d+1) h (fun ψ y => ∑ x, (B y x : ℂ) * u ψ x)
      l2InnerField (C.extLaw (j+1)) w (fun φ y => (a : ℂ) * G φ y) =
        (a : ℂ) * l2InnerField (C.extLaw (i+1)) W u := by
  intro C j h a u w hu hw B W G
  have hG (y : TorusSite (C.side j)) :
      MemLp (fun φ => G φ y) 2 (C.extLaw (j+1)) :=
    (condExpUp_memLp hD hCons b Q M mass g hg (i+1) (d+1) h _
      (memLp_finsetSum _ fun x _ => (hu x).const_mul (B y x : ℂ))).1
  have hp := transposed_conditional_pairing hD hCons b Q M mass g hg (i+1) (d+1) h B u w hu hw
  have he := l2InnerField_lincomb hw hG hG (a : ℂ) 0
  simp only [zero_mul,add_zero] at he
  exact he.trans (congrArg ((a : ℂ) * ·) hp)

end Phi44.Proofs.TwoGrad
