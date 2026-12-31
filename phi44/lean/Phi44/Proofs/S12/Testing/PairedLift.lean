module

public import Phi44.Proofs.S12.Testing.Transfer
import Phi44.Proofs.S12.Testing.BlockWave
import Phi44.Proofs.S12.Testing.Calculus
import Phi44.Proofs.S8b.Exports.PredictionStepPairing

/-! Pairing the lifted gradient with a spin gradient, including the wave in paper line 4355. -/

open MeasureTheory Complex
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.S12Testing

private theorem reverse_constant (hD : FlowDomain.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (e d : ℕ) (h : e + d ≤ M + 1) (c : ℂ) :
    let C := depthChain b Q M mass g
    C.condExpUp e d h (fun _ => c) = fun _ => c := by
  intro C
  induction d with
  | zero => rfl
  | succ d ih =>
    funext φ
    have hh : e + d ≤ M := by omega
    let m := C.stepLaw (e + d) hh φ
    let : IsProbabilityMeasure m := exports_stepLaw_probability hD b Q M mass g hg (e + d) hh φ
    change (∫ ψ, C.condExpUp e d (by change e + d ≤ M + 1; omega) (fun _ => c) ψ ∂m) = c
    rw [ih (by omega), integral_const, probReal_univ, one_smul]

public theorem pushed_wave (hD : FlowDomain.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (hb : Odd b) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ k : TorusSite (C.side 0), pushedGradient C j hj (fun _ => waveCoeff k) =
      (blockSymbol ((b : ℝ) ^ j) k : ℂ) • (fun _ : TorusField (C.side j) => waveCoeff (foldMomentum k : TorusSite (C.side j))) := by
  intro C k
  funext ψ y
  let c := ∑ x, (C.spinBlockSum j hj y x : ℂ) * waveCoeff k x
  change C.condExpUp 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega)
    (fun _ => c) (castField (C.extSide_spins j).symm ψ) =
      (blockSymbol ((b : ℝ) ^ j) k : ℂ) * waveCoeff (foldMomentum k) y
  have he := reverse_constant hD (b := b) (Q := Q) (M := M) (mass := mass) hg 0 (j + 1) (by omega) c
  rw [show (C.condExpUp 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega) (fun _ => c)) =
    fun _ => c from he]
  exact spinBlockSum_waveCoeff C hb j hj k y

public theorem lift_pair (hD : FlowDomain.Stmt) (hC : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    let ell := (b : ℝ) ^ j
    ∀ {G : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ}
      {v : TorusField (C.side j) → TorusSite (C.side j) → ℂ},
      (∀ x, MemLp (fun φ => G φ x) 2 (C.extLaw 0)) →
      (∀ y, MemLp (fun ψ => v ψ y) 2 (C.extLaw (j + 1))) →
      l2InnerField (C.extLaw (j + 1)) v (pushedGradient C j hj G) =
        (ell : ℂ) * l2InnerField (C.extLaw 0) (((ell⁻¹ : ℝ) : ℂ) • liftVector C j hj v) G := by
  intro C ell G v hG hv
  have h := lifted_pairing hD hC hg j hj hG hv
  calc
    _ = l2InnerField (C.extLaw 0) (liftVector C j hj v) G := h
    _ = _ := by
      have hell : (ell : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne b)))
      have hj' : j ≤ C.M := hj
      change l2InnerField (torusGibbs (C.side 0) C.mass C.g) (liftVector C j hj' v) G =
        (ell : ℂ) * l2InnerField (torusGibbs (C.side 0) C.mass C.g)
          (((ell⁻¹ : ℝ) : ℂ) • liftVector C j hj' v) G
      rw [field_symm (((ell⁻¹ : ℝ) : ℂ) • liftVector C j hj' v) G, field_scale,
        map_mul, ← field_symm (liftVector C j hj' v) G, conj_ofReal, ofReal_inv, ← mul_assoc,
        mul_inv_cancel₀ hell, one_mul]

end Phi44.Proofs.S12Testing
