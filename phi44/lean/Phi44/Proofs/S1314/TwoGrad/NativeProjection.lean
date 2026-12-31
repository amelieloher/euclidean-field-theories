module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Proofs.S1314.TwoGrad.DivergenceBound
import Phi44.Proofs.S1314.TwoGrad.BlockContraction
import Phi44.Proofs.S1314.TwoGrad.ProjectionPairingError

/-!
# Corrector replacement in native level coordinates

The pairing of line 5306 uses an extended observation for
the spin residual and the native level gradient for its
coarse term.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44.Proofs.TwoGrad

private theorem cast_weak_gradient (C : ObservationChain) {e n : ℕ} (h : e = n)
    (F : TorusField (C.extSide n) → ℂ) (V : TorusField (C.extSide n) → TorusSite (C.extSide n) → ℂ)
    (hF : IsWeakGrad (C.extLaw n) F V) :
    let F' (φ : TorusField (C.extSide e)) := F (castField (congrArg C.extSide h) φ)
    let V' (φ : TorusField (C.extSide e)) (x : TorusSite (C.extSide e)) :=
      V (castField (congrArg C.extSide h) φ) (castSite (congrArg C.extSide h) x)
    IsWeakGrad (C.extLaw e) F' V' ∧ sqNormField (C.extLaw e) V' = sqNormField (C.extLaw n) V := by
  subst n
  exact ⟨hF,rfl⟩

private theorem cast_paired_field (C : ObservationChain) {e n : ℕ} (h : e = n)
    (F : TorusField (C.extSide e) → TorusSite (C.extSide n) → ℂ)
    (V : TorusField (C.extSide n) → TorusSite (C.extSide n) → ℂ) :
    l2InnerField (C.extLaw e) (fun φ x => F φ (castSite (congrArg C.extSide h) x))
      (fun φ x => V (castField (congrArg C.extSide h) φ) (castSite (congrArg C.extSide h) x)) =
    l2InnerField (C.extLaw n) (fun φ x => F (castField (congrArg C.extSide h.symm) φ) x) V := by
  subst n
  rfl

private theorem cast_row_opNorm {X : Type*} [Fintype X] [DecidableEq X]
    {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n')
    (A : Matrix (TorusSite n') X ℝ) :
    ‖A.submatrix (castSite h) id‖ = ‖A‖ := by
  subst n'
  rfl

/-- Step 6's divergence and replacement errors, using exactly
the projected field paired with the native level gradient. -/
public theorem native_spin_projection_pairing_error (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLaw : LevelLawChain.Stmt) (hOne : OneFormIdentity.Stmt) (hLift : LiftGradient.Weak.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (hb : Odd b)
    (i : ℕ) (hi : i ≤ M) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw 0
    let ν := C.extLaw (i+1)
    let h := show 0 + (i+1) ≤ C.M + 1 by change 0 + (i+1) ≤ M+1; omega
    let A := C.spinBlockSum i hi
    let a := ((b : ℝ)^i)⁻¹
    1 < C.side i →
    ∀ (F : TorusField (C.side 0) → ℂ) (GF : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ),
    IsWeakGrad μ F GF →
    ∀ (f : TorusField (C.side i) → ℂ) (v : TorusField (C.side i) → TorusSite (C.side i) → ℂ),
    IsWeakGrad ν f v →
    ∀ (u w : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ)
      (U : TorusSite (C.side 0) → TorusField (C.side 0) → TorusSite (C.side 0) → ℂ),
    HVecDomain μ u U → (∀ x, MemLp (fun φ => w φ x) 2 μ) →
    let P := C.spinsToField i hi (fun φ y => ∑ x, (A y x : ℂ) * w φ x)
    ‖l2InnerField μ u GF - (a : ℂ) * l2InnerField ν P v‖ ≤
      Real.sqrt (sqNorm μ (spinDivergence mass g u U)).toReal *
        Real.sqrt (sqNorm μ (fun φ => F φ -
          C.condExpDown 0 (i+1) h (fun ψ => f (castField (C.extSide_spins i) ψ)) φ)).toReal +
      a * Real.sqrt (sqNormField μ (u - w)).toReal * Real.sqrt (sqNormField ν v).toReal := by
  intro C μ ν h A a hNi F GF hF f v hv u w U hu hw P
  let e := C.extSide_spins i
  let B := C.blockSum 0 (i+1) h
  let f' (φ : TorusField (C.extSide (0+(i+1)))) := f (castField e φ)
  let v' (φ : TorusField (C.extSide (0+(i+1)))) (x : TorusSite (C.extSide (0+(i+1)))) :=
    v (castField e φ) (castSite e x)
  obtain ⟨hv',hvN⟩ := cast_weak_gradient C (Nat.zero_add (i+1)) f v hv
  have hB : B = A.submatrix (castSite e) id := by
    have hc {n n' : ℕ} (h : n = n') (x : TorusSite n) :
        castSite h.symm (castSite h x) = x := by subst n'; rfl
    ext x y
    change B x y = B (castSite e.symm (castSite e x)) y
    rw [hc]
  have hBN : ‖B‖ ≤ 1 := by
    calc
      ‖B‖ = ‖A.submatrix (castSite e) id‖ := congrArg norm hB
      _ = ‖A‖ := cast_row_opNorm e A
      _ ≤ 1 := real_matrix_norm_le_one A (spinBlockSum_gram_le C hb i hi hNi)
  let Pw := C.condExpUpField 0 (i+1) h (fun φ y => ∑ x, (A y x : ℂ) * w φ x)
  let Qw := C.condExpUpField 0 (i+1) h (fun φ y => ∑ x, (B y x : ℂ) * w φ x)
  have he : Qw = fun φ y => Pw φ (castSite e y) := by
    funext φ y
    change C.condExpUp 0 (i+1) h (fun ψ => ∑ x, (B y x : ℂ) * w ψ x) φ =
      C.condExpUp 0 (i+1) h (fun ψ => ∑ x, (A (castSite e y) x : ℂ) * w ψ x) φ
    rw [hB]
    rfl
  have hPair : l2InnerField (C.extLaw (0+(i+1))) Qw v' = l2InnerField ν P v := by
    rw [he]
    exact cast_paired_field C (Nat.zero_add (i+1)) Pw v
  have ha : C.extEll 0 / C.extEll (0+(i+1)) = a := by
    rw [Nat.zero_add]
    change 1 / (b : ℝ)^i = a
    exact one_div _
  have horig := spin_projection_pairing_error hD hCons hLaw hOne hLift b Q M mass g hg i hi
    hBN F GF hF f' v' hv' u w U (fun x => (hu x).1) hw
  change ‖l2InnerField μ u GF - ((C.extEll 0 / C.extEll (0+(i+1)) : ℝ) : ℂ) *
    l2InnerField (C.extLaw (0+(i+1))) Qw v'‖ ≤
    _ * Real.sqrt (sqNorm μ (fun φ => F φ - C.condExpDown 0 (i+1) h f' φ)).toReal +
      (C.extEll 0 / C.extEll (0+(i+1))) * _ * Real.sqrt (sqNormField (C.extLaw (0+(i+1))) v').toReal
    at horig
  rw [ha,hPair] at horig
  exact horig.trans_eq (by rw [show sqNormField (C.extLaw (0+(i+1))) v' = _ from hvN]; rfl)

end Phi44.Proofs.TwoGrad
