module

public import SigmaModel.Proofs.Obs.Isometry.Completion

/-!
# Algebra before the curl divisions (Isometry, L986–L1000).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

noncomputable section

/-- A curl correction of an inverse does not change its inverse applied to gradients. -/
theorem corrected_preserves_gradient {E X H : Type}
    {B J J₂ B₂ : E → E → ℝ} {D : E → X → ℝ} {K : H → E → ℝ}
    (hB : AbsBound B) (hJ : AbsBound J) (hJ₂ : AbsBound J₂) (hB₂ : AbsBound B₂)
    (hD : AbsBound D) (hK : AbsBound K)
    (hinv : J ⬝ B = kerOne) (hinv₂ : B₂ ⬝ J₂ = kerOne)
    (hcurl : K ⬝ D = 0) {lam : ℝ}
    (hcor : J₂ = J + lam • (J ⬝ (Kᵀ ⬝ (K ⬝ J)))) :
    B₂ ⬝ D = B ⬝ D := by
  let V := J ⬝ (Kᵀ ⬝ (K ⬝ J))
  have hKJ := (hK.mul hJ).2
  have hV : AbsBound V := (hJ.mul (hK.transpose.mul hKJ).2).2
  have h₁ : J ⬝ (B ⬝ D) = D := by
    rw [← kerMul_assoc hJ hB hD, hinv, kerMul_one_left]
  have h₂ : V ⬝ (B ⬝ D) = 0 := by
    dsimp only [V]
    rw [kerMul_assoc hJ (hK.transpose.mul hKJ).2 (hB.mul hD).2,
      kerMul_assoc hK.transpose hKJ (hB.mul hD).2,
      kerMul_assoc hK hJ (hB.mul hD).2, h₁, hcurl,
      kernel_mul_zero, kernel_mul_zero]
  have h₃ : J₂ ⬝ (B ⬝ D) = D := by
    rw [hcor]
    change (J + lam • V) ⬝ (B ⬝ D) = D
    rw [show J + lam • V = fun e f => J e f + (lam • V) e f from rfl,
      kerMul_add_left hJ (abs_smul hV lam) (hB.mul hD).2]
    change J ⬝ (B ⬝ D) + (lam • V) ⬝ (B ⬝ D) = D
    rw [kernel_smul_mul, h₁, h₂, smul_zero, add_zero]
  calc
    B₂ ⬝ D = B₂ ⬝ (J₂ ⬝ (B ⬝ D)) := by rw [h₃]
    _ = (B₂ ⬝ J₂) ⬝ (B ⬝ D) :=
      (kerMul_assoc hB₂ hJ₂ (hB.mul hD).2).symm
    _ = _ := by rw [hinv₂, kerMul_one_left]

/-- The preliminary edge maps and inverse lifts. -/
structure LiftData (E E' X X' H : Type) where
  B : E → E → ℝ
  B' : E' → E' → ℝ
  I : E → E → ℝ
  I' : E' → E' → ℝ
  T : E → E' → ℝ
  D : E → X → ℝ
  D' : E' → X' → ℝ
  P : X → X' → ℝ
  Q : X' → X → ℝ
  curl : H → E → ℝ
  absB : AbsBound B
  absB' : AbsBound B'
  absI : AbsBound I
  absI' : AbsBound I'
  absT : AbsBound T
  absD : AbsBound D
  absD' : AbsBound D'
  absP : AbsBound P
  absQ : AbsBound Q
  absCurl : AbsBound curl
  inv : I ⬝ B = kerOne
  inv' : I' ⬝ B' = kerOne
  edge : Tᵀ ⬝ D = D' ⬝ Q
  edge' : T ⬝ (B' ⬝ D') = B ⬝ (D ⬝ P)
  normal : D'ᵀ ⬝ (B' ⬝ D') + Q ⬝ P = kerOne
  curl_zero : curl ⬝ D = 0

namespace LiftData

variable {E E' X X' H : Type} (d : LiftData E E' X X' H)

@[expose] def U : E' → E' → ℝ :=
  d.I' - d.Tᵀ ⬝ (d.I ⬝ d.T) - d.D' ⬝ d.D'ᵀ

@[expose] def W : H → E' → ℝ := d.curl ⬝ (d.I ⬝ (d.T ⬝ d.B'))

theorem U_zero : d.U ⬝ (d.B' ⬝ d.D') = 0 := by
  let V := d.B' ⬝ d.D'
  let K := d.D'ᵀ ⬝ V
  have hV := (d.absB'.mul d.absD').2
  have hK := (d.absD'.transpose.mul hV).2
  have hIT := (d.absI.mul d.absT).2
  have hTIT := (d.absT.transpose.mul hIT).2
  have hDD := (d.absD'.mul d.absD'.transpose).2
  have h₁ : d.I' ⬝ V = d.D' := by
    dsimp only [V]
    rw [← kerMul_assoc d.absI' d.absB' d.absD', d.inv', kerMul_one_left]
  have h₂ : (d.Tᵀ ⬝ (d.I ⬝ d.T)) ⬝ V = d.D' ⬝ (d.Q ⬝ d.P) := by
    rw [kerMul_assoc d.absT.transpose hIT hV,
      kerMul_assoc d.absI d.absT hV]
    rw [d.edge', ← kerMul_assoc d.absI d.absB (d.absD.mul d.absP).2,
      d.inv, kerMul_one_left, ← kerMul_assoc d.absT.transpose d.absD d.absP,
      d.edge, kerMul_assoc d.absD' d.absQ d.absP]
  have h₃ : (d.D' ⬝ d.D'ᵀ) ⬝ V = d.D' ⬝ K :=
    kerMul_assoc d.absD' d.absD'.transpose hV
  have he : d.D' ⬝ K + d.D' ⬝ (d.Q ⬝ d.P) = d.D' := by
    have he' : K + d.Q ⬝ d.P = kerOne := d.normal
    rw [← show d.D' ⬝ (K + d.Q ⬝ d.P) =
      d.D' ⬝ K + d.D' ⬝ (d.Q ⬝ d.P) from
        kerMul_add_right d.absD' hK (d.absQ.mul d.absP).2, he', kerMul_one_right]
  change (d.I' - d.Tᵀ ⬝ (d.I ⬝ d.T) - d.D' ⬝ d.D'ᵀ) ⬝ V = 0
  rw [kernel_sub_mul (abs_sub d.absI' hTIT) hDD hV,
    kernel_sub_mul d.absI' hTIT hV, h₁, h₂, h₃, sub_sub]
  exact sub_eq_zero.mpr (by rw [add_comm, he])

theorem W_zero : d.W ⬝ d.D' = 0 := by
  dsimp only [W]
  have hTB := (d.absT.mul d.absB').2
  rw [kerMul_assoc d.absCurl (d.absI.mul hTB).2 d.absD',
    kerMul_assoc d.absI hTB d.absD',
    kerMul_assoc d.absT d.absB' d.absD', d.edge',
    ← kerMul_assoc d.absI d.absB (d.absD.mul d.absP).2, d.inv,
    kerMul_one_left, ← kerMul_assoc d.absCurl d.absD d.absP, d.curl_zero,
    kernel_zero_mul]

end LiftData

end

end SigmaModel.ObsIsometry
