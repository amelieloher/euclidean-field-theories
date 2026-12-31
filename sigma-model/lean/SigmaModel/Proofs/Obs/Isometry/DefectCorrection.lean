module

public import SigmaModel.Proofs.Obs.Isometry.DefectAlgebra

/-!
# The corrected transverse defect and its square-root factor
(Isometry, L996–L1009).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

noncomputable section

@[expose] def correction {E H : Type} (J : E → E → ℝ) (C : H → E → ℝ) :
    E → E → ℝ := J ⬝ (Cᵀ ⬝ (C ⬝ J))

theorem correction_abs {E H : Type} {J : E → E → ℝ} {C : H → E → ℝ}
    (hJ : AbsBound J) (hC : AbsBound C) : AbsBound (correction J C) :=
  (hJ.mul (hC.transpose.mul (hC.mul hJ).2).2).2

theorem correction_sandwich {E H : Type} {J B : E → E → ℝ} {C : H → E → ℝ}
    (hJ : AbsBound J) (hB : AbsBound B) (hC : AbsBound C)
    (hl : B ⬝ J = kerOne) (hr : J ⬝ B = kerOne) :
    B ⬝ (correction J C ⬝ B) = Cᵀ ⬝ C := by
  let R := Cᵀ ⬝ (C ⬝ J)
  have hR := (hC.transpose.mul (hC.mul hJ).2).2
  change B ⬝ ((J ⬝ R) ⬝ B) = _
  rw [kerMul_assoc hJ hR hB, ← kerMul_assoc hB hJ (hR.mul hB).2, hl,
    kerMul_one_left]
  rw [kerMul_assoc hC.transpose (hC.mul hJ).2 hB,
    kerMul_assoc hC hJ hB, hr, kerMul_one_right]

theorem fine_correction_sandwich {E E' H : Type} {I : E → E → ℝ}
    {B : E' → E' → ℝ} {T : E → E' → ℝ} {C : H → E → ℝ}
    (hI : AbsBound I) (hB : AbsBound B) (hT : AbsBound T) (hC : AbsBound C)
    (hi : Iᵀ = I) (hb : Bᵀ = B) :
    B ⬝ ((Tᵀ ⬝ (correction I C ⬝ T)) ⬝ B) =
      (C ⬝ (I ⬝ (T ⬝ B)))ᵀ ⬝ (C ⬝ (I ⬝ (T ⬝ B))) := by
  let L := T ⬝ B
  have hL := (hT.mul hB).2
  have hIL := (hI.mul hL).2
  have hcor := correction_abs hI hC
  rw [kerMul_assoc hT.transpose (hcor.mul hT).2 hB,
    kerMul_assoc hcor hT hB]
  change B ⬝ (Tᵀ ⬝ (correction I C ⬝ L)) = _
  rw [← kerMul_assoc hB hT.transpose (hcor.mul hL).2, gram_product hC hIL,
    transpose_mul, hi]
  change (B ⬝ Tᵀ) ⬝ (correction I C ⬝ L) =
    (Lᵀ ⬝ I) ⬝ ((Cᵀ ⬝ C) ⬝ (I ⬝ L))
  have he : Lᵀ = B ⬝ Tᵀ := by dsimp only [L]; rw [transpose_mul, hb]
  rw [← he]
  have hCC := (hC.transpose.mul hC).2
  rw [kerMul_assoc hL.transpose hI (hCC.mul hIL).2]
  congr 1
  dsimp only [correction]
  rw [kerMul_assoc hI (hC.transpose.mul (hC.mul hI).2).2 hL,
    kerMul_assoc hC.transpose (hC.mul hI).2 hL, kerMul_assoc hC hI hL,
    ← kerMul_assoc hC.transpose hC hIL]

theorem corrected_defect {E E' H H' X' : Type}
    {I : E → E → ℝ} {I' B : E' → E' → ℝ} {T : E → E' → ℝ}
    {C : H → E → ℝ} {C' : H' → E' → ℝ} {D : E' → X' → ℝ}
    (hI : AbsBound I) (hI' : AbsBound I') (hB : AbsBound B) (hT : AbsBound T)
    (hC : AbsBound C) (hC' : AbsBound C') (hD : AbsBound D)
    (hi : Iᵀ = I) (hb : Bᵀ = B) (hl : B ⬝ I' = kerOne) (hr : I' ⬝ B = kerOne)
    (lam lam' : ℝ) :
    let U := I' - (Tᵀ ⬝ (I ⬝ T)) - D ⬝ Dᵀ
    let U' := I' + lam' • correction I' C' -
      Tᵀ ⬝ ((I + lam • correction I C) ⬝ T) - D ⬝ Dᵀ
    let W := C ⬝ (I ⬝ (T ⬝ B))
    B ⬝ (U' ⬝ B) = B ⬝ (U ⬝ B) + lam' • (C'ᵀ ⬝ C') - lam • (Wᵀ ⬝ W) := by
  let P := correction I C
  let P' := correction I' C'
  have hP := correction_abs hI hC
  have hP' := correction_abs hI' hC'
  have hTIT := (hT.transpose.mul (hI.mul hT).2).2
  have hTPT := (hT.transpose.mul (hP.mul hT).2).2
  have hDD := (hD.mul hD.transpose).2
  have hU := abs_sub (abs_sub hI' hTIT) hDD
  let U := I' - Tᵀ ⬝ (I ⬝ T) - D ⬝ Dᵀ
  let W := C ⬝ (I ⬝ (T ⬝ B))
  have hsplit : I' + lam' • P' - Tᵀ ⬝ ((I + lam • P) ⬝ T) - D ⬝ Dᵀ =
      U + lam' • P' - lam • (Tᵀ ⬝ (P ⬝ T)) := by
    have he₀ : (I + lam • P) ⬝ T = I ⬝ T + lam • (P ⬝ T) := by
      rw [show I + lam • P = fun x y => I x y + (lam • P) x y from rfl,
        kerMul_add_left hI (abs_smul hP lam) hT]
      change I ⬝ T + (lam • P) ⬝ T = _
      rw [kernel_smul_mul]
    rw [he₀]
    have he₁ : Tᵀ ⬝ (I ⬝ T + lam • (P ⬝ T)) =
        Tᵀ ⬝ (I ⬝ T) + lam • (Tᵀ ⬝ (P ⬝ T)) := by
      rw [show I ⬝ T + lam • (P ⬝ T) =
        fun x y => kerMul I T x y + (lam • kerMul P T) x y from rfl,
        kerMul_add_right hT.transpose (hI.mul hT).2 (abs_smul (hP.mul hT).2 lam)]
      change Tᵀ ⬝ (I ⬝ T) + Tᵀ ⬝ (lam • (P ⬝ T)) = _
      rw [kernel_mul_smul]
    rw [he₁]
    dsimp only [U]
    abel
  change B ⬝ ((I' + lam' • P' - Tᵀ ⬝ ((I + lam • P) ⬝ T) - D ⬝ Dᵀ) ⬝ B) =
    B ⬝ (U ⬝ B) + lam' • (C'ᵀ ⬝ C') - lam • (Wᵀ ⬝ W)
  rw [hsplit]
  have hss := sandwich_sub hB (hU.add (abs_smul hP' lam')) (abs_smul hTPT lam)
  rw [hb] at hss
  change B ⬝ ((U + lam' • P' - lam • (Tᵀ ⬝ (P ⬝ T))) ⬝ B) =
    B ⬝ ((U + lam' • P') ⬝ B) - B ⬝ ((lam • (Tᵀ ⬝ (P ⬝ T))) ⬝ B) at hss
  rw [hss]
  have he : B ⬝ ((U + lam' • P') ⬝ B) =
      B ⬝ (U ⬝ B) + lam' • (B ⬝ (P' ⬝ B)) := by
    rw [show U + lam' • P' = fun x y => U x y + (lam' • P') x y from rfl,
      kerMul_add_left hU (abs_smul hP' lam') hB]
    change B ⬝ ((U ⬝ B) + (lam' • P') ⬝ B) = _
    rw [kernel_smul_mul, show U ⬝ B + lam' • (P' ⬝ B) =
      fun x y => kerMul U B x y + (lam' • kerMul P' B) x y from rfl,
      kerMul_add_right hB (hU.mul hB).2 (abs_smul (hP'.mul hB).2 lam')]
    rw [kernel_mul_smul]
    rfl
  rw [he, kernel_smul_mul, kernel_mul_smul, correction_sandwich hI' hB hC' hl hr,
    fine_correction_sandwich hI hB hT hC hi hb]

/-- Restoring the inverse factors on the two sides of the coarse curl
factorization gives the defect factor used in the completion algebra. -/
theorem defect_factor {E H : Type}
    {B J U : E → E → ℝ} {C : H → E → ℝ} {S : H → H → ℝ}
    (hB : AbsBound B) (hJ : AbsBound J) (hU : AbsBound U)
    (hC : AbsBound C) (hS : AbsBound S) (hj : Jᵀ = J)
    (hl : J ⬝ B = kerOne) (hr : B ⬝ J = kerOne)
    (he : B ⬝ (U ⬝ B) = Cᵀ ⬝ ((Sᵀ ⬝ S) ⬝ C)) :
    (S ⬝ (C ⬝ J))ᵀ ⬝ (S ⬝ (C ⬝ J)) = U := by
  have hCJ := (hC.mul hJ).2
  rw [gram_product hS hCJ, transpose_mul, hj]
  have hSS := (hS.transpose.mul hS).2
  rw [kerMul_assoc hJ hC.transpose (hSS.mul hCJ).2,
    ← kerMul_assoc hSS hC hJ,
    ← kerMul_assoc hC.transpose (hSS.mul hC).2 hJ, ← he,
    ← kerMul_assoc hJ (hB.mul (hU.mul hB).2).2 hJ,
    ← kerMul_assoc hJ hB (hU.mul hB).2, hl, kerMul_one_left,
    kerMul_assoc hU hB hJ, hr, kerMul_one_right]

end

end SigmaModel.ObsIsometry
