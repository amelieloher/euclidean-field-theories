module

public import YMFlow.Paper.Defs.HS

/-!
# x.cubeproblem: the parts which read no analysis

`cgm_{*,m} ≤ cgm^D_{m,R}` (13:131, "Since $\fd_R$ is a subspace"): the infimum over the smaller set is the
larger; and (e.dualdifference) (13:132-134) as an identity of real numbers once `cgm_{*,m}` is a nonzero
real (completing the square).
-/

public section

namespace YMFlow.M456.Proofs.CubeProblem

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `cgm_{*,m} ≤ cgm^D_{m,R}`: every admissible field of `leastEnergyIn` is admissible for
`leastEnergy`. -/
theorem cgmStar_le_cgmDir (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ) :
    F.cgmStar m hm ≤ F.cgmDir m hm R := by
  unfold Flow.cgmStar Flow.cgmDir leastEnergy leastEnergyIn HS.leastEnergy HS.leastEnergyIn
  exact le_iInf₂ fun X hX => iInf₂_le X ⟨hX.1, hX.2.2.2⟩

/-- Completing the square: `2(½Du² + v²/(2s) - uv) = (D - s)u² + s⁻¹(v - su)²` for `s ≠ 0`. -/
theorem two_mul_defect (D s u v : ℝ) (hs : s ≠ 0) :
    2 * ((1 / 2) * D * u ^ 2 + v ^ 2 / (2 * s) - u * v) =
      (D - s) * u ^ 2 + s⁻¹ * (v - s * u) ^ 2 := by
  field_simp
  ring

/-- (e.dualdifference) (13:132-134), when `cgm_{*,m}` is a nonzero real. -/
theorem jdefect_eq (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ)
    (hs : (F.cgmStar m hm).toReal ≠ 0) (u v : ℝ) :
    2 * F.Jdefect m hm R u v =
      ((F.cgmDir m hm R).toReal - (F.cgmStar m hm).toReal) * u ^ 2 +
        ((F.cgmStar m hm).toReal)⁻¹ * (v - (F.cgmStar m hm).toReal * u) ^ 2 := by
  unfold Flow.Jdefect Flow.nuDir Flow.nuStar
  exact two_mul_defect _ _ u v hs

end YMFlow.M456.Proofs.CubeProblem
