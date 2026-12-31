module

public import YMFlow.M1.Proofs.Fluctuation.Cub4
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Torus.Torus01

/-!
# Statement 4.9(ii) for one kernel (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)

/-- The constant of the cubic bound on `[-π,π]⁴`. -/
def Ccub (η cG CG : ℝ) (b r : ℕ) : ℝ :=
  16 * ((η⁻¹ + 1) / cG) * (2 * Real.pi * (1 + 16 * CG) +
    256 * (2 ^ (4 * r) * b) ^ 2 * (η⁻¹ ^ 2 * Real.pi ^ 4) * (2 * b))

include D in
theorem cubic_out {k : Dir → ℝ} (hk : k ∉ kbox) :
    mnorm ((K.prime p).symbolK k - symbolK0 k) ≤ (D.CK' + 20) / Real.pi ^ 3 * kEuc k ^ 3 := by
  have hpi := Real.pi_pos
  have h1 := mnorm_symb_le D.prime_row D.CK'_nonneg k
  have h2 := Lib.Misc.mnorm_K0_le k
  have h3 := kEuc_gt hk
  have h4 : Real.pi ^ 3 ≤ kEuc k ^ 3 := pow_le_pow_left₀ hpi.le h3.le 3
  have h5 : 0 ≤ D.CK' + 20 := by linarith [D.CK'_nonneg]
  refine (Lib.Misc.mnorm_sub _ _).trans ?_
  calc _ ≤ D.CK' + 20 := add_le_add h1 h2
    _ = (D.CK' + 20) / Real.pi ^ 3 * Real.pi ^ 3 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

include D G in
theorem partII (H : SymbHyp p K) (hA : Symbols.Alias p.b p.r 1) {η ν : ℝ} (hη : 0 < η)
    (hν : 0 < ν) (hK : InClass η ν K) (hL : _root_.YMFlow.Legendre.Stmt) {cG CG : ℝ}
    (hcG : 0 < cG) (hCG : 0 < CG) (hG : Symbols.Green p.b p.r 1 cG CG) {c C : ℝ} (hc : 0 < c)
    (h1 : c ≤ D.a / 2) (h2 : c * D.CK' ≤ 1) (h3 : c * (16 + η⁻¹ * CG) ≤ 1)
    (h4 : c * (η⁻¹ + 1) ≤ cG) (hC1 : Ccub η cG CG p.b p.r ≤ C)
    (hC2 : (D.CK' + 20) / Real.pi ^ 3 ≤ C) : Fluctuation.PartII p η c C K := by
  refine ⟨fun k hk hk0 => D.partII_transInv G H hk hk0,
    D.partII_class G H hη hν hK hL hcG hCG hG hc h1 h2 h3 h4, fun hcub => ?_⟩
  refine extend_zero (cont_mnorm ((Lib.Torus.continuous_symbolK D.prime_wnorm0_ne).sub cont_K0))
    (continuous_const.mul (cont_kEuc.pow 3)) fun k hk0 => ?_
  have he := pow_nonneg (Lib.Misc.kEuc_nonneg k) 3
  by_cases hk : k ∈ kbox
  · exact (D.cubic_in G H hA hη hν hK hL hcG hCG hG hcub hk hk0).trans
      (mul_le_mul_of_nonneg_right hC1 he)
  · exact (D.cubic_out hk).trans (mul_le_mul_of_nonneg_right hC2 he)

end Setup

end YMFlow.M1.Fluctuation
