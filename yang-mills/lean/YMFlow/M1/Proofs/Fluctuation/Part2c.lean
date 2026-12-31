module

public import YMFlow.M1.Proofs.Fluctuation.Planch
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Torus.Torus13

/-!
# Statement 4.9(ii): `K'` is of the class (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)

theorem prime_colB : Lib.Misc.RowB (Lib.Misc.ktr (K.prime p)) D.CK' :=
  Lib.Misc.colB_of_wnorm le_rfl D.CK'_nonneg D.prime_wnorm0

include D G in
theorem partII_class (H : SymbHyp p K) {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν)
    (hK : InClass η ν K) (hL : _root_.YMFlow.Legendre.Stmt) {cG CG : ℝ} (hcG : 0 < cG)
    (hCG : 0 < CG) (hG : Symbols.Green p.b p.r 1 cG CG) {c : ℝ} (hc : 0 < c)
    (h1 : c ≤ D.a / 2) (h2 : c * D.CK' ≤ 1) (h3 : c * (16 + η⁻¹ * CG) ≤ 1)
    (h4 : c * (η⁻¹ + 1) ≤ cG) : InClass c c (K.prime p) := by
  have hTI := D.prime_TI G H
  have hP : 0 < 16 + η⁻¹ * CG := by positivity
  have hQ : 0 < η⁻¹ + 1 := by positivity
  have hb := fun {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) (x : Dir → ℂ) =>
    D.symb_prime_bounds G H hη hν hK hL hcG hCG hG hk hk0 x
  refine ⟨prime_symm p K, hTI, (D.prime_wnorm h1).trans (ENNReal.ofReal_le_ofReal ?_),
    fun A => ?_⟩
  · show D.CK' ≤ c⁻¹
    calc D.CK' = c⁻¹ * (c * D.CK') := by field_simp
      _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hc.le)
      _ = c⁻¹ := mul_one _
  have hcs : 0 ≤ curlSq A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have m1 := quad_mono H.L1 (Y₁ := curlKern) (Y₂ := K.prime p) (c := (16 + η⁻¹ * CG)⁻¹)
    curlKern_transInv curl_row curl_col hTI D.prime_row D.prime_colB (fun k hk hk0 x => by
      rw [Lib.Torus.symbolK_curl, Lib.Torus.qf_K0 (Lib.Misc.hvec_ne_zero hk hk0), inv_mul_le_iff₀ hP]
      exact (hb hk hk0 x).2) A
  have m2 := quad_mono H.L1 (Y₁ := K.prime p) (Y₂ := curlKern) (c := cG / (η⁻¹ + 1))
    hTI D.prime_row D.prime_colB curlKern_transInv curl_row curl_col (fun k hk hk0 x => by
      rw [Lib.Torus.symbolK_curl, Lib.Torus.qf_K0 (Lib.Misc.hvec_ne_zero hk hk0)]
      exact (hb hk hk0 x).1) A
  rw [curlKern_quad] at m1 m2
  have c1 : c ≤ (16 + η⁻¹ * CG)⁻¹ := by
    rw [le_inv_comm₀ hc hP]
    calc 16 + η⁻¹ * CG = c⁻¹ * (c * (16 + η⁻¹ * CG)) := by field_simp
      _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hc.le)
      _ = c⁻¹ := mul_one _
  have c2 : c ≤ cG / (η⁻¹ + 1) := (le_div_iff₀ hQ).2 h4
  have lo : c * curlSq A ≤ (K.prime p).quad A :=
    (mul_le_mul_of_nonneg_right c1 hcs).trans m1
  refine ⟨lo, ?_⟩
  have hq : 0 ≤ (K.prime p).quad A := (mul_nonneg hc.le hcs).trans lo
  have : c * (K.prime p).quad A ≤ curlSq A := (mul_le_mul_of_nonneg_right c2 hq).trans m2
  calc (K.prime p).quad A = c⁻¹ * (c * (K.prime p).quad A) := by field_simp
    _ ≤ c⁻¹ * curlSq A := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hc.le)

end Setup

end YMFlow.M1.Fluctuation
