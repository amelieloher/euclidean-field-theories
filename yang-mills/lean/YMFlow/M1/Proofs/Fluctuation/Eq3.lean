module

public import YMFlow.M1.Proofs.Fluctuation.Eq2
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Torus.Torus06

/-!
# The symbol equation `Π ĝ = Π B̂ - Π S ĝ` for `g = K'B` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)

/-- The hypotheses on the construction and on `K` used for the symbols. -/
structure SymbHyp (p : BlockParams) (K : Kern) : Prop where
  odd : Odd p.b
  grad : TbGrad p
  L1 : _root_.YMFlow.Facts.Fourier.L1Stmt
  TI : K.TransInv
  leg : ∀ q ∈ kbox, q ≠ 0 → K.transInv q * K.symbolK q = piK q
  pw : Symbols.PlaneWave p.b p.r 1
  proj : Symbols.Proj p.b p.r 1

include G in
theorem alias_term (H : SymbHyp p K) (B : Field ℤ ℝ) (hB : Memℓ2 B) (hB1 : L1 B)
    {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) {z : Pt ℤ} (hz : z ∈ centredCube p.b) :
    piK k *ᵥ (That p.b p.r 1 (realK (fineMom p.b 1 k z)) *ᵥ
        fourierField ⇑(D.jB B hB) (fineMom p.b 1 k z)) =
      piK k *ᵥ ((That p.b p.r 1 (realK (fineMom p.b 1 k z)) * K.transInv (fineMom p.b 1 k z) *
        (That p.b p.r 1 (realK (fineMom p.b 1 k z)))ᴴ) *ᵥ fourierField ⇑(D.res B hB) k) := by
  set q := fineMom p.b 1 k z
  have hP := H.proj q
  rw [smul_fineMom' H.odd, Lib.Taylor.piK_add_int] at hP
  have hq := fineMom_mem H.odd hk hz
  have hq0 := fineMom_ne H.odd hk hk0 z
  have h1 := D.pij G H.grad H.L1 H.TI H.leg B hB hB1 q hq hq0
  rw [fourier_Tt_fine H.odd p.r H.pw (D.L1_res B hB hB1)] at h1
  rw [mulVec_mulVec, ← hP, ← mulVec_mulVec, ← mulVec_mulVec, h1]
  simp only [mulVec_mulVec, Matrix.mul_assoc]
  rfl

include G in
theorem symbol_eq (H : SymbHyp p K) (B : Field ℤ ℝ) (hB : Memℓ2 B) (hB1 : L1 B)
    {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    piK k *ᵥ fourierField ⇑(D.res B hB) k = piK k *ᵥ fourierField B k -
      piK k *ᵥ (conjSymbol p.b p.r 1 K.transInv k *ᵥ fourierField ⇑(D.res B hB) k) := by
  set X := ⇑(D.jB B hB)
  have hX := D.L1_jB B hB hB1
  have hTX : L1 ((Tker p.b p.r).act X) := by
    rw [act_eq_kact]; exact L1.kact (Tker_row _ _) (Tker_col D.hb _) hX
  have hχ := L1.chiP p D.hb hX
  have hgr : L1 (grad (chiP p X)) := L1.grad hχ
  have e1 : fourierField ⇑(D.res B hB) k = fourierField B k -
      fourierField ((Tker p.b p.r).act X) k - fourierField (grad (chiP p X)) k := by
    rw [D.res_split B hB, Lib.Torus.fourierField_sub _ _ (hB1.sub hTX) hgr,
      Lib.Torus.fourierField_sub _ _ hB1 hTX]
  have e2 : piK k *ᵥ fourierField (grad (chiP p X)) k = 0 := by
    have : fourierField (grad (chiP p X)) k = fourierPt (chiP p X) k • hvec k := by
      funext i
      rw [fourier_grad _ hχ, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [this, mulVec_smul, piK, Lib.Torus.piOf_mulVec_self, smul_zero]
  have e3 : fourierField ((Tker p.b p.r).act X) k = ((p.b : ℂ) ^ 4)⁻¹ • ∑ z ∈ centredCube p.b,
      That p.b p.r 1 (realK (fineMom p.b 1 k z)) *ᵥ fourierField X (fineMom p.b 1 k z) := by
    funext i
    rw [fourier_T H.odd p.r H.pw hX, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have e4 : piK k *ᵥ fourierField ⇑(D.res B hB) k =
      piK k *ᵥ fourierField B k - piK k *ᵥ fourierField ((Tker p.b p.r).act X) k := by
    conv_lhs => rw [e1]
    rw [mulVec_sub, mulVec_sub, e2, sub_zero]
  rw [e4, e3, mulVec_smul, mulVec_sum]
  congr 1
  rw [conjSymbol, ellC_one, pow_one, smul_mulVec, sum_mulVec', mulVec_smul, mulVec_sum]
  congr 1
  exact Finset.sum_congr rfl fun z hz => D.alias_term G H B hB hB1 hk hk0 hz

end Setup

end YMFlow.M1.Fluctuation
