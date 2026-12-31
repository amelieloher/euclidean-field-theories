module

public import YMFlow.M1.Proofs.Fluctuation.Eq3
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus06

/-!
# Statement 4.9(ii), the transverse inverse of `K'` (helper of Fluctuation)

`C_{K'}(k) = Π(k)(1 + S(k))Π(k)` with `S` the conjugated symbol of `C_K`, by uniqueness of the
transverse inverse: `K̂'h = 0`, `h*K̂' = 0` and `Π(1+S)Π K̂' = Π` (the symbol equation on unit fields).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)

/-- The bound of the rows of `K'`. -/
def CK' : ℝ := 1 + D.CP * (4 * Lib.SUChart.expSum (D.a / 2))

theorem CK'_nonneg : 0 ≤ D.CK' := by
  unfold CK'; have := D.CP_nonneg; have := Lib.SUChart.expSum_nonneg (D.a / 2); positivity

theorem prime_wnorm0 : (K.prime p).wnorm 0 ≤ ENNReal.ofReal D.CK' :=
  D.prime_wnorm (by linarith [D.ha])

include D in
theorem prime_wnorm0_ne : (K.prime p).wnorm 0 ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top D.prime_wnorm0

theorem prime_row : Lib.Misc.RowB (K.prime p) D.CK' := Lib.Misc.rowB_of_wnorm le_rfl D.CK'_nonneg D.prime_wnorm0

include D G in
theorem prime_TI (H : SymbHyp p K) : (K.prime p).TransInv := prime_transInv G H.TI p D.hb H.grad

include D G in
theorem prime_hvec (H : SymbHyp p K) (k : Dir → ℝ) : (K.prime p).symbolK k *ᵥ hvec k = 0 :=
  Lib.Torus.symbolK_mulVec_hvec D.prime_wnorm0_ne (D.prime_TI G H) (D.prime_vog G H.grad) k

include D G in
theorem prime_herm (H : SymbHyp p K) (k : Dir → ℝ) : ((K.prime p).symbolK k).IsHermitian :=
  Lib.Torus.symbolK_herm (prime_symm p K) (D.prime_TI G H) k

include D G in
theorem hvec_prime (H : SymbHyp p K) (k : Dir → ℝ) : star (hvec k) ᵥ* (K.prime p).symbolK k = 0 := by
  have h := congrArg star (D.prime_hvec G H k)
  rw [star_mulVec, (D.prime_herm G H k).eq, star_zero] at h
  exact h

include G in
/-- The column `i` of `K̂'(k)` is the transform of `K'1_{(0,i)}`. -/
theorem prime_col (H : SymbHyp p K) (k : Dir → ℝ) (i : Dir) :
    (K.prime p).symbolK k *ᵥ Pi.single i 1 =
      fourierField ⇑(D.res (unitField ((0 : Pt ℤ), i)) (memℓ2_unit' _)) k := by
  have hB1 : L1 (unitField ((0 : Pt ℤ), i)) := by
    have : unitField ((0 : Pt ℤ), i) = ⇑(Finsupp.single ((0 : Pt ℤ), i) (1 : ℝ)) := by
      rw [Finsupp.single_eq_pi_single]; rfl
    rw [this]; exact L1.finsupp _
  have hc := (H.L1 _ hB1).2.2 (K.prime p) (D.prime_TI G H) ⟨D.CK', D.prime_row⟩ k
  rw [D.act_prime _ (memℓ2_unit' _), fourier_unit0] at hc
  exact hc.symm

theorem matrix_ext_cols {M N : Matrix Dir Dir ℂ} (h : ∀ i, M *ᵥ Pi.single i 1 = N *ᵥ Pi.single i 1) :
    M = N := by
  ext a i
  have := congrFun (h i) a
  simpa [mulVec_single_one] using this

include D G in
/-- `Π(1+S)Π K̂' = Π`. -/
theorem prime_X0 (H : SymbHyp p K) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    piK k * (1 + conjSymbol p.b p.r 1 K.transInv k) * piK k * (K.prime p).symbolK k = piK k := by
  set Y := (K.prime p).symbolK k
  refine matrix_ext_cols fun i => ?_
  rw [← mulVec_mulVec, D.prime_col G H k i]
  set B := unitField ((0 : Pt ℤ), i)
  have hB1 : L1 B := by
    have : B = ⇑(Finsupp.single ((0 : Pt ℤ), i) (1 : ℝ)) := by
      rw [Finsupp.single_eq_pi_single]; rfl
    rw [this]; exact L1.finsupp _
  set g := fourierField ⇑(D.res B (memℓ2_unit' _)) k
  have horth : star (hvec k) ⬝ᵥ g = 0 := by
    rw [show g = Y *ᵥ Pi.single i 1 from (D.prime_col G H k i).symm, dotProduct_mulVec,
      D.hvec_prime G H k, zero_dotProduct]
  have hPg : piK k *ᵥ g = g := Lib.Misc.pi_mulVec_perp horth
  have heq := D.symbol_eq G H B (memℓ2_unit' _) hB1 hk hk0
  rw [fourier_unit0] at heq
  rw [← mulVec_mulVec, hPg, ← mulVec_mulVec, add_mulVec, one_mulVec, mulVec_add, heq]
  abel

include D G in
theorem partII_transInv (H : SymbHyp p K) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    (K.prime p).transInv k = piK k * (1 + conjSymbol p.b p.r 1 K.transInv k) * piK k := by
  have hh := Lib.Misc.hvec_ne_zero hk hk0
  symm
  refine Lib.Misc.transInv_of hh (D.prime_hvec G H k) (D.hvec_prime G H k) ?_ (D.prime_X0 G H hk hk0)
  rw [← mulVec_mulVec, piK, Lib.Torus.piOf_mulVec_self, mulVec_zero]

end Setup

end YMFlow.M1.Fluctuation
