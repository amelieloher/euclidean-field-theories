module

public import YMFlow.M2.Proofs.ScalingAll.SymJ
public import YMFlow.M2.Proofs.ScalingAll.Four.Mn
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc17
import YMFlow.Lib.Misc.Misc30
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Torus.Torus03
import YMFlow.Lib.Torus.Torus06

/-!
# The symbol bound for `J^*k`

`|K̂(u)| ≤ E|h(u)|²` and `|C_m(q)| ≤ D|h(q)|⁻²` on `[-π,π]⁴` (KmAll `Body`), `|C_mᴴ k̂ C_m| ≤ 16D²B` when
`|k̂| ≤ B|h|⁴`, the bound of (e.conj) (Symbols `Conj`), and the extension from a.e. to everywhere give
`|(J^*k)^(u)| ≤ C ℓ⁻² B |h(u)|⁴` for every real `u`.
-/

public section

noncomputable section

open MeasureTheory Complex Matrix

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

theorem hsq_shift (k : Dir → ℝ) (z : Pt ℤ) : hsq (Lib.Torus.shiftK k z) = hsq k := by
  unfold hsq; rw [Lib.Torus.hvec_shift]

/-- `E = 3 + 16 C (π²/4)²`. -/
def symE (C : ℝ) : ℝ := 3 + C * (Real.pi ^ 2 / 4) ^ 2 * 16

/-- `D = 64 (1 + 16 C)`. -/
def symD (C : ℝ) : ℝ := 64 * (1 + 16 * C)

theorem body_symbol_le {c ν C : ℝ} {K : Kern} {G : (Dir → ℝ) → Matrix Dir Dir ℂ}
    (hB : M2.KmAll.Body c ν C K G) (hC : 0 ≤ C) {q : Dir → ℝ} (hq : q ∈ kbox) :
    mnorm (K.symbolK q) ≤ symE C * hsq q := by
  have h1 := (hB.2.2.2.1 q).2.2
  have h2 := Lib.Torus.mnorm_symbolK0_le q
  have h3 := kEuc4_le_hsq2 hq
  have h4 := Lib.Misc.hsq_le q
  have h0 := Lib.Misc.hsq_nonneg q
  have e : K.symbolK q = (K.symbolK q - symbolK0 q) + symbolK0 q := by abel
  have h5 : mnorm (K.symbolK q) ≤ C * kEuc q ^ 4 + 3 * hsq q := by
    rw [e]; exact (Lib.Misc.mnorm_add _ _).trans (add_le_add h1 h2)
  have h6 : C * kEuc q ^ 4 ≤ C * (Real.pi ^ 2 / 4) ^ 2 * 16 * hsq q := by
    have : hsq q ^ 2 ≤ 16 * hsq q := by nlinarith
    calc C * kEuc q ^ 4 ≤ C * ((Real.pi ^ 2 / 4) ^ 2 * hsq q ^ 2) := mul_le_mul_of_nonneg_left h3 hC
      _ ≤ C * ((Real.pi ^ 2 / 4) ^ 2 * (16 * hsq q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) hC
      _ = _ := by ring
  unfold symE
  linarith

theorem body_transInv_le {c ν C : ℝ} {K : Kern} {G : (Dir → ℝ) → Matrix Dir Dir ℂ}
    (hB : M2.KmAll.Body c ν C K G) (hC : 0 ≤ C) {q : Dir → ℝ} (hq0 : hsq q ≠ 0) :
    mnorm (K.transInv q) ≤ symD C / hsq q := by
  obtain ⟨e1, -, -, h1⟩ := hB.1 q hq0
  have hpos : 0 < hsq q := lt_of_le_of_ne (Lib.Misc.hsq_nonneg q) (Ne.symm hq0)
  have h16 := Lib.Misc.hsq_le q
  have hG : mnorm (G q) ≤ (1 + 16 * C) / hsq q := by
    have e : G q = (G q - ((hsq q : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) +
        ((hsq q : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ) := by abel
    have h2 := Lib.Misc.mnorm_smul_one_le ((hsq q : ℂ)⁻¹)
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at h2
    have h3 : C ≤ 16 * C / hsq q := by
      rw [le_div_iff₀ hpos]; nlinarith
    rw [e]
    refine (Lib.Misc.mnorm_add _ _).trans ?_
    rw [add_div, div_eq_mul_inv 1, one_mul]
    linarith
  have hP := Lib.Misc.mnorm_piK_le q
  rw [e1]
  refine (Lib.Misc.mnorm_mul3_le _ _ _).trans ?_
  have := Lib.Torus.mnorm_nonneg (piK q)
  have := Lib.Torus.mnorm_nonneg (G q)
  calc 16 * mnorm (piK q) * mnorm (G q) * mnorm (piK q) ≤ 16 * 2 * ((1 + 16 * C) / hsq q) * 2 := by
        gcongr
    _ = symD C / hsq q := by unfold symD; ring

theorem symD_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ symD C := by unfold symD; positivity

theorem symE_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ symE C := by unfold symE; positivity

/-- `|C_mᴴ k̂ C_m| ≤ 16 D² B` on `[-π,π]⁴` when `|k̂| ≤ B|h|⁴`. -/
theorem Y_le {c ν C : ℝ} {Km : Kern} {G : (Dir → ℝ) → Matrix Dir Dir ℂ}
    (hB : M2.KmAll.Body c ν C Km G) (hC : 0 ≤ C) {k : Kern} {Bk : ℝ} (hBk : 0 ≤ Bk)
    (hk : ∀ q ∈ kbox, mnorm (k.symbolK q) ≤ Bk * hsq q ^ 2) (q : Dir → ℝ) (hq : q ∈ kbox) :
    mnorm ((Km.transInv q)ᴴ * k.symbolK q * Km.transInv q) ≤ 16 * symD C ^ 2 * Bk := by
  refine (Lib.Misc.mnorm_mul3_le _ _ _).trans ?_
  have hD := symD_nonneg hC
  have hct := Lib.Misc.mnorm_ct (Km.transInv q)
  have hn1 := Lib.Torus.mnorm_nonneg (Km.transInv q)ᴴ
  have hn2 := Lib.Torus.mnorm_nonneg (k.symbolK q)
  have hn3 := Lib.Torus.mnorm_nonneg (Km.transInv q)
  by_cases h0 : hsq q = 0
  · have : mnorm (k.symbolK q) ≤ 0 := by simpa [h0] using hk q hq
    have : mnorm (k.symbolK q) = 0 := le_antisymm this hn2
    rw [this]; simp only [mul_zero, zero_mul]; positivity
  · have hpos : 0 < hsq q := lt_of_le_of_ne (Lib.Misc.hsq_nonneg q) (Ne.symm h0)
    have hT := body_transInv_le hB hC h0
    have hk' := hk q hq
    calc 16 * mnorm (Km.transInv q)ᴴ * mnorm (k.symbolK q) * mnorm (Km.transInv q)
        ≤ 16 * (symD C / hsq q) * (Bk * hsq q ^ 2) * (symD C / hsq q) := by
          gcongr
          exact hct.trans hT
      _ = 16 * symD C ^ 2 * Bk := by field_simp

theorem inv_pow_two_mul (b : ℝ) (j : ℕ) : ((b ^ j)⁻¹) ^ 2 = (b⁻¹) ^ (2 * j) := by
  rw [← inv_pow, ← pow_mul, mul_comm]

/-- **The symbol bound for `J^*k`**: `|(J^*k)^(u)| ≤ D ℓ⁻² B |h(u)|⁴` for every real `u`. -/
theorem pk_symbol_le {p : BlockParams} (hb : Odd p.b) {c C c1 ν1 C1 c2 ν2 C2 Cc : ℝ} (hc : 0 < c)
    {Km Kmj J : Kern} {j : ℕ} {G G' : (Dir → ℝ) → Matrix Dir Dir ℂ}
    (hBody : M2.KmAll.Body c1 ν1 C1 Km G) (hC1 : 0 ≤ C1) (hBody' : M2.KmAll.Body c2 ν2 C2 Kmj G')
    (hC2 : 0 ≤ C2) (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) (hConj : Symbols.Conj p.b p.r j Cc)
    (hCc : 0 ≤ Cc) {k : Kern} (hTI : k.TransInv) {R : ℝ} (hk : Lib.Series.ColB k R)
    (hrow : ∀ e, Summable fun e' => |k e e'|)
    (hproj : ∀ q, hvec q ≠ 0 → k.symbolK q = piK q * k.symbolK q * piK q)
    (hsum : ∀ i i', Summable fun z : Pt ℤ => |pk J k (0, i) (z, i')|)
    {Bk : ℝ} (hBk : 0 ≤ Bk) (hkB : ∀ q ∈ kbox, mnorm (k.symbolK q) ≤ Bk * hsq q ^ 2) (u : Dir → ℝ) :
    mnorm ((pk J k).symbolK u) ≤
      256 * symE C2 ^ 2 * symD C1 ^ 2 * Cc * ((p.b : ℝ)⁻¹) ^ (2 * j) * Bk * hsq u ^ 2 := by
  have hE := symE_nonneg hC2
  have hDn := symD_nonneg hC1
  have hbinv : 0 ≤ ((p.b : ℝ)⁻¹) ^ (2 * j) := by positivity
  refine Lib.Misc.mnorm_le (by have := Lib.Misc.hsq_nonneg u; positivity) fun i i' => ?_
  refine (symbol_pk hb hc hBody hB hTI hk hrow hproj i i' (hsum i i')).2
    (B := fun u => 256 * symE C2 ^ 2 * symD C1 ^ 2 * Cc * ((p.b : ℝ)⁻¹) ^ (2 * j) * Bk * hsq u ^ 2)
    (continuous_const.mul (Lib.Misc.continuous_hsq.pow 2)) (fun k z => by simp only [hsq_shift]) ?_ u
  filter_upwards [ae_kbox] with u hu
  refine (Lib.Misc.norm_entry_le_mnorm _ i i').trans ?_
  rw [Mfun_def]
  have hY := hConj.2 _ _ (Y_le hBody hC1 hBk hkB) u hu
  rw [inv_pow_two_mul] at hY
  have hK := body_symbol_le hBody' hC2 hu
  have hKc := (Lib.Misc.mnorm_ct (Kmj.symbolK u)).trans hK
  have h0 := Lib.Misc.hsq_nonneg u
  have hn1 := Lib.Torus.mnorm_nonneg (Kmj.symbolK u)ᴴ
  have hn2 := Lib.Torus.mnorm_nonneg (conjSymbol p.b p.r j
    (fun q => (Km.transInv q)ᴴ * k.symbolK q * Km.transInv q) u)
  have hn3 := Lib.Torus.mnorm_nonneg (Kmj.symbolK u)
  refine (Lib.Misc.mnorm_mul3_le _ _ _).trans ?_
  calc 16 * mnorm (Kmj.symbolK u)ᴴ * mnorm (conjSymbol p.b p.r j
        (fun q => (Km.transInv q)ᴴ * k.symbolK q * Km.transInv q) u) * mnorm (Kmj.symbolK u)
      ≤ 16 * (symE C2 * hsq u) * (Cc * ((p.b : ℝ)⁻¹) ^ (2 * j) * (16 * symD C1 ^ 2 * Bk)) *
          (symE C2 * hsq u) := by gcongr
    _ = _ := by ring

end YMFlow.M2.Proofs.ScalingAll
