module

public import YMFlow.M2.Proofs.KmAll.Kern
public import YMFlow.M2.Proofs.KmAll.GRate
public import YMFlow.Paper.Defs.Coupling
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus08
import YMFlow.Lib.Torus.XU1

/-!
# KmAll: the hypotheses, the constants, and the clauses at every finite scale

`Hyp K` collects what is used of the five statements (Km, KmStrip, Symbols (e.conj), Analytic PartO,
Fluctuation). The constants of l.km: `c = min c_Km c_strip`, `ν = ν_strip/8`, and `C` a sum of the
constants of the clauses. `Hyp.body` is `Body` for `K_m`, `Hyp.ghat_rate'` the rate of `Ĝ_m`,
`Hyp.kmDomain` the domain `KmDomain`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.KmAll

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder ENNReal

/-- The data taken from the hypotheses. -/
structure Hyp {N : ℕ} {ε : ℝ} (K : Construction N ε) where
  cK : ℝ
  CK : ℝ
  cs : ℝ
  νs : ℝ
  Cs : ℝ
  CS : ℝ
  hcK : 0 < cK
  hCK : 0 < CK
  hcs : 0 < cs
  hcs1 : cs ≤ 1
  hνs : 0 < νs
  hCS : 0 < CS
  km : ∀ m : ℕ, (Kseq K.params m).SymInv ∧ (Kseq K.params m).HasMaxwell 1 ∧
    (∀ k : Dir → ℝ, k ≠ 0 →
      (cK : ℂ) • symbolK0 k ≤ (Kseq K.params m).symbolK k ∧
      (Kseq K.params m).symbolK k ≤ (CK : ℂ) • symbolK0 k ∧
      mnorm ((Kseq K.params m).symbolK k - symbolK0 k) ≤ CK * kEuc k ^ 4) ∧
    ∀ k : Dir → ℝ, hsq k ≠ 0 →
      (Kseq K.params m).transInv k = piK k * Ghat K.b K.r m (realK k) * piK k ∧
      (cK : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ Ghat K.b K.r m (realK k) ∧
      Ghat K.b K.r m (realK k) ≤ (CK : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ∧
      mnorm (Ghat K.b K.r m (realK k) - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ CK
  strip : ∀ m : ℕ, InClass cs νs (Kseq K.params m) ∧ Decay (Kseq K.params m) Cs νs
  conj : ∀ j : ℕ, Symbols.Conj K.b K.r j CS
  po : ∀ (m : ℕ) (i i' : Dir), MeasureTheory.IntegrableOn (fun k => Ghat K.b K.r m (realK k) i i') kbox

namespace Hyp

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (H : Hyp K)

/-- `c = min c_Km c_strip`. -/
def c : ℝ := min H.cK H.cs

/-- `ν = ν_strip / 8`. -/
def ν : ℝ := H.νs / 8

/-- The bound `C_strip Σ_z e^{-ν_strip|z|}` of the symbols and their extensions. -/
def Hs : ℝ := H.Cs * geoT H.νs

/-- The constant of the rate of `Ĝ_m`. -/
def R : ℝ := H.CS * H.CK

/-- The constant of the bound `|K̂_{m+n} - K̂_m| ≤ A₁ b^{-2m}`. -/
def A1 : ℝ := 1024 * H.Hs ^ 2 * H.R

/-- `(4 Σ_{t∈ℤ} e^{-ν|t|/2})^4`-type constant of `wnorm_le_of_decay` at the rate `ν`. -/
def W : ℝ := (4 * Lib.Series.sgeo H.ν ^ 4).toReal

/-- The constant of the rate (iii). -/
def R3 : ℝ := Real.sqrt (2 * H.A1 * H.Cs) * H.W

/-- The constant `C` of l.km. -/
def C : ℝ := H.CK + H.Cs + Real.exp (4 * H.ν) * H.Hs + H.Hs + H.R + H.R3

theorem hν : 0 < H.ν := by unfold ν; linarith [H.hνs]

theorem h8ν : 8 * H.ν = H.νs := by unfold ν; ring

theorem hc : 0 < H.c := lt_min H.hcK H.hcs

theorem hc1 : H.c ≤ 1 := (min_le_right _ _).trans H.hcs1

theorem hCs : 0 ≤ H.Cs := (H.strip 0).2.nonneg

theorem hHs : 0 ≤ H.Hs := mul_nonneg H.hCs (geoT_nonneg _)

theorem hR : 0 ≤ H.R := mul_nonneg H.hCS.le H.hCK.le

theorem hA1 : 0 ≤ H.A1 := by unfold A1; have := H.hHs; have := H.hR; positivity

theorem hW : 0 ≤ H.W := ENNReal.toReal_nonneg

theorem hR3 : 0 ≤ H.R3 := mul_nonneg (Real.sqrt_nonneg _) H.hW

theorem le_C_CK : H.CK ≤ H.C := by
  have := H.hCK; have := H.hCs; have := H.hHs; have := H.hR; have := H.hR3
  have := mul_nonneg (Real.exp_pos (4 * H.ν)).le H.hHs
  unfold C; linarith

theorem le_C_Cs : H.Cs ≤ H.C := by
  have := H.hCK; have := H.hCs; have := H.hHs; have := H.hR; have := H.hR3
  have := mul_nonneg (Real.exp_pos (4 * H.ν)).le H.hHs
  unfold C; linarith

theorem le_C_exp : Real.exp (4 * H.ν) * H.Hs ≤ H.C := by
  have := H.hCK; have := H.hCs; have := H.hHs; have := H.hR; have := H.hR3
  have := mul_nonneg (Real.exp_pos (4 * H.ν)).le H.hHs
  unfold C; linarith

theorem le_C_Hs : H.Hs ≤ H.C := by
  have := H.hCK; have := H.hCs; have := H.hHs; have := H.hR; have := H.hR3
  have := mul_nonneg (Real.exp_pos (4 * H.ν)).le H.hHs
  unfold C; linarith

theorem le_C_R : H.R ≤ H.C := by
  have := H.hCK; have := H.hCs; have := H.hHs; have := H.hR; have := H.hR3
  have := mul_nonneg (Real.exp_pos (4 * H.ν)).le H.hHs
  unfold C; linarith

theorem le_C_R3 : H.R3 ≤ H.C := by
  have := H.hCK; have := H.hCs; have := H.hHs; have := H.hR; have := H.hR3
  have := mul_nonneg (Real.exp_pos (4 * H.ν)).le H.hHs
  unfold C; linarith

theorem hC : 0 < H.C := H.hCK.trans_le H.le_C_CK

theorem decay8 (m : ℕ) : Decay (Kseq K.params m) H.Cs (8 * H.ν) := by
  rw [H.h8ν]; exact (H.strip m).2

end Hyp

theorem mnorm_eq_zero {X : Matrix Dir Dir ℂ} (h : mnorm X ≤ 0) : X = 0 := by
  have h0 : mnorm X = 0 := le_antisymm h (Lib.Torus.mnorm_nonneg X)
  unfold mnorm at h0
  have := norm_eq_zero.1 h0
  ext i j
  exact congrFun (congrFun this i) j

theorem symbol_zero_of_maxwell {Y : Kern} (h : Y.HasMaxwell 1) : Y.symbolK 0 = 0 := by
  obtain ⟨-, C', hC'⟩ := h
  have h0 := hC' 0
  have hk : kEuc 0 = 0 := by simp [kEuc]
  rw [hk, Lib.Torus.symbolK0_zero, smul_zero, sub_zero] at h0
  exact mnorm_eq_zero (by simpa using h0)

namespace Hyp

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (H : Hyp K)

theorem sym (m : ℕ) (k : Dir → ℝ) :
    (H.c : ℂ) • symbolK0 k ≤ (Kseq K.params m).symbolK k ∧
      (Kseq K.params m).symbolK k ≤ (H.C : ℂ) • symbolK0 k ∧
      mnorm ((Kseq K.params m).symbolK k - symbolK0 k) ≤ H.C * kEuc k ^ 4 := by
  by_cases hk : k = 0
  · subst hk
    rw [symbol_zero_of_maxwell (H.km m).2.1, Lib.Torus.symbolK0_zero, smul_zero, sub_zero]
    exact ⟨by simp, by simp, by simp [mnorm, kEuc]⟩
  obtain ⟨h1, h2, h3⟩ := (H.km m).2.2.1 k hk
  exact ⟨(Lib.Torus.smul_mono (Lib.Torus.K0_nonneg k) (min_le_left _ _)).trans h1,
    h2.trans (Lib.Torus.smul_mono (Lib.Torus.K0_nonneg k) H.le_C_CK),
    h3.trans (mul_le_mul_of_nonneg_right H.le_C_CK (pow_nonneg (Lib.Misc.kEuc_nonneg k) 4))⟩

/-- **`Body` for `K_m`.** -/
theorem body (m : ℕ) :
    M2.KmAll.Body H.c H.ν H.C (Kseq K.params m) (fun k => Ghat K.b K.r m (realK k)) := by
  obtain ⟨hS, hM, -, hi⟩ := H.km m
  refine body_of H.hc H.hν (fun k hk => ?_)
    (Lib.Resolvent.inClass_mono (H.strip m).1 H.hc (min_le_right _ _) (by unfold ν; linarith [H.hνs]))
    (H.decay8 m) H.le_C_Cs (by rw [H.h8ν]; exact H.le_C_exp) (by rw [H.h8ν]; exact H.le_C_Hs)
    (H.sym m) hS hM (integrable_tinv (H.po m) fun k hk hk0 =>
      (hi k (Lib.Misc.hsq_pos_of_ne (Lib.Misc.hvec_ne_zero hk hk0)).ne').1)
  obtain ⟨a1, a2, a3, a4⟩ := hi k hk
  have hD := Lib.Torus.D_nonneg (Lib.Misc.hsq_nonneg k)
  exact ⟨a1, (Lib.Torus.smul_mono hD (min_le_left _ _)).trans a2, a3.trans (Lib.Torus.smul_mono hD H.le_C_CK),
    a4.trans H.le_C_CK⟩

/-- **The rate of `Ĝ_m`.** -/
theorem ghat_rate' (m n : ℕ) {k : Dir → ℝ} (hk : hsq k ≠ 0) :
    mnorm (Ghat K.b K.r (m + n) (realK k) - Ghat K.b K.r m (realK k)) ≤
      H.C * ((K.b : ℝ)⁻¹) ^ (2 * m) := by
  refine (ghat_rate K.b_odd K.r m n H.hCK.le (H.conj m) (fun u hu => ((H.km n).2.2.2 u hu).2.2.2)
    hk).trans ?_
  exact mul_le_mul_of_nonneg_right H.le_C_R (by positivity)

include H in
/-- **The domain `KmDomain`.** -/
theorem kmDomain : K.KmDomain := fun m => by
  obtain ⟨-, -, -, -, -, -, -, hs, hint, hdom⟩ := H.body m
  exact ⟨⟨H.c, H.ν, H.hc, H.hc1, H.hν, (H.body m).2.1⟩, hs, hint, hdom⟩

end Hyp

end YMFlow.M2.Proofs.KmAll
