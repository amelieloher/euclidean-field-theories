module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Proofs.Km.Induct
public import YMFlow.M1.Proofs.Km.Closed
public import YMFlow.M1.Proofs.Km.GBounds
public import YMFlow.M1.Proofs.Km.KBounds
public import YMFlow.M1.Proofs.Km.Extend
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Taylor.Taylor20
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus08
import YMFlow.Lib.Torus.XU1

/-!
# Statement 4.10 (`Km`): the symbols of `K_m`

The class and the symmetries of `K_m` go up the induction (`Induct`), `C_m = Π Ĝ_m Π` is proved by
the induction of `Closed` (Statements 4.4, 4.5, 4.9), the bounds on `Ĝ_m` come from 4.5 (`GBounds`),
those on `K̂_m` in the cube from those on `Ĝ_m` and `C_m K̂_m = Π` (`KBounds`), and they are carried to
every real `k` by periodicity and continuity (`Extend`).
-/

public section

noncomputable section

namespace YMFlow.M1.Km

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

/-- The bounds on `K̂_m` in the cube, with the constants of `Ĝ_m`. -/
private theorem kbox_bounds {N : ℕ} {ε : ℝ} (K : Construction N ε) (hL : Legendre.Stmt)
    (hF : Fluctuation.Stmt N ε K) {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hj : ∀ j : ℕ, Symbols.Conj K.b K.r j C0 ∧ Symbols.Green K.b K.r j c0 C0)
    (hcl : ∀ m : ℕ, ∀ k : Dir → ℝ, hsq k ≠ 0 → (Kseq K.params m).transInv k =
      piK k * Ghat K.b K.r m (realK k) * piK k) (m : ℕ) {k : Dir → ℝ} (hk : k ∈ kbox)
    (hk0 : k ≠ 0) :
    (((1 / (33 * C0) : ℝ) : ℂ) • symbolK0 k ≤ (Kseq K.params m).symbolK k) ∧
      ((Kseq K.params m).symbolK k ≤ ((1 / c0 : ℝ) : ℂ) • symbolK0 k) ∧
      mnorm ((Kseq K.params m).symbolK k - symbolK0 k) ≤ (256 * (33 * C0) / c0) * kEuc k ^ 4 ∧
      mnorm ((Kseq K.params m).symbolK k) ≤ hsq k / c0 := by
  have hv := Lib.Misc.hvec_ne_zero hk hk0
  have hs : hsq k ≠ 0 := (Lib.Misc.hsq_pos_of_ne hv).ne'
  obtain ⟨h1, -, h3, h4, h5, -, hP⟩ := legAt_all K hL hF m hk hk0
  obtain ⟨g1, g2, g3⟩ := gbounds K hC0 hj m k hs
  exact kbounds_at hv hP h1 h4 h3 (Matrix.nonneg_iff_posSemidef.1 h5) (hcl m k hs) hc0
    (by positivity) g1 g2 g3

private theorem maxwell_of {N : ℕ} {ε : ℝ} (K : Construction N ε) (hF : Fluctuation.Stmt N ε K)
    (m : ℕ) {A : ℝ} (hA : 0 ≤ A) (h0 : (Kseq K.params m).symbolK 0 = 0)
    (hd : ∀ k : Dir → ℝ, k ≠ 0 →
      mnorm ((Kseq K.params m).symbolK k - symbolK0 k) ≤ 16 * A * kEuc k ^ 4)
    (hb : ∀ k : Dir → ℝ, mnorm ((Kseq K.params m).symbolK k - symbolK0 k) ≤ A * (2 * Real.pi) ^ 4) :
    (Kseq K.params m).HasMaxwell 1 := by
  obtain ⟨η, ν, hη, -, hν, hK⟩ := class_all K hF m
  have hw := Lib.OneStep.wnorm0_ne_top hν.le hK
  refine ⟨fun i i' => ?_, max (16 * A) (A * (2 * Real.pi) ^ 4), fun k => ?_⟩
  · have := (Lib.Torus.row_summable hw (0, i)).comp_injective (i := fun z : Pt ℤ => (z, i'))
      (fun a b h => (Prod.mk.inj h).1)
    exact this
  · rw [Complex.ofReal_one, one_smul]
    by_cases hk : k = 0
    · subst hk
      rw [h0, Lib.Torus.symbolK0_zero, sub_zero]
      have hz : mnorm (0 : Matrix Dir Dir ℂ) = 0 := by simp [mnorm]
      rw [hz]
      exact mul_nonneg (le_max_of_le_left (by positivity)) (pow_nonneg (Lib.Misc.kEuc_nonneg _) 3)
    · have hE := Lib.Misc.kEuc_nonneg k
      by_cases h1 : kEuc k ≤ 1
      · calc _ ≤ 16 * A * kEuc k ^ 4 := hd k hk
          _ ≤ 16 * A * kEuc k ^ 3 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [pow_nonneg hE 3]
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hE 3)
      · push Not at h1
        calc _ ≤ A * (2 * Real.pi) ^ 4 := hb k
          _ ≤ A * (2 * Real.pi) ^ 4 * kEuc k ^ 3 := by
            have : 1 ≤ kEuc k ^ 3 := one_le_pow₀ h1.le
            nlinarith [mul_nonneg hA (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) 4)]
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hE 3)

/-- **Statement 4.10** (`Km`). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Legendre.Stmt) → (_root_.YMFlow.Symbols.Stmt N ε K) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → _root_.YMFlow.Km.Stmt N ε K := by
  intro N ε K hL hS hF
  have hcl := closed_all K hL hS hF
  refine ⟨class_all K hF, ?_⟩
  obtain ⟨c0, C0, hc0, hC0, hj⟩ := hS
  have hj' : ∀ j : ℕ, Symbols.Conj K.b K.r j C0 ∧ Symbols.Green K.b K.r j c0 C0 :=
    fun j => ⟨(hj j).2.2.1, (hj j).2.2.2.2⟩
  set A : ℝ := 256 * (33 * C0) / c0 with hAdef
  have hA : 0 ≤ A := by positivity
  have hC1 : 33 * C0 ≤ max (max (33 * C0) (1 / c0)) (16 * A) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : 1 / c0 ≤ max (max (33 * C0) (1 / c0)) (16 * A) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : 16 * A ≤ max (max (33 * C0) (1 / c0)) (16 * A) := le_max_right _ _
  refine ⟨min c0 (1 / (33 * C0)), max (max (33 * C0) (1 / c0)) (16 * A),
    lt_min hc0 (by positivity), lt_of_lt_of_le (by positivity) hC1, fun m => ?_⟩
  obtain ⟨η, ν, hη, -, hν, hK⟩ := class_all K hF m
  have hw := Lib.OneStep.wnorm0_ne_top hν.le hK
  have hbox := fun k (hk : k ∈ kbox) (hk0 : k ≠ 0) =>
    kbox_bounds K hL hF hc0 hC0 hj' hcl m hk hk0
  have hper : ∀ (k : Dir → ℝ) (n : Pt ℤ),
      (Kseq K.params m).symbolK (k + Lib.Misc.shv n) = (Kseq K.params m).symbolK k :=
    fun k n => Lib.Taylor.symbolK_add_int _ k n
  have h0 := ext_zero (Lib.Torus.continuous_symbolK hw) (c := c0) fun k hk hk0 => (hbox k hk hk0).2.2.2
  have hE := ext_bounds (Kh := (Kseq K.params m).symbolK) hper h0 hA
    (fun k hk hk0 => (hbox k hk hk0).1) (fun k hk hk0 => (hbox k hk hk0).2.1)
    (fun k hk hk0 => (hbox k hk hk0).2.2.1)
  have hbd := ext_diff_bdd (Kh := (Kseq K.params m).symbolK) hper h0 hA
    (fun k hk hk0 => (hbox k hk hk0).2.2.1)
  refine ⟨symInv_all K hF m, maxwell_of K hF m hA h0 (fun k hk => (hE k hk).2.2) hbd, ?_, ?_⟩
  · intro k hk
    obtain ⟨e1, e2, e3⟩ := hE k hk
    refine ⟨(Lib.Torus.smul_mono (Lib.Torus.K0_nonneg k) (min_le_right _ _)).trans e1,
      e2.trans (Lib.Torus.smul_mono (Lib.Torus.K0_nonneg k) hC2),
      e3.trans (mul_le_mul_of_nonneg_right hC3 (pow_nonneg (Lib.Misc.kEuc_nonneg k) 4))⟩
  · intro k hs
    dsimp only
    obtain ⟨g1, g2, g3⟩ := gbounds K hC0 hj' m k hs
    have hD := Lib.Torus.D_nonneg (Lib.Misc.hsq_nonneg k)
    exact ⟨hcl m k hs, (Lib.Torus.smul_mono hD (min_le_left _ _)).trans g1,
      g2.trans (Lib.Torus.smul_mono hD hC1), g3.trans hC1⟩

end YMFlow.M1.Km
