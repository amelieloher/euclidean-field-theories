module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.Symbols.ConjPair2
public import YMFlow.M1.Proofs.Symbols.GreenFinal
import YMFlow.Lib.Torus.Torus06

/-!
# Statement 4.5 (Symbols)

The proof is by direct computation with finite and absolutely summable sums; none of the three
Fourier-analytic facts is needed. The stages are the helper files: `Dirichlet`, `Wave` (plane waves),
`Alias`, `Rows`, `Change` (change of variables `k' = k_z`), `ConjKernel`/`ConjId`/`ConjBound`
(e.conj for kernels and the bound), `ConjFour`/`ConjPair`/`ConjPair2` (the pairing), and
`GreenShift`, `GreenBound`…`GreenFinal` (the statement on `T^j G_0 (T^*)^j`).
-/

public section

namespace YMFlow.M1.Symbols

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Fourier.Stmt ∧ _root_.YMFlow.Facts.Fourier.L1Stmt ∧
      _root_.YMFlow.Facts.LaplacianStmt) → _root_.YMFlow.Symbols.Stmt N ε K := by
  intro N ε K _
  have hb : Odd K.b := K.b_odd
  have hr : 1 ≤ K.r := by have := K.four_le_r; omega
  refine ⟨greenc K.r, greenC K.r, greenc_pos K.r, ?_, fun j => ?_⟩
  · unfold greenC
    have := conjConst_nonneg K.r
    have := greenE_nonneg K.r
    positivity
  refine ⟨fun k v f => planeWave_aux hb K.r j k v f, alias_all K.b K.r j hb, ?_,
    proj_identity K.b K.r j, green_all hb K.r hr j⟩
  refine ⟨fun Y hY => ⟨integrableOn_conjSymbol hb K.r j Y hY, kernel_identity hb K.r j Y hY,
    fun g hg => pairing_identity hb K.r j Y hY g hg⟩, fun Y M hM k hk => ?_⟩
  have h := conj_bound hb K.r j hr Y M hM k hk
  have hk0 : (0 : Dir → ℝ) ∈ kbox :=
    ⟨fun α => by simp [Real.pi_pos.le], fun α => by simp [Real.pi_pos.le]⟩
  have hM0 : 0 ≤ M := (Lib.Torus.mnorm_nonneg _).trans (hM 0 hk0)
  refine h.trans ?_
  have hC : conjConst K.r ≤ greenC K.r := by
    unfold greenC
    have := greenE_nonneg K.r
    have : 0 ≤ (2 + 2 * (K.r : ℝ)) * Real.pi ^ 2 / 32 + Real.pi ^ 4 / 192 + greenE K.r := by positivity
    have : 0 ≤ Real.pi ^ 2 / 4 + 4 * Real.pi ^ 2 * greenE K.r := by positivity
    linarith
  have : 0 ≤ (((K.b : ℝ) ^ j)⁻¹) ^ 2 * M := by positivity
  nlinarith

end YMFlow.M1.Symbols
