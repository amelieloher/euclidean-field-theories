module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Proofs.Analytic.PartO
public import YMFlow.M1.Proofs.Analytic.PartA
public import YMFlow.M1.Proofs.Analytic.PartB
public import YMFlow.M1.Proofs.Analytic.PartC
public import YMFlow.M1.Proofs.Analytic.PartE
public import YMFlow.M1.Proofs.Analytic.PartD2
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Torus.Torus01

/-!
# Statement 4.11 (`Analytic`): analyticity of the symbols

The quotient form of `σ` (`Sigma`), part (o) (`PartO`), and with `w₀ = 1/8`, `ϱ = 1/(256Q)`,
`ν = w₃/4` and one constant `C`, parts (a) (`PartA`), (b) (`PartB`), (c) (`PartC`, `Alg`),
(d) (`PartD`, `PartD2`: the symbol patched from the right side of (e.kcheck) away from `2πℤ⁴`
(`KA`, `Lower`) and from `Ǩ^Δ` near `2πℤ⁴`), and (e) with `w(a) = a/8` (`PartE`).
-/

public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Holo.CauchyStmt ∧ _root_.YMFlow.Facts.Holo.LimitStmt ∧
      _root_.YMFlow.Facts.Holo.ShiftStmt) →
    (_root_.YMFlow.Symbols.Stmt N ε K) → (_root_.YMFlow.Km.Stmt N ε K) →
    _root_.YMFlow.Analytic.Stmt N ε K := by
  intro N ε K _ hS hK
  have hb : Odd K.params.b := K.b_odd
  have hb3 : 3 ≤ K.params.b := K.three_le_b
  have hr : 1 ≤ K.params.r := le_trans (by norm_num) K.four_le_r
  have hO : ∀ m, _root_.YMFlow.Analytic.PartO K.params m := partO K hS hK
  obtain ⟨hclass, c, CK, hc, hCK, hall⟩ := hK
  obtain ⟨hρ0, hρ1, -⟩ := rhoC_facts K.params.r
  obtain ⟨hν, hW16, -⟩ := nuc_facts K.params.r hc hCK
  set r := K.params.r
  set C := max (max (CA r) (CB r)) (max (max 522 (CE r)) (CD r c CK)) with hCd
  have hCA : CA r ≤ C := le_max_of_le_left (le_max_left _ _)
  have hCB : CB r ≤ C := le_max_of_le_left (le_max_right _ _)
  have hC5 : (522 : ℝ) ≤ C := le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have hCE : CE r ≤ C := le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have hCD : CD r c CK ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨fun ℓ hℓ z w hne => sigma_quot hℓ z w hne, hO, w0, rhoC r, nuc r c CK, C,
    by norm_num [w0], by norm_num [w0], hρ0, by linarith, hν, by linarith, fun m => ?_, ?_⟩
  · have hG : RealDiag K.params.b r m c CK := fun x hx i => by
      obtain ⟨-, -, -, hGm⟩ := hall m
      obtain ⟨-, h1, h2, -⟩ := hGm x hx
      exact diag_between h1 h2 i
    have hcont : Continuous (Kseq K.params m).symbolK := by
      obtain ⟨η, ν, -, -, hν, hIC⟩ := hclass m
      exact Lib.Torus.continuous_symbolK (Lib.OneStep.wnorm0_ne_top hν.le hIC)
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := partA hb hb3 r hr m hCA
    obtain ⟨b1, b2, b3, b4⟩ := partB hb r m hCB
    obtain ⟨c1, c2, c3, c4, c5⟩ := partC hb hb3 hr m hC5
    exact ⟨a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, c1, c2, c3, c4, c5,
      partD hb hb3 hr (hO m) hcont hc hCK hG hCD⟩
  · intro a ha ha1
    refine ⟨a / 8, by positivity, by unfold w0; linarith, fun m k hk => ?_⟩
    obtain ⟨h1, h2⟩ := partE hb hb3 hr ha ha1 m hk
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hCE (by positivity))⟩

end YMFlow.M1.Analytic
