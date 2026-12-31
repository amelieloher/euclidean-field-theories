module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Facts
import YMFlow.M1.Proofs.Mean.Final
import YMFlow.M1.Proofs.Mean.Asymp

/-!
# Statement 5.9 (Mean)

Jensen's inequality for `H - Σ_k F₀(U^{Θ_k})` gives `E_μ[Υ] ≥ -X (e^{-Q} + 3Q q) - 2 err` (`Mean.Core`);
the upper bound is `Υ ≤ C α² 𝒩_τ`; `R = ⌈α² exp((log α)^{D+3})⌉` and the asymptotics of
`Mean.Asymp` finish (`Mean.Final`).
-/

public section

namespace YMFlow.M1.Mean

open Filter

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Side.Stmt N ε K) →
    (_root_.YMFlow.Tail.Stmt N ε K) → (_root_.YMFlow.Pointwise.Stmt N ε K) →
    (_root_.YMFlow.Cubes.Stmt N ε K) → _root_.YMFlow.Mean.Stmt N ε K := by
  intro N ε K hHaar hSU hSide hTail hPt hCub D hD
  obtain ⟨S⟩ := SUF.exists K.two_le_N hHaar.1 hSU
  obtain ⟨ct, Ct, hct, htail⟩ := hTail
  obtain ⟨Cp, hpt⟩ := hPt
  obtain ⟨Ccu, hCcu, hcub⟩ := hCub
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := K.two_le_N; omega)
  have hκ : 0 < _root_.YMFlow.kappa N := by unfold _root_.YMFlow.kappa; positivity
  have hc' : 0 < ct * K.c ^ 2 / 64 := by
    have := K.c_pos
    positivity
  set Cm := max 1 (8 * Cp * S.Clog + 4 * C3 S K.c) with hCm
  have hb0 : 0 < 1 / (2 * _root_.YMFlow.kappa N) := by positivity
  have hEa := eventually_poly (A0 := max (Real.log (24 * (Cp + 1))) (Real.log (1152 * Cm)))
    (A1 := 9 + |Ct|) (D := D) hc' (by linarith)
  have hEb := eventually_side (D := D)
    (a := Real.log 4 + (K.βstar + _root_.YMFlow.kappa N * Real.log K.b) / _root_.YMFlow.kappa N) hb0
  have hEc := eventually_ge_atTop (8 * Ccu)
  obtain ⟨α₀, hα₀⟩ := eventually_atTop.1 (hEa.and (hEb.and hEc))
  refine ⟨α₀, fun F m hm hm1 hα => ?_⟩
  obtain ⟨hea, heb, hec⟩ := hα₀ _ hα
  obtain ⟨-, hs1, hs2⟩ := hSide F m hm
  have hside : Real.log 4 + 4 * Real.log (F.βs m) + 2 * Real.log (F.βs m) ^ (D + 3) ≤
      (F.βs m / 2 - K.βstar - _root_.YMFlow.kappa N * Real.log K.b) / _root_.YMFlow.kappa N := by
    have h1 : (F.βs m / 2 - K.βstar - _root_.YMFlow.kappa N * Real.log K.b) / _root_.YMFlow.kappa N =
        F.βs m * (1 / (2 * _root_.YMFlow.kappa N)) -
          (K.βstar + _root_.YMFlow.kappa N * Real.log K.b) / _root_.YMFlow.kappa N := by
      field_simp
      ring
    rw [h1]
    linarith
  exact final_flow D (hpt F m hm hm1) (htail F m hm) S hct hCcu.le hm1
    (fun R h2 hR => hcub F m hm hm1 R h2 hR) hs1 hs2 hside hec hea

end YMFlow.M1.Mean
