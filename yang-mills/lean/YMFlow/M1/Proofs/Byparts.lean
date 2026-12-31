module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Proofs.Byparts.Final
import YMFlow.Lib.Gaussian.Gaussian01
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Series.Series03

public section

namespace YMFlow.M1.Byparts

/-- Statement 6.10 (integration by parts against `𝓔_V`): `lhs = Σ_{e'} Γ(e,e') 𝓔_V[Ψ_{e'}]` (Statement 4.9(vi),
`lhs_eq`); a near link `e'` (`|e - e'| ≤ ℓ⁵`) is resampled under product Haar measure (Statement 6.7(d)) and
integrated by parts in the chart of Fact 2.5(c) (`near_link`, with Statements 6.5, 6.4(b),(c), 3.3, 5.7, 2.15);
a far link is bounded by `Fb(|P| + 1)` and the decay of `Γ`; the means over `𝒰` by Statement 6.9. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧ _root_.YMFlow.Facts.Haar.ChartStmt N) → (_root_.YMFlow.Facts.Calc.DiagStmt N ∧ _root_.YMFlow.Facts.Calc.ExpDerivStmt N ∧ _root_.YMFlow.Facts.Calc.ExpBoundsStmt N ∧ _root_.YMFlow.Facts.Calc.ExpDerivAllStmt N) → (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Hinv.Stmt N ε K) → (_root_.YMFlow.Sbar.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.Pointwise.Stmt N ε K) → (_root_.YMFlow.KForm.Stmt N ε K) → (_root_.YMFlow.Data.Stmt N ε K) → (_root_.YMFlow.Taylor.Stmt N ε K) → (_root_.YMFlow.CondLaw.Stmt N ε K) → (_root_.YMFlow.Jensen.Stmt N ε K) → _root_.YMFlow.Byparts.Stmt N ε K := by
  intro N ε K hHaar hCalc hSU hHinv hSbar hFl hPw hKF hData hTay hCond hJen c₁ hc χ₀ hχ D hD ε₁
    hε₁
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨hmul, -, hinv, habs, ⟨Cg, -, hglob⟩, -, -⟩ := hSU K.two_le_N
  have hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V := fun V =>
    let ⟨A, hA, _⟩ := hglob V; ⟨A, hA⟩
  obtain ⟨H⟩ := hHaar.2.2.2
  have hE := hCalc.2.2.1
  obtain ⟨CL, hCL0, hCL⟩ := logExp_C1 hE
  obtain ⟨Cχ, hCχ, hcut⟩ := Lib.Gaussian.radial_cutoff (F := Lie N) hχ.1 hχ.2.2.1 hχ.2.2.2
  obtain ⟨Cp, hPw⟩ := hPw
  obtain ⟨⟨c, C, hc0, hfam⟩, hv⟩ := hSbar
  obtain ⟨Cv, hCv⟩ := hv 1 one_pos
  obtain ⟨-, ⟨cB, hcB, hBB⟩, hDC, -⟩ := hData
  obtain ⟨CB, hCB⟩ := hBB (2 * D + 8) (by linarith)
  obtain ⟨c', C', hc', hC'⟩ := hDC c C hc0
  obtain ⟨c₂, CT, hc₂, -, hT⟩ := hTay H
  obtain ⟨η₀, ν₀, hη₀, hη₁, hν₀, hKF⟩ := hKF
  obtain ⟨cF, CF, hcF, hFl⟩ := hFl η₀ ν₀ hη₀ hη₁ hν₀
  obtain ⟨hA, -, -, hDl⟩ := hCond
  obtain ⟨hId, hJA, hJB⟩ := hJen
  obtain ⟨A₀J, -, hJA⟩ := hJA c₁ hc χ₀ D hD
  obtain ⟨CJ, hCJ⟩ := hJB (D + 1) (by linarith)
  have hr₀ : 0 < min (min H.r c₁) (K.δ₀ / 4) :=
    lt_min (lt_min H.r_pos hc.1) (by linarith [K.δ₀_pos])
  obtain ⟨A₀, h3, hA₁, hcond⟩ := exists_A0 (D := D) (ε₁ := ε₁) (by linarith) hε₁ hr₀ hc₂
    (R₀ := (K.R₀ : ℝ)) (Nat.cast_nonneg _) hc' hcF C' (subPow_Pol D (2 * (2 * D + 8) + 16) K.b
      (|CF| * (4 * Lib.Graphs.B1 (cF / 4) ^ 4)) Cχ CL Cv C' CB (max CT 0) CJ
      (|CF| * (4 * Lib.Graphs.B1 (cF / 2 / 4) ^ 4)) cF (4 * |CF| * Lib.Graphs.B1 (cF / 4) ^ 4)) A₀J
  refine ⟨A₀, h3, fun F m hm1 S hβ e he he5 f Fb hf => ?_⟩
  have hPV := (hFl (F.Kt m hm1.prev) (hKF F m hm1.prev).1).2.2.2.2.2 (F.side (m + 1)) (F.side m)
    (F.side_succ hm1)
  have hBody := hPw F m hm1.prev
  have hUps : 1 ≤ m → IsCk 6 (F.Upsilon m hm1.prev) Finset.univ ∧
      ∀ (es : Fin 1 → Link (Torus (F.side m))) (As : Fin 1 → Field (Torus (F.side m)) (Lie N)),
        (∀ i, IsUnitFieldAt (es i) (As i)) → ∀ U,
          |mixedDeriv (F.Upsilon m hm1.prev) As U| ≤ Cp * F.βs m ^ 1 := fun h =>
    ⟨(hBody h).2.1, fun es As hu U => by
      have := (hBody h).2.2.2.2.2 1 le_rfl (by norm_num) es As hu U
      linarith [abs_nonneg (mixedDeriv (F.energyAt m hm1.prev) As U)]⟩
  obtain ⟨MG, hMG⟩ := hMG_of (hm1 := hm1) hUps
  obtain ⟨efam, hefam⟩ := hfam F m hm1.prev
  obtain ⟨-, hWtT, hTW, -, -, hEF⟩ := hC' F m hm1.prev efam hefam
  obtain ⟨hEb, hMB, -⟩ := hCB F m hm1.prev
  have hGc := continuous_HS hm1.prev (continuous_Upsilon hN hc hm1.prev fun h => (hUps h).1)
  exact bound_setting S hA hDl hN hId hE hc hmul hinv habs hlog hχ H hCχ hcut hCL0.le hCL
    (fun h => ⟨(hBody h).2.1, (hBody h).2.2.1⟩) (hHinv.2 F m hm1.prev).2.2.1 hMG
    (hM2_of (hm1 := hm1) hCv) hTW hc' hEF hWtT.2.1 hcB hEb hMB (fun h1 hs => taylorAt_of S H hT h1 hs) hPV.1
    hcF (fun y => (hPV.2.1 y).1) (by positivity)
    (fun f => (Lib.Series.sum_free_le _ fun _ => abs_nonneg _).trans
      (Lib.Graphs.colsum_le (F.side_succ hm1) hcF _ hPV.2.2.2.2.2.2.2.2.2.1 f))
    hPV.2.2.2.2.2.2.2.2.1 hGc (hJA F m hm1 S (hA₁.trans hβ)) (fun e => hCJ c₁ χ₀ D F m hm1 S e)
    (hcond _ hβ) f Fb hf ⟨e, he⟩ he5

end YMFlow.M1.Byparts
