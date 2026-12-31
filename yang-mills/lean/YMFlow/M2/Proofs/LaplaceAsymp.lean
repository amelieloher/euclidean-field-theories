module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Proofs.LaplaceAsymp.Final
import YMFlow.Lib.Torus.Torus12

/-!
# x.laplaceasymp: the asymptotic expansion of the Laplace integral

Gauge fixing on the tree and the exponential chart (`CV/*`, `Gauge/*`) and the scaling `A = s z`,
`s = β^{-1/2}` (`Scale`), write `I_ε(exp(sB)) = s^D J(0)^{|F|} Z(s,B)`, `Z(s,B) = ∫_{S_s} e^{-Y^s(z,B)} dz`.
The Laplace estimate (`LaplaceMain`, with the hypotheses `Hyp1`–`Hyp4`, `Asym1`: coercivity of `Y₀` from
Statement 4.9(vi) of the fluctuation and of `Y^s` from x.laplaceradius) gives
`Z = Σ_{m ≤ n} s^m a_m(B) + O(s^{n+1})`; shifting by `JB` (`Y0Eq`: `Y₀ = ½⟨A-JB, M(A-JB)⟩ + P₀(B)`)
makes `a_m = e^{-P₀(B)} κ₀⁻¹ μ_m(B)` with `μ_m` the Gaussian moment coefficients (`GaussId`), and
`-log(1 + Σ s^m μ_m)` has the cumulant sums as coefficients (`LogCum`, `CumId`). The constants are
uniform in `|B| ≤ r₀` (`Asym2`); the ratio with `B = 0` and `P₀(0) = 0` give the statement (`Final`).
-/

public section

namespace YMFlow.M2.Proofs.LaplaceAsymp

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.LaplaceRadius.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) →
      _root_.YMFlow.M2.LaplaceAsymp.Stmt N ε K := by
  intro N ε K hLR hFl c Cj C₂
  obtain ⟨ε₀L, hε₀L, hε₀Lδ, -, hChart, -, c₁, hc₁, hcoerL⟩ := hLR c Cj C₂
  obtain ⟨rF, hrF0, hWr, hFr⟩ := Lib.Torus.exists_rF K
  obtain ⟨⟨G, hGr⟩, hsmall⟩ := hChart
  have hN : 1 ≤ N := le_trans (by norm_num) K.two_le_N
  set ε₀ := min ε₀L (rF / 4)
  have hε₀ : 0 < ε₀ := lt_min hε₀L (by positivity)
  have hε₀L' : ε₀ ≤ ε₀L := min_le_left _ _
  have hε₀r : ε₀ ≤ rF / 4 := min_le_right _ _
  refine ⟨ε₀, hε₀, hε₀L'.trans hε₀Lδ,
    ⟨⟨G, by linarith⟩, fun r hr hr' => hsmall r hr (hr'.trans hε₀L')⟩, ?_⟩
  intro q W hSD H Lc
  have hc : 0 < c := (W 0).c_pos
  obtain ⟨cM, hcM, hfl⟩ := exists_fl6 K hFl hc Cj C₂
  obtain ⟨hM, hlow, hsq⟩ := hfl (W 0).toLocalTerms hSD Lc
  refine ⟨covPSD_of_posDef _ hM _ (fun e e' => rfl), fun n B => formalIntegrable_torus K W H Lc n B, ?_⟩
  intro ε₁ hε₁ hε₁₀ n _ r₀
  obtain ⟨C, hC⟩ := hcoerL (W 0) hSD Lc
  have hε₁L : ε₁ ≤ ε₀L := hε₁₀.trans hε₀L'
  exact expand K W H G Lc n hN hcM hM hlow hsq hc₁ hC hε₁ hε₁L
    (fun h A hA => hWr (W h).toLocalTerms (K.fineSide Lc) A hA) (fun w hw => hFr (W 0) Lc w hw)
    (by linarith) (by linarith) (by linarith)
    (fun V hV => (hsmall ε₁ hε₁ hε₁L V hV).exists) r₀

end YMFlow.M2.Proofs.LaplaceAsymp
