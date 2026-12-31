module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Proofs.Laplace.Body
import YMFlow.Lib.Torus.Torus12

/-!
# l.laplace (Lemma 8.2)

`ε₀ = min(ε_R, ε_A, r_F/4)`: `ε_R` of x.laplaceradius (coercivity), `ε_A` of x.laplaceasymp (chart,
logarithms, expansion `Body`), `r_F` a radius of continuity of `Φ(exp A, exp B)` and `W(exp A)`. The chart
and `Body` pass to the smaller radius; part (ii) is `regionBody` (helper `Laplace/Body`).
-/

public section

namespace YMFlow.M2.Proofs.Laplace

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.LaplaceRadius.Stmt N ε K) → (_root_.YMFlow.M2.LaplaceAsymp.Stmt N ε K) →
      _root_.YMFlow.M2.Laplace.Stmt N ε K := by
  intro N ε K hR hA c Cj C₂
  obtain ⟨εR, hεR, -, -, -, -, c₁, hc₁, hcoer⟩ := hR c Cj C₂
  obtain ⟨εA, hεA, hεAδ, hChA, hbody⟩ := hA c Cj C₂
  obtain ⟨rF, hrF, hrF1, hrF2⟩ := Lib.Torus.exists_rF K
  set ε₀ := min (min εR εA) (rF / 4) with hε₀
  have h0 : 0 < ε₀ := lt_min (lt_min hεR hεA) (by linarith)
  have hεA' : ε₀ ≤ εA := (min_le_left _ _).trans (min_le_right _ _)
  have hεR' : ε₀ ≤ εR := (min_le_left _ _).trans (min_le_left _ _)
  have hF : ε₀ ≤ rF / 4 := min_le_right _ _
  obtain ⟨⟨H, hH⟩, hlogA⟩ := hChA
  have hChart : _root_.YMFlow.M2.LaplaceRadius.Chart N ε₀ :=
    ⟨⟨H, by linarith⟩, fun r hr hr' => hlogA r hr (hr'.trans hεA')⟩
  have hbody' : _root_.YMFlow.M2.LaplaceAsymp.Body K c Cj C₂ ε₀ := by
    intro q W hW H' Lc
    obtain ⟨h1, h2, h3⟩ := hbody q W hW H' Lc
    exact ⟨h1, h2, fun ε₁ hε₁ hε₁' => h3 ε₁ hε₁ (hε₁'.trans hεA')⟩
  refine ⟨ε₀, h0, hεA'.trans hεAδ, hChart, hbody', ?_⟩
  exact regionBody K H (hεA'.trans hεAδ) hεR' (by linarith) hChart.2 hbody' hc₁ hcoer
    (fun W L A hA => hrF1 W L A hA) (fun W0 Lc w hw => hrF2 W0 Lc w hw)

end YMFlow.M2.Proofs.Laplace
