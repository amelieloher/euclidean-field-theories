module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Proofs.Rows.Core

public section

namespace YMFlow.M1.Rows

/-- Statement 5.6 (Rows): `Normal.Stmt` gives the family `F.Wterm m hm` of local terms, whose norms
`‖a_Y‖_{C^6}` are summable with the weight `exp(c d(Y))`; a term of `W` is the pull back of `a_Y` by the
coordinate map of the torus (`chart_term`), so its derivatives are bounded by those of `a_Y`, each `a_Y`
occurs for at most `|Y| ≤ 4(2d(Y)+1)⁴` translates `x` per link, and `E` is bounded by its own
hypothesis (`E_bound`). `Mixed.Stmt` is not needed: the norms of the derivatives are those of
`cNorm`. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Mixed.Stmt N) → (_root_.YMFlow.Normal.Stmt N ε K) →
      _root_.YMFlow.Rows.Stmt N ε K := by
  intro N ε K _ hN
  obtain ⟨hc1, -, C'j, hCj, hF⟩ := hN
  refine ⟨Crow K.c (C'j 6), fun F m hm _ => ?_⟩
  obtain ⟨d, hWa, -, -, hWt, -, -, hflat, -⟩ := hF F m hm
  refine ⟨hasSum_rows F m hm d hWa hWt hflat, flat_rows F m hm, dep_rows F m hm d hWa,
    ck_rows F m hm d hWa, fun x X => ⟨Finset.card_image_le, sdiam_torusImage_le x X⟩,
    fun i => card_le_sdiam_torus _, fun e => rows_bounds (hCj 6) hc1 F m hm d hWa e⟩

end YMFlow.M1.Rows
