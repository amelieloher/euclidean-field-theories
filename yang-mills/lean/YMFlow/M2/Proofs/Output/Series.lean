module

public import YMFlow.M2.Proofs.Output.TorusBA
public import YMFlow.M2.Proofs.Output.Asym
public import YMFlow.M2.Proofs.Output.Limit

/-!
# l.output, the series: `seriesForms` is the block average, and the only one

The torus coefficients `P^Λ_j = torusPj` are a torus block average (`torusBA`), smooth (`contDiff_torusPj`), and
the mixed derivatives at `0` at projected links converge to `seriesForms` (`tendsto_series`). A second block
average has the same torus coefficients (uniqueness of asymptotic expansions, `expansion_unique`), hence the same
limits.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Filter Topology Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem class_of (hDN : DerivNorm.Stmt N) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C) :
    ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel := by
  obtain ⟨η, hη, hη1, hcl, -⟩ := exists_inputs hDN W hW 0
  exact ⟨η, c / 2, hη, hη1, by have := (W 0).c_pos; positivity, hcl⟩

/-- **The derivatives of `P^Λ_j` converge to the coefficients `seriesForms`.** -/
theorem tendsto_series (K : Construction N ε) (hP : _root_.YMFlow.M2.HeatGauss.PartP K)
    (hG : _root_.YMFlow.M2.HeatGauss.PartG K) (hGT : _root_.YMFlow.M2.GraphsTorus.Stmt N ε K)
    (hF : _root_.YMFlow.Fluctuation.Stmt N ε K) (hDN : DerivNorm.Stmt N) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (j l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Tendsto (fun Lc : ℕ+ => dirDeriv (torusPj K W H (K.fineSide Lc) j) 0 (fun i => projLink Lc (es i)) Xs)
      atTop (𝓝 (seriesForms K H q (W 0).kernel (actionForms W) j l es Xs)) := by
  obtain ⟨η, hη, hη1, hcl, -⟩ := exists_inputs hDN W hW 0
  have hν : 0 < c / 2 := by have := (W 0).c_pos; positivity
  have hcl' : ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel := ⟨η, c / 2, hη, hη1, hν, hcl⟩
  by_cases hm : Matches j l
  · have hm' : 1 ≤ l ∧ l ≤ j + 2 ∧ (j + 2 - l) % 2 = 0 := hm
    rw [seriesForms, if_pos hm']
    refine Tendsto.congr (fun Lc => (dirDeriv_torusPj K hG W H Lc hcl' hm es Xs).symm) ?_
    rcases eq_or_ne j 0 with rfl | hj
    · obtain rfl : l = 2 := by omega
      exact tendsto_prime K hF hη hη1 hν hcl H q _ es Xs
    · exact tendsto_weight_pos K hGT hDN W hW H hm'.1 (by omega) es Xs
  · have hm' : ¬ (1 ≤ l ∧ l ≤ j + 2 ∧ (j + 2 - l) % 2 = 0) := hm
    rw [seriesForms, if_neg hm']
    refine Tendsto.congr (fun Lc => (dirDeriv_torusPj_eq_zero K hP W H Lc hcl' hm es Xs).symm) ?_
    exact tendsto_const_nhds

/-- Two torus block averages have the same coefficients. -/
theorem torus_unique (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {Lc : ℕ+}
    {P P' : ℕ → Field (Torus Lc) (Lie N) → ℝ} (h : IsTorusBlockAverage K W Lc P)
    (h' : IsTorusBlockAverage K W Lc P') (j : ℕ) (B : Field (Torus Lc) (Lie N)) : P j B = P' j B := by
  obtain ⟨-, c₀, hc₀, -, hP⟩ := h
  obtain ⟨-, c₀', hc₀', -, hP'⟩ := h'
  obtain ⟨C, β₀, hβ₀, hb⟩ := hP (min c₀ c₀') (lt_min hc₀ hc₀') (min_le_left _ _) B j
  obtain ⟨C', β₀', -, hb'⟩ := hP' (min c₀ c₀') (lt_min hc₀ hc₀') (min_le_right _ _) B j
  exact expansion_unique (a := fun j => P j B) (a' := fun j => P' j B) hβ₀
    (fun β hβ => (hb β hβ).2.2) (fun β hβ => (hb' β hβ).2.2) j le_rfl

/-- **PartSeries of l.output.** -/
theorem partSeries (K : Construction N ε) (hL : _root_.YMFlow.M2.Laplace.Stmt N ε K)
    (hGT : _root_.YMFlow.M2.GraphsTorus.Stmt N ε K) (hHG : _root_.YMFlow.M2.HeatGauss.Stmt N ε K)
    (hGB : _root_.YMFlow.M2.GraphsBound.Stmt N ε K) (hF : _root_.YMFlow.Fluctuation.Stmt N ε K)
    (hDN : DerivNorm.Stmt N) : _root_.YMFlow.M2.Output.PartSeries N ε K := by
  intro q c Cj W hW H
  have hcl := class_of hDN W hW
  have hex : IsBlockAverage K W (seriesForms K H q (W 0).kernel (actionForms W)) :=
    ⟨fun Lc j B => torusPj K W H (K.fineSide Lc) j B, fun Lc => torusBA K hL W hW H Lc,
      fun Lc j => contDiff_torusPj K hHG.1 W H Lc hcl j,
      fun j l es Xs => tendsto_series K hHG.1 hHG.2.1 hGT hF hDN W hW H j l es Xs⟩
  refine ⟨fun n => ?_, hex, fun P hP => ?_⟩
  · obtain ⟨η, hη, hη1, hcl', hin⟩ := exists_inputs hDN W hW n
    obtain ⟨ν', C, -, hB, -⟩ := hGB.2 n η (c / 2) hη hη1 (by have := (W 0).c_pos; positivity)
    exact (hB H q (W 0).kernel (actionForms W) hcl' hin).1
  · obtain ⟨Ptor, hBA, -, hlim⟩ := hP
    funext j l es
    ext Xs
    refine tendsto_nhds_unique (hlim j l es Xs) ?_
    have e : ∀ Lc : ℕ+, Ptor Lc j = torusPj K W H (K.fineSide Lc) j := fun Lc =>
      funext fun B => torus_unique K W (hBA Lc) (torusBA K hL W hW H Lc) j B
    simp only [e]
    exact tendsto_series K hHG.1 hHG.2.1 hGT hF hDN W hW H j l es Xs

end YMFlow.M2.Proofs.Output
