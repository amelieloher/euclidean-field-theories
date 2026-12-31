module

public import YMFlow.Lib.Laplace.RQ20
public import YMFlow.M3.Proofs.Reproduction.Glob
public import YMFlow.M3.Proofs.Reproduction.Gauge
public import YMFlow.M3.Proofs.Reproduction.Limits
public import YMFlow.M3.Statements.Frames

/-!
# Assembly of x.reproduction

(i) `exists_niceExp` and `isLaplaceCoeffs_of_nice`; (iii) `part_iii` with `exists_niceExp` for the actions
`W_{∞,0..q}`; (ii) `part_ii_of`, from `LaplaceConj`, the invariance of the Laplace integral under constant conjugation (M2 l.output
(i); library `YMFlow.Lib.SUChart.laplaceInt_conj`, applied in the main file).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Reproduction

variable {N : ℕ} {ε : ℝ}

/-- **Part (i).** -/
theorem part_i (K : Construction N ε) (hCF : _root_.YMFlow.M2.CriticalField.Stmt N ε K)
    (hLR : _root_.YMFlow.M2.LaplaceRadius.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : _root_.YMFlow.M2.PertFlow K q)
    (L : ℕ+) : ∃ F, IsLaplaceCoeffs K (fun h : Fin 3 => Fd.Winf ⟨h, by omega⟩) L F := by
  obtain ⟨γ, hγ⟩ := YMFlow.Lib.Laplace.exists_niceExp K hCF hLR (by omega) Fd (fun h : Fin 3 => Fd.Winf ⟨h, by omega⟩)
    (congrArg Fd.Winf (Fin.ext (by simp))) L
  exact isLaplaceCoeffs_of_nice K hLR _ hγ

/-- The invariance of the Laplace integral at `V = exp(β^{-1/2}B)` under the constant adjoint action (the shape of
M2 l.output (i), library `YMFlow.Lib.SUChart.laplaceInt_conj`). -/
def LaplaceConj (K : Construction N ε) : Prop :=
  ∀ {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+) (g : SU N) {c' : ℝ},
    0 ≤ c' → c' ≤ K.δ₀ / 4 → ∀ (β : ℝ) (B : Field (Torus Lc) (Lie N)),
      laplaceInt K W Lc c' β (fun f => adSU g (B f)) = laplaceInt K W Lc c' β B

/-- The invariance in the form of `part_ii_of`: at the coarse field `exp B`, for `β > 0`. -/
theorem laplaceIntV_conj (K : Construction N ε) (hLC : LaplaceConj K) {c : ℝ} {Cj : ℕ → ℝ}
    (W : Fin 3 → LocalAction N c Cj) (L : ℕ+) (g : SU N) (c' : ℝ) (hc' : 0 < c') (hcδ : c' ≤ K.δ₀ / 4) (β : ℝ)
    (hβ : 0 < β) (B : Field (Torus L) (Lie N)) :
    laplaceIntV K W L c' β (expField (YMFlow.Lib.Laplace.adFieldL g B)) = laplaceIntV K W L c' β (expField B) := by
  have hs : β ^ (-(1 : ℝ) / 2) * β ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hβ]; norm_num
  have e : ∀ B' : Field (Torus L) (Lie N),
      laplaceIntV K W L c' β (expField B') = laplaceInt K W L c' β (β ^ ((1 : ℝ) / 2) • B') := by
    intro B'; rw [laplaceInt_eq_V, smul_smul, hs, one_smul]
  have ha : (fun f => adSU g ((β ^ ((1 : ℝ) / 2) • B) f)) = β ^ ((1 : ℝ) / 2) • YMFlow.Lib.Laplace.adFieldL g B := by
    rw [← map_smul]; rfl
  rw [e, e, ← ha]
  exact hLC W L g hc'.le hcδ β _

/-- **x.reproduction, given the invariance of the Laplace integral under constant conjugation.** -/
theorem stmt_of_conj (K : Construction N ε) (hCF : _root_.YMFlow.M2.CriticalField.Stmt N ε K)
    (hLR : _root_.YMFlow.M2.LaplaceRadius.Stmt N ε K) (hFS : _root_.YMFlow.M2.FlowSeries.Stmt N ε K)
    (hLC : LaplaceConj K) : _root_.YMFlow.M3.Reproduction.Stmt N ε K := by
  intro q hq Fd
  dsimp only
  refine ⟨fun L => part_i K hCF hLR hq Fd L,
    fun L F hF h f Y => part_ii_of K _ (fun g => laplaceIntV_conj K hLC _ L g) hF h f Y,
    fun Ls F hLs hF h l hl hlh es Ys => ?_⟩
  exact part_iii K hLR hFS hq Fd (fun L => YMFlow.Lib.Laplace.exists_niceExp K hCF hLR (by omega) Fd Fd.Winf rfl L) Ls F hLs hF
    h l hl hlh es Ys

end YMFlow.M3.Proofs.Reproduction
