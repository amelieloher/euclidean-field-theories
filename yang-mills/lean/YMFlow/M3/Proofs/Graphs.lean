module

public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Statements.Joint.FieldEnergyS
public import YMFlow.M3.Proofs.Graphs.Rhs

/-!
# x.graphs (e.graphs) (B:17, B:306-319)

The orthogonal and the tree gauge are gauge conditions (helper `Conds`). For the orthogonal gauge the pair `(𝒢,𝒩)` exists, is unique
(`Pair`), is a pair for the coarse translations (`Cov2`) and decays (`Frames`); the sums of `ℱ_∞` converge absolutely (`Abs`). The
identity (`Rhs`): the lines and the vertices of a vacuum graph at `Ũ^{(t)}` are those of the fine lattice at `U^{(t/b²)}`, rotated
(`Line`, `Transp`, `LogD`); the contraction does not depend on the encoding of the graph (`Contr`), so `𝔉₂` is the sum of the canonical
graphs (`Enum3`), and these are the terms of the right side (`Eval`, `Total`).
-/

public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.FieldEnergyS.Stmt N ε K) →
    (_root_.YMFlow.M2.CriticalField.Stmt N ε K) → (_root_.YMFlow.CombesThomas.Stmt) → (_root_.YMFlow.TreeGauge.Stmt N) →
    _root_.YMFlow.M3.Graphs.Stmt N ε K := by
  intro N ε K hFE _ _ _ q hq Fd X hX H
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h
    have h0 : X = 0 := Subtype.ext (Matrix.ext fun i => i.elim0)
    rw [h0, norm_zero] at hX
    exact zero_ne_one hX
  have hne : Nonempty (LieIdx N) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : X = 0 := by rw [← (lieBasis N).sum_repr X, Finset.univ_eq_empty, Finset.sum_empty]
    rw [h0, norm_zero] at hX
    exact zero_ne_one hX
  haveI : Nontrivial (CV N) := inferInstance
  refine ⟨ortho_cond (YMFlow.Lib.Misc.K_b_pos K), tree_cond (YMFlow.Lib.Misc.K_b_pos K), fun invZ invT hg G0 h => ?_⟩
  have hKD := mK_mD K (Fd.Winf 0) X H hX
  refine ⟨⟨_, _, pair_exists h hKD⟩, fun G Nk hp => ?_⟩
  obtain ⟨rfl, rfl⟩ := pair_eq h hKD hp
  obtain ⟨d1, d2⟩ := pair_decay h hKD
  have hG : ExD lF lF (tFF (tk (mG h).m)) := exd_mG h
  have hM : ExD lG lF (tGF (tk (mN K X).m)) := exd_mN K X
  have hs : ∀ i j, tFF (tk (mG h).m) i j = tFF (tk (mG h).m) j i := fun i j =>
    congrFun (congrFun (congrArg LMat.m (mG_sym h)) j) i
  refine ⟨pair_on h hKD, d1, d2, abs_conv K _ _ H X hG hM hs, pair_conv K _ _ H X hG hM hs, fun n => ?_⟩
  have hF := (hFE q hq Fd _ _ _ hg X hX H G0 h).1 2
  obtain ⟨δ, c, hδ, hc, C, -, hc', -⟩ := hg
  exact identity (inv := invZ) hc' hN hδ hc h hKD hF rfl rfl n

end YMFlow.M3.Proofs.Graphs
