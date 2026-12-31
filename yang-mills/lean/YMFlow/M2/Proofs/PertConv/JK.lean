module

public import YMFlow.M2.Proofs.PertConv.Solve
public import YMFlow.M1.Statements.Gauss
import YMFlow.Lib.Resolvent.Resolvent09
public import YMFlow.Lib.Torus.Torus01

/-!
# x.pertconv, helper: the kernels `J_m` and the pull-back estimates

All `K_m` are in one class (l.km (ii)), so the single steps `J_m` decay uniformly (l.fluctuation (i);
as ScalingAll/JFam `single_decay`, copied and specialised) and have uniformly bounded row and column sums.
`PullP p P`: the estimate of l.scaling (i) (degree `≥ 3`) or (ii) (degree two, Maxwell coefficient `0`) for
a predicate `P` preserved by every `J ∈ JFam`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- All `K_m` lie in one class (l.km (ii)). -/
theorem kseq_class {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K) :
    ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ ∀ m, InClass η ν (Kseq K.params m) := by
  obtain ⟨-, -, c, ν, C, hc, hc1, hν, -, hm, -⟩ := hKm
  exact ⟨c, ν, hc, hc1, hν, fun m => ((hm m 0).1).2.1⟩

/-- Uniform decay of the single steps (copied from ScalingAll/JFam `single_decay`). -/
theorem jseq_decay {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) :
    ∃ c0 C0 : ℝ, 0 < c0 ∧ 0 < C0 ∧ ∀ (m : ℕ) (e f : Link ℤ),
      |Jseq K.params m e f| ≤ C0 * Real.exp (-(c0 * (pdist e.1 (coarseZ K.params.b f.1) : ℝ))) := by
  obtain ⟨η, ν, hη, hη1, hν, hcl⟩ := kseq_class hKm
  obtain ⟨c, C, hc, hB⟩ := hFl η ν hη hη1 hν
  refine ⟨c, max C 1, hc, lt_of_lt_of_le one_pos (le_max_right _ _), fun m e f => ?_⟩
  refine ((hB _ (hcl m)).1.2.2.2.2.1 e f).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

theorem one_le_b (K : Construction N ε) : 1 ≤ K.params.b := by
  have := K.three_le_b
  show 1 ≤ K.b
  omega

/-- Uniform row and column sums of the single steps. -/
theorem jseq_rowcol {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) :
    ∃ a : ℝ, ∀ m, Lib.Torus.RowB (Jseq K.params m) a ∧ Lib.Torus.ColB (Jseq K.params m) a := by
  obtain ⟨c0, C0, hc0, hC0, hd⟩ := jseq_decay hKm hFl
  exact ⟨_, fun m => Lib.Resolvent.rowB_colB_of_decay (one_le_b K) hc0 hC0.le (hd m)⟩

/-- The pull-back estimate of l.scaling for a predicate `P`. -/
def PullP {l : ℕ} (p : BlockParams) (P : Form N l → Prop) : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ c ν' C : ℝ, 0 < c ∧ 0 < ν' ∧ 0 < C ∧
    ∀ (j : ℕ) (J : Kern), J ∈ M2.ScalingAll.JFam p j → ∀ F : Form N l, P F → F.wnorm ν ≠ ⊤ →
      M2.ScalingAll.AbsConv J F ∧ P (formPullK J F) ∧
        (formPullK J F).wnorm ν' ≤ ENNReal.ofReal (C * Real.exp (-(c * j))) * F.wnorm ν

/-- The predicate of degree `l + 1 ≥ 3`. -/
def P3 {l : ℕ} (F : Form N (l + 1)) : Prop := F.TransInv ∧ F.VanishesOnGrad

/-- The predicate of degree two. -/
def P2 (F : Form N 2) : Prop :=
  F.IsSymm ∧ F.TransInv ∧ F.SymInv ∧ F.ConjInv ∧ F.VanishesOnGrad ∧
    (M2.QuadForm.formKern F).HasMaxwell 0

theorem pullP_three {p : BlockParams} (hI : M2.ScalingAll.PartI N p) {l : ℕ} (hl : 2 ≤ l) :
    PullP p (P3 (N := N) (l := l)) := fun ν hν => by
  obtain ⟨c, ν', C, hc, hν', hC, h⟩ := hI l hl ν hν
  refine ⟨c, ν', C, hc, hν', hC, fun j J hJ F hF hfin => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := h j J hJ F hF.1 hF.2 hfin
  exact ⟨h1, ⟨h2, h3⟩, h4⟩

theorem pullP_two {p : BlockParams} (hII : M2.ScalingAll.PartII N p) : PullP p (P2 (N := N)) :=
  fun ν hν => by
  obtain ⟨c, ν', C, hc, hν', hC, h⟩ := hII ν hν
  refine ⟨c, ν', C, hc, hν', hC, fun j J hJ F hF hfin => ?_⟩
  obtain ⟨hs, ht, hsy, hcj, hv, hM⟩ := hF
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9⟩ := h j J hJ F hs ht hsy hcj hv hfin
  exact ⟨h1, ⟨h2, h3, h4, h5, h6, h8 0 hM⟩, h9 hM⟩

end YMFlow.M2.Proofs.PertConv
