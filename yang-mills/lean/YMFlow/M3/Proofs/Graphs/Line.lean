module

public import YMFlow.M3.Proofs.Graphs.TreeT
public import YMFlow.Paper.Defs.AppBGraph2

/-!
# x.graphs, stage 6n: the line

The coefficients `lineCoef` of `Π𝒢^𝒯Π*` at `Ũ^{(t)}` are those of the kernel `𝒢` of the fine lattice in the rotated coordinates
(`line_T`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory Filter
open scoped Classical Topology

variable {N : ℕ}

/-- The coefficients of a double sum of products of three factors. -/
theorem tri_sum {A B : Type} (f : ℕ → A → ℝ) (g : ℕ → A → B → ℝ) (h : ℕ → B → ℝ)
    (hs : ∀ a a' a'' : ℕ, a + a' + a'' ≤ 2 → Summable fun p : A × B => |f a p.1 * g a' p.1 p.2 * h a'' p.2|) (n : Fin 3) :
    (∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), if (a : ℕ) + a' ≤ n then ∑' k : A, ∑' l : B, f a k * g a' k l * h (n - a - a') l else 0) =
      ∑' p : A × B, (T3.mk (fun a => f a p.1) * T3.mk (fun a => g a p.1 p.2) * T3.mk (fun a => h a p.2)) n := by
  have h1 : ∀ a a' : Fin (n + 1), Summable fun p : A × B =>
      if (a : ℕ) + a' ≤ n then f a p.1 * g a' p.1 p.2 * h (n - a - a') p.2 else 0 := fun a a' => by
    by_cases q : (a : ℕ) + a' ≤ n
    · simp only [if_pos q]
      exact (hs a a' (n - a - a') (by omega)).of_abs
    · simp only [if_neg q]
      exact summable_zero
  have h2 : ∀ a a' : Fin (n + 1), (if (a : ℕ) + a' ≤ n then ∑' k : A, ∑' l : B, f a k * g a' k l * h (n - a - a') l else 0) =
      ∑' p : A × B, if (a : ℕ) + a' ≤ n then f a p.1 * g a' p.1 p.2 * h (n - a - a') p.2 else 0 := fun a a' => by
    by_cases q : (a : ℕ) + a' ≤ n
    · simp only [if_pos q]
      exact ((hs a a' (n - a - a') (by omega)).of_abs.tsum_prod).symm
    · simp only [if_neg q, tsum_zero]
  simp only [h2]
  rw [← (hasSum_sum fun a _ => hasSum_sum fun a' _ => (h1 a a').hasSum).tsum_eq]
  refine tsum_congr fun p => ?_
  fin_cases n
  · simp [T3.mk]
  · simp [Fin.sum_univ_succ, T3.mk]
    ring
  · simp [Fin.sum_univ_succ, T3.mk]
    ring

section

variable {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {δ c' : ℝ} {C : ℕ → ℝ} {inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ}
  (hc : IsGaugeCondOn (InCoarseZ K.b) (tgo N K.b) δ c' C (gk inv)) (hN : 0 < N)
  (hδ : 0 < δ) (hc0 : 0 < c') [Nonempty (LieIdx N)] [Nontrivial (CV N)] (H : HaarChart N) (h : IsTreeInv0 K W0 X G0)

theorem trip_val {A B : WTy} (u : A.ι → T3) (g : A ⟶ B) (v : B.ι → T3) (hu : Vd A.w u) (hv : Vg B.w v) :
    (Sm fun p : A.ι × B.ι => u p.1 * g.m p.1 p.2 * v p.2) ∧
      ∑' p : A.ι × B.ι, u p.1 * g.m p.1 p.2 * v p.2 = ∑' k, u k * ∑' l, g.m k l * v l := by
  have h1 := trip_dlg A.h B.h hu g.ll.1 hv
  refine ⟨h1.2.2, h1.2.2.tsum_prod.trans (tsum_congr fun k => ?_)⟩
  rw [← (h1.2.1 k).summable.tsum_mul_left]
  exact tsum_congr fun l => mul_assoc _ _ _

omit [Nontrivial (CV N)] in
include hc hN hδ hc0 H in
theorem pz_T3 (i k : FLab N) : T3.mk (fun n => insertCoef (fun U => gaugeProjZ (tgo N K.b) (gk inv) K.b U i k) n (magTildeA1 K.b X)) =
    (pH hc hN hδ hc0 (YMFlow.Lib.Misc.K_b_pos K) X).m i k :=
  (insertCoef_T3 _ _).trans (ins_pz hc hN hδ hc0 (YMFlow.Lib.Misc.K_b_pos K) X H i k).2

include hc hN hδ hc0 H in
/-- **The line.** -/
theorem line_T (hs : ∀ (a a' a'' : ℕ) (i j : FLab N), a + a' + a'' ≤ 2 → Summable fun p : FLab N × FLab N =>
      |insertCoef (fun U => gaugeProjZ (tgo N K.b) (gk inv) K.b U i p.1) a (magTildeA1 K.b X) * treeInvExt K W0 X G0 a' p.1 p.2 *
        insertCoef (fun U => gaugeProjZ (tgo N K.b) (gk inv) K.b U j p.2) a'' (magTildeA1 K.b X)|) (i j : FLab N) :
    T3.mk (fun n => lineCoef K W0 X (tgo N K.b) (gk inv) G0 n i j) =
      ∑ β, ∑ γ, Rt K.b X i.1 β i.2 * Rt K.b X j.1 γ j.2 * (mG h).m (i.1, β) (j.1, γ) := by
  set P := pH hc hN hδ hc0 (YMFlow.Lib.Misc.K_b_pos K) X with hP
  have e1 : T3.mk (fun n => lineCoef K W0 X (tgo N K.b) (gk inv) G0 n i j) = (P ≫ mT h ≫ tr' P).m i j := by
    have h1 := trip_val (A := Fw N) (B := Fw N) (P.m i) (mT h) (P.m j) (P.ll.row (Fw N).h i) (P.ll.row (Fw N).h j).vg
    refine Eq.trans ?_ h1.2
    refine T3.ext fun n => ?_
    rw [T3.tsum_apply h1.1.summable]
    refine (tri_sum (fun a k => insertCoef (fun U => gaugeProjZ (tgo N K.b) (gk inv) K.b U i k) a (magTildeA1 K.b X))
      (fun a k l => treeInvExt K W0 X G0 a k l)
      (fun a l => insertCoef (fun U => gaugeProjZ (tgo N K.b) (gk inv) K.b U j l) a (magTildeA1 K.b X))
      (fun a a' a'' q => hs a a' a'' i j q) n).trans (tsum_congr fun p => ?_)
    rw [pz_T3 hc hN hδ hc0 H, pz_T3 hc hN hδ hc0 H, tree_T H h]
  have e2 : P = tr' (mR K X) ≫ mP K X ≫ mR K X := pH_eq K hc hN hδ hc0 X H
  have e3 : P ≫ mT h ≫ tr' P = tr' (mR K X) ≫ mG h ≫ mR K X := by
    have hp : tr' (mP K X) = mP K X := LapInv.proj_sym (lap K X)
    rw [e2]
    unfold mT mG
    simp only [tr'_comp, tr'_tr', hp, Category.assoc]
    rw [asc2 (mR_r K X), Category.id_comp, asc2 (mR_r K X), Category.id_comp]
  rw [e1, e3, rot_m]

end

end YMFlow.M3.Proofs.Graphs
