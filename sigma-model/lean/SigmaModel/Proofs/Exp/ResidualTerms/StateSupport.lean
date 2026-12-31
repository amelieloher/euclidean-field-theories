module

public import SigmaModel.Proofs.Exp.ResidualTerms.StateEstimate
public import SigmaModel.Proofs.Exp.ResidualTerms.ResidualSupport

/-!
# The connected raw support of the residual exponent (L1621–L1625)

The elementary matrices are connected-entry families on the graph of short
projected links. The full raw-support coefficient therefore vanishes unless
the raw graph is connected and the starting block belongs to it.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {X : StepOn 𝕜 n G G'} (s : StepState n G G') (m : ℕ) (K : ℝ)
  (h : Inputs X m K) (hc : X.T.IsCoarse X.g X.T') (P : Finset G')

theorem residual_disconnected (q : ℝ) (hq : 1 ≤ q) (hK : 1 ≤ K)
    (hM : 100 * X.g.side ≤ X.M)
    (he' : q ^ 2 * K * Real.exp (-(X.M : ℝ) / K) < 1)
    (hdisc : ¬ ((coarseGraph X.T' (X.M / X.g.side)).induce (P : Set G')).Connected)
    (hs : StateSeries s m K h hc P (X.walkT s P) (fun i => X.coord s.V s.q i) (fun i => X.mu s i))
    (o : G') : X.resExp s o P = 0 := by
  let J := X.freeIn s P
  let F := (coarseGraph X.T' (X.M / X.g.side)).induce (P : Set G')
  let a := blockIn X s h.grid hc P
  have hlink (i j : J) (hij : X.T.dist i j ≤ 2 * X.range) :
      a i = a j ∨ F.Adj (a i) (a j) := by
    by_cases he : a i = a j
    · exact Or.inl he
    · refine Or.inr ⟨fun hh => he (Subtype.ext hh), ?_⟩
      exact short_link_projects X.g h.grid X.T X.T' hc X.M hM i j hij
  let SA := stateA X s h.grid hc P
  let SC := stateC X s h.grid hc P
  let SU := stateU X s h.grid hc P
  let SH := stateH X s h.grid hc P
  have hA : Supported F a SA := Supported.masked F a _ fun i j hij =>
    hlink i j ((h.range i j hij).trans (by exact_mod_cast (by omega : X.range ≤ 2 * X.range)))
  have hC (v : ℝ) : Supported F a (SC v) := Supported.masked F a _ fun i j hij => by
    apply hlink
    have hh : X.T.dist i j ≤ X.range := by
      by_contra! hf
      exact hij (windowCov_range X.prec X.T (X.free s.B s.m) X.range v i j hf)
    exact hh.trans (by exact_mod_cast (by omega : X.range ≤ 2 * X.range))
  have hU (v : ℝ) : Supported F a (SU v) := Supported.masked F a _ fun i j hij => by
    apply hlink
    by_contra! hf
    exact hij (windowDefect_range X.prec X.T (X.free s.B s.m) X.range
      (Nat.cast_nonneg _) v h.range i j hf)
  let B := q ^ 2 * K
  let e := B * Real.exp (-(X.M : ℝ) / K)
  have he : 0 ≤ e := by dsimp [e, B]; positivity
  have hUr : RowBound q (SU 0) e := by
    simpa [SU, e, B] using stateU_rows s m K h hc P q hq 0 le_rfl
  have hAr : RowBound q SA B := stateA_rows s m K h hc P q hq
  have hword (k : ℕ) : RowBound q (fun R => (-SU 0 R) ^ k * SA R) (e ^ k * B) :=
    (hUr.neg.pow hq k).mul hq hAr
  have hsword := (summable_geometric_of_lt_one he he').mul_right B
  obtain ⟨habs, _⟩ := RowBound.tsum hq (fun k : ℕ => fun R => (-SU 0 R) ^ k * SA R) _ hsword hword
  have hH : Supported F a SH := Supported.inverse_mul F a (hU 0) hA
    (stateU_unit s m K h hc P) habs
  have hzero (i : J) :
      coefficient (fun R : Finset P => fullResidual X s h.grid hc P s.V R i) Finset.univ = 0 :=
    residualAt_disconnected F a hdisc hH hA hC hU X.b (X.walkT s P)
      (fun i => X.coord s.V s.q i) (fun i => X.mu s i)
      hs.scalar0 hs.scalar1 hs.integrable hs.trace hs.tangentξ hs.tangentμ i
  rw [residual_coefficient X s h.grid hc P s.V o (fun R => h.unit s (R.image Subtype.val))]
  unfold coefficient
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : X.T.blockOf X.g X.T' i = o
  · simpa only [hi, ite_true, coefficient] using hzero i
  · simp [hi]

include h hc in
theorem residual_root_absent (V : Config G' n) (o : G') (ho : o ∉ P) :
    X.resExp {s with V := V} o P = 0 := by
  rw [residual_coefficient X s h.grid hc P V o (fun R => h.unit s (R.image Subtype.val))]
  have he (R : Finset P) : (∑ i : X.freeIn s P,
      if X.T.blockOf X.g X.T' i = o then fullResidual X s h.grid hc P V R i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : X.T.blockOf X.g X.T' i ≠ o := fun he => ho
      (he ▸ ((mem_freeIn_iff X s h.grid hc P i).mp i.property).2)
    simp [hne]
  unfold coefficient
  apply Finset.sum_eq_zero
  intro R _
  calc
    _ = (-1 : ℝ) ^ (Finset.univ \ R).card * 0 := congrArg (fun a => _ * a) (he R)
    _ = 0 := mul_zero _

end SigmaModel.ResidualWalks
