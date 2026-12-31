module

public import YMFlow.M3.Proofs.Graphs.Walk
public import YMFlow.M1.Defs.Derivs
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Graphs.RAA2

/-!
# x.graphs, stage 2d: functions of a bounded field with a geometric approximation by local functions

`Loc q M x y f`: for every `n` the function `f` is the sum of a function of the links within distance `n` of `x` and of a
function whose derivatives of order `l` at `0` are at most `M_l (1+n)^l qⁿ`. Such a function has the derivatives of
`IsGaugeCondOn`: they are the absolutely convergent sums of the coordinate derivatives, which decay exponentially.
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow Filter Topology
open scoped ContDiff ENNReal

variable {N : ℕ} {R : Type} [CommRing R] [CoordAbs R]

/-! ## Coordinate fields and truncation -/

omit [CommRing R] [CoordAbs R] in
theorem norm_trunc_le (S : Set (Link R)) (A : AF R N) : ‖trunc S A‖ ≤ ‖A‖ :=
  lp.norm_le_of_forall_le (norm_nonneg _) fun e => by
    classical
    rw [trunc_apply]
    split_ifs
    · exact le_infNorm A e
    · simp

omit [CommRing R] [CoordAbs R] in
theorem trunc_finset (S : Finset (Link R)) (A : AF R N) : trunc (S : Set (Link R)) A = ∑ e ∈ S, sgl e (A e) := by
  classical
  apply lp.ext
  funext e
  rw [trunc_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [sgl_apply, Finset.mem_coe]
  rw [Finset.sum_ite_eq]

/-! ## The derivatives of a function with a geometric approximation -/

/-- The sum over all tuples of links. -/
theorem Loc.tsum_formula [YMFlow.M2.CoordAbsLaws R] {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {M : ℕ → ℝ} (hM : ∀ l, 0 ≤ M l)
    {x y : Pt R} {f : AF R N → ℝ} (h : Loc q M x y f) (hfin : ∀ n, {e : Link R | pdist x e.1 ≤ n}.Finite)
    (hsum : ∀ a : ℝ, 0 < a → Summable fun e : Link R => Real.exp (-(a * (pdist x e.1 : ℝ))))
    {l : ℕ} (v : Fin l → AF R N) :
    Summable (fun es : Fin l → Link R => |iteratedFDeriv ℝ l f 0 fun r => sgl (es r) (v r (es r))|) ∧
    iteratedFDeriv ℝ l f 0 v = ∑' es : Fin l → Link R, iteratedFDeriv ℝ l f 0 fun r => sgl (es r) (v r (es r)) := by
  classical
  have hs : Summable (fun es : Fin l → Link R => |iteratedFDeriv ℝ l f 0 fun r => sgl (es r) (v r (es r))|) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact Summable.of_finite
    obtain ⟨C, hC, hab⟩ := exists_absorb hq hq1 l
    have hk : 0 < -Real.log q / 2 := by have := Real.log_neg hq hq1; linarith
    have hlr : (0 : ℝ) < l := by exact_mod_cast hl
    have hS := YMFlow.Lib.Series.summable_pi_prod_TaylorRules _ (hsum (-Real.log q / 2 / l) (by positivity))
      (fun _ => Real.exp_nonneg _) l
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun es => ?_)
      (hS.mul_left (M l * C * ∏ r, ‖v r‖))
    haveI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    obtain ⟨r, hr⟩ := Finite.exists_max fun r => pdist x (es r).1
    refine (h.single_bound es _ (Or.inr ⟨r, rfl⟩)).trans ?_
    have h1 : ∏ r, ‖v r (es r)‖ ≤ ∏ r, ‖v r‖ := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => le_infNorm _ _
    have h2 : Real.exp (-(-Real.log q / 2 * (pdist x (es r).1 : ℝ))) ≤
        ∏ i, Real.exp (-(-Real.log q / 2 / l * (pdist x (es i).1 : ℝ))) := by
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.2 ?_
      rw [Finset.sum_neg_distrib, neg_le_neg_iff, ← Finset.mul_sum]
      have h3 : ∑ i, (pdist x (es i).1 : ℝ) ≤ l * pdist x (es r).1 := by
        refine (Finset.sum_le_sum fun i _ => (Nat.cast_le (α := ℝ)).2 (hr i)).trans (le_of_eq ?_)
        simp
      calc -Real.log q / 2 / l * ∑ i, (pdist x (es i).1 : ℝ) ≤ -Real.log q / 2 / l * (l * pdist x (es r).1) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by field_simp
    calc M l * (1 + ((pdist x (es r).1 - 1 : ℕ) : ℝ)) ^ l * q ^ (pdist x (es r).1 - 1) * ∏ r, ‖v r (es r)‖
        ≤ M l * (C * ∏ i, Real.exp (-(-Real.log q / 2 / l * (pdist x (es i).1 : ℝ)))) * ∏ r, ‖v r‖ := by
          refine mul_le_mul ?_ h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_
          · rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left ((hab _).trans (mul_le_mul_of_nonneg_left h2 hC)) (hM l)
          · exact mul_nonneg (hM l) (mul_nonneg hC (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _))
      _ = _ := by ring
  refine ⟨hs, ?_⟩
  let S : ℕ → Finset (Link R) := fun n => (hfin n).toFinset
  have hSm : ∀ n e, e ∈ S n ↔ pdist x e.1 ≤ n := fun n e => by simp [S]
  have hpart : ∀ n, ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S n),
      iteratedFDeriv ℝ l f 0 (fun r => sgl (es r) (v r (es r))) =
      iteratedFDeriv ℝ l f 0 fun r => trunc {e | pdist x e.1 ≤ n} (v r) := by
    intro n
    have e1 : ∀ r, trunc {e : Link R | pdist x e.1 ≤ n} (v r) = ∑ e ∈ S n, sgl e (v r e) := by
      intro r
      have hset : {e : Link R | pdist x e.1 ≤ n} = (S n : Set (Link R)) := by ext e; simp [S]
      rw [hset, trunc_finset]
    simp only [e1]
    rw [ContinuousMultilinearMap.map_sum_finset]
  have hto : Tendsto (fun n => Fintype.piFinset (fun _ : Fin l => S n)) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun m n hmn => Fintype.piFinset_subset _ _ fun _ e he => ?_) fun es => ?_
    · rw [hSm] at he ⊢; omega
    · refine ⟨Finset.univ.sup fun r => pdist x (es r).1, Fintype.mem_piFinset.2 fun r => (hSm _ _).2 ?_⟩
      exact Finset.le_sup (f := fun r => pdist x (es r).1) (Finset.mem_univ r)
  have hlim1 := (hs.of_abs.hasSum.comp hto)
  have hlim2 : Tendsto (fun n => iteratedFDeriv ℝ l f 0 fun r => trunc {e : Link R | pdist x e.1 ≤ n} (v r)) atTop
      (𝓝 (iteratedFDeriv ℝ l f 0 v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨C, hC, hab⟩ := exists_absorb hq hq1 l
    have hk : 0 < -Real.log q / 2 := by have := Real.log_neg hq hq1; linarith
    have hz : Tendsto (fun n : ℕ => 2 * (M l * C) * (∏ r, ‖v r‖) *
        Real.exp (-(-Real.log q / 2 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => Real.exp (-(-Real.log q / 2 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hk)
      simpa using h0.const_mul (2 * (M l * C) * ∏ r, ‖v r‖)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
    obtain ⟨g, h', hg, hh, he, hl, -, hb⟩ := h n
    have hf : iteratedFDeriv ℝ l f 0 = iteratedFDeriv ℝ l g 0 + iteratedFDeriv ℝ l h' 0 := by
      rw [show f = g + h' from funext he]
      exact iteratedFDeriv_add_apply (hg.of_le le_top).contDiffAt (hh.of_le le_top).contDiffAt
    rw [hf, _root_.add_apply, _root_.add_apply, ← deriv_local hg hl v,
      add_sub_add_left_eq_sub]
    have hM' : ‖iteratedFDeriv ℝ l h' 0‖ ≤ M l * C * Real.exp (-(-Real.log q / 2 * ((n + 1 : ℕ) : ℝ))) := by
      refine (hb l).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hab (n + 1)) (hM l)
    have hP : 0 ≤ ∏ r, ‖v r‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have t1 : ‖iteratedFDeriv ℝ l h' 0 fun r => trunc {e : Link R | pdist x e.1 ≤ n} (v r)‖ ≤
        M l * C * Real.exp (-(-Real.log q / 2 * ((n + 1 : ℕ) : ℝ))) * ∏ r, ‖v r‖ := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul hM' ?_
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by have := hM l; positivity))
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => norm_trunc_le _ _
    have t2 : ‖iteratedFDeriv ℝ l h' 0 v‖ ≤
        M l * C * Real.exp (-(-Real.log q / 2 * ((n + 1 : ℕ) : ℝ))) * ∏ r, ‖v r‖ :=
      (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hM' hP)
    refine (norm_sub_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
    ring
  refine tendsto_nhds_unique hlim2 (hlim1.congr fun n => ?_)
  exact hpart n

/-! ## The coordinate derivatives -/

end YMFlow.M3.Proofs.Graphs
