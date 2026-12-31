module

public import YMFlow.M3.Proofs.Ends.Retained
public import YMFlow.Lib.Ward.RV10

/-!
# l.ends, helper: the contraction of the derivatives of a function with columns

For a function `F_t` of finitely many coordinates, the sum over the coordinates of the derivatives of `F_t` times the coordinates
`ξ_r(t)` of directions `v_r(t)` is the derivative in the directions `v_r(t)`, modulo `t³` (`contr`). `iter_snoc` writes the last direction of a higher
derivative as a derivative of the function.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

/-- The last direction as a directional derivative of the function. -/
theorem iter_snoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {x : E} {m : ℕ} (hF : ContDiffAt ℝ (m + 1 : ℕ) F x)
    (v : Fin m → E) (u : E) : iteratedFDeriv ℝ (m + 1) F x (Fin.snoc v u) = iteratedFDeriv ℝ m (dd u F) x v := by
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  have h : ContDiffAt ℝ m (fderiv ℝ F) x := hF.fderiv_right (m := m) (by norm_cast)
  have e := (ContinuousLinearMap.apply ℝ ℝ u).iteratedFDeriv_comp_left h (i := m) le_rfl
  have e2 : dd u F = (ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ F := rfl
  rw [e2, e]
  rfl

theorem iter_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {x : E} (a : E) :
    iteratedFDeriv ℝ 1 F x ![a] = dd a F x := by
  rw [iteratedFDeriv_one_apply]; rfl

theorem iter_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ (2 : ℕ) F x) (b a : E) :
    iteratedFDeriv ℝ 2 F x ![b, a] = dd b (dd a F) x := by
  have e : (![b, a] : Fin 2 → E) = Fin.snoc ![b] a := by funext i; fin_cases i <;> rfl
  rw [e, iter_snoc hF]
  exact iter_one b

theorem iter_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ (3 : ℕ) F x) (c b a : E) :
    iteratedFDeriv ℝ 3 F x ![c, b, a] = dd c (dd b (dd a F)) x := by
  have e : (![c, b, a] : Fin 3 → E) = Fin.snoc ![c, b] a := by funext i; fin_cases i <;> rfl
  rw [e, iter_snoc hF]
  exact iter_two (contDiffAt_dd (m := 2) hF (by norm_num) a) c b

theorem iter_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ (4 : ℕ) F x) (d c b a : E) :
    iteratedFDeriv ℝ 4 F x ![d, c, b, a] = dd d (dd c (dd b (dd a F))) x := by
  have e : (![d, c, b, a] : Fin 4 → E) = Fin.snoc ![d, c, b] a := by funext i; fin_cases i <;> rfl
  rw [e, iter_snoc hF]
  exact iter_three (contDiffAt_dd (m := 3) hF (by norm_num) a) d c b

theorem tT_fprod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiffAt ℝ 2 (f i) 0) :
    (tT fun t => ∏ i ∈ s, f i t) = ∏ i ∈ s, tT (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rw [tT_const, one_smul]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [tT_mul (hf a) (contDiffAt_prod fun i _ => hf i), ih]

section Contr

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The coordinate directions. -/
@[expose] def vb (k : κ × LieIdx N) : κ → Lie N := Pi.single k.1 (lieBasis N k.2)

/-- The expansion of a direction in its coordinates. -/
theorem vb_expand (v : κ → Lie N) : ∑ k : κ × LieIdx N, inner ℝ (lieBasis N k.2) (v k.1) • vb k = v := by
  funext j
  rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · refine Eq.trans ?_ ((lieBasis N).sum_repr (v j))
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [vb, OrthonormalBasis.repr_apply_apply]
  · intro k _ hk
    exact Finset.sum_eq_zero fun a _ => by simp [vb, Pi.single_eq_of_ne hk.symm]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- **The contraction of the derivatives with the coordinates of directions.** -/
theorem contr {F : ℝ → (κ → Lie N) → ℝ} {m : ℕ}
    (hF : ∀ i : Fin m → κ × LieIdx N, ContDiffAt ℝ 2 (fun t => iteratedFDeriv ℝ m (F t) 0 fun r => vb (i r)) 0)
    {v : Fin m → ℝ → κ → Lie N} (hv : ∀ r k, ContDiffAt ℝ 2 (fun t => inner ℝ (lieBasis N (Prod.snd k)) (v r t k.1)) 0) :
    ∑ i : Fin m → κ × LieIdx N, (∏ r, tT fun t => inner ℝ (lieBasis N (i r).2) (v r t (i r).1)) *
      (tT fun t => iteratedFDeriv ℝ m (F t) 0 fun r => vb (i r)) = tT fun t => iteratedFDeriv ℝ m (F t) 0 fun r => v r t := by
  have e : ∀ i : Fin m → κ × LieIdx N, (∏ r, tT fun t => inner ℝ (lieBasis N (i r).2) (v r t (i r).1)) *
      (tT fun t => iteratedFDeriv ℝ m (F t) 0 fun r => vb (i r)) =
      tT fun t => (∏ r, inner ℝ (lieBasis N (i r).2) (v r t (i r).1)) * iteratedFDeriv ℝ m (F t) 0 fun r => vb (i r) := fun i => by
    rw [tT_mul (contDiffAt_prod fun r _ => hv r (i r)) (hF i), tT_fprod (f := fun r t => inner ℝ (lieBasis N (i r).2) (v r t (i r).1)) _ fun r => hv r (i r)]
  rw [Finset.sum_congr rfl fun i _ => e i, ← tT_sum _ _ fun i => (contDiffAt_prod fun r _ => hv r (i r)).mul (hF i)]
  refine congrArg tT (funext fun t => ?_)
  conv_rhs => rw [show (fun r => v r t) = fun r => ∑ k : κ × LieIdx N, inner ℝ (lieBasis N k.2) (v r t k.1) • vb k from
    funext fun r => (vb_expand (v r t)).symm]
  rw [ContinuousMultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

/-- The derivatives in smooth directions are smooth in `t`. -/
theorem contr_smooth {F : ℝ → (κ → Lie N) → ℝ} {m : ℕ}
    (hF : ∀ i : Fin m → κ × LieIdx N, ContDiffAt ℝ 2 (fun t => iteratedFDeriv ℝ m (F t) 0 fun r => vb (i r)) 0)
    {v : Fin m → ℝ → κ → Lie N} (hv : ∀ r k, ContDiffAt ℝ 2 (fun t => inner ℝ (lieBasis N (Prod.snd k)) (v r t k.1)) 0) :
    ContDiffAt ℝ 2 (fun t => iteratedFDeriv ℝ m (F t) 0 fun r => v r t) 0 := by
  have e : (fun t => iteratedFDeriv ℝ m (F t) 0 fun r => v r t) = fun t => ∑ i : Fin m → κ × LieIdx N,
      (∏ r, inner ℝ (lieBasis N (i r).2) (v r t (i r).1)) * iteratedFDeriv ℝ m (F t) 0 fun r => vb (i r) := funext fun t => by
    conv_lhs => rw [show (fun r => v r t) = fun r => ∑ k : κ × LieIdx N, inner ℝ (lieBasis N k.2) (v r t k.1) • vb k from
      funext fun r => (vb_expand (v r t)).symm]
    rw [ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rw [e]
  exact ContDiffAt.sum fun i _ => (contDiffAt_prod fun r _ => hv r (i r)).mul (hF i)

end Contr

end YMFlow.M3.Proofs.Ends
