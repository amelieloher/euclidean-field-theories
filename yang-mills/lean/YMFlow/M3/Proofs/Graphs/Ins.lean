module

public import YMFlow.M3.Proofs.Graphs.Rot
public import YMFlow.Lib.Ward.RV5
public import YMFlow.Paper.Defs.AppBGraph

/-!
# x.graphs, stage 6f: insertion of a field into a Taylor series

`insC F A` is the power series modulo `t³` of `F(tA)` obtained by insertion: the sums over the links of the derivatives of `F` at `0` in
the directions `A_e`. On the functions with smooth slices and absolutely convergent sums (`IC`) it is additive and multiplicative
(`IC.mul`), and for a function of finitely many links it is the Taylor expansion of `t ↦ F(tA)` (`insC_loc`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow YMFlow.Lib.Ward Filter
open YMFlow.Lib.Taylor (dD SmL sliceX fieldsL atI extK)
open scoped Topology

variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

/-- The power series of `F(tA)` by insertion. -/
def insC (F : (Ix → Lie N) → ℝ) (A : Ix → Lie N) : T3 :=
  T3.mk ![F 0, ∑' e, dD F 0 [(e, A e)], (1 / 2) * ∑' p : Ix × Ix, dD F 0 [(p.1, A p.1), (p.2, A p.2)]]

theorem insC_one (F : (Ix → Lie N) → ℝ) (A : Ix → Lie N) : insC F A 1 = ∑' e, dD F 0 [(e, A e)] := rfl

theorem insC_two (F : (Ix → Lie N) → ℝ) (A : Ix → Lie N) :
    insC F A 2 = 1 / 2 * ∑' p : Ix × Ix, dD F 0 [(p.1, A p.1), (p.2, A p.2)] := rfl

/-- The functions into which `A` can be inserted up to the order two. -/
structure IC (F : (Ix → Lie N) → ℝ) (A : Ix → Lie N) : Prop where
  sm : ∀ l : List (Ix × Lie N), SmL 2 F 0 l
  s1 : Summable fun e => dD F 0 [(e, A e)]
  s2 : Summable fun p : Ix × Ix => dD F 0 [(p.1, A p.1), (p.2, A p.2)]

variable {F G : (Ix → Lie N) → ℝ} {A : Ix → Lie N}

omit [DecidableEq Ix] in
/-- Products of absolutely convergent sums. -/
theorem hasSum_prodR {f g : Ix → ℝ} (h1 : Summable f) (h2 : Summable g) :
    HasSum (fun p : Ix × Ix => f p.1 * g p.2) ((∑' e, f e) * ∑' e, g e) :=
  h1.hasSum.mul h2.hasSum (summable_mul_of_summable_norm h1.norm h2.norm)

namespace IC

theorem const (r : ℝ) (A : Ix → Lie N) : IC (fun _ => r) A where
  sm _ := contDiffAt_const
  s1 := summable_zero.congr fun e => (by
    unfold dD; rw [show sliceX (fun _ : Ix → Lie N => r) 0 (fieldsL [(e, A e)]) = fun _ => r from rfl]
    exact (congrFun (congrArg DFunLike.coe (congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (n := 1) one_ne_zero r) 0)) _).symm)
  s2 := summable_zero.congr fun p => (by
    unfold dD; rw [show sliceX (fun _ : Ix → Lie N => r) 0 (fieldsL [(p.1, A p.1), (p.2, A p.2)]) = fun _ => r from rfl]
    exact (congrFun (congrArg DFunLike.coe (congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (n := 2) two_ne_zero r) 0)) _).symm)

theorem dD1_add (hF : IC F A) (hG : IC G A) (e : Ix) :
    dD (fun B => F B + G B) 0 [(e, A e)] = dD F 0 [(e, A e)] + dD G 0 [(e, A e)] :=
  dD_add ((hF.sm _).of_le one_le_two) ((hG.sm _).of_le one_le_two)

theorem dD2_add (hF : IC F A) (hG : IC G A) (p : Ix × Ix) : dD (fun B => F B + G B) 0 [(p.1, A p.1), (p.2, A p.2)] =
    dD F 0 [(p.1, A p.1), (p.2, A p.2)] + dD G 0 [(p.1, A p.1), (p.2, A p.2)] := dD_add (hF.sm _) (hG.sm _)

theorem add (hF : IC F A) (hG : IC G A) : IC (fun B => F B + G B) A where
  sm l := SmL_add (hF.sm l) (hG.sm l)
  s1 := (hF.s1.add hG.s1).congr fun e => (dD1_add hF hG e).symm
  s2 := (hF.s2.add hG.s2).congr fun p => (dD2_add hF hG p).symm

theorem ins_add (hF : IC F A) (hG : IC G A) : insC (fun B => F B + G B) A = insC F A + insC G A := by
  refine T3.ext3 rfl ?_ ?_
  · rw [T3.add_apply, insC_one, insC_one, insC_one, ← hF.s1.tsum_add hG.s1]
    exact tsum_congr fun e => dD1_add hF hG e
  · rw [T3.add_apply, insC_two, insC_two, insC_two, ← mul_add, ← hF.s2.tsum_add hG.s2]
    exact congrArg _ (tsum_congr fun p => dD2_add hF hG p)

theorem dD1_mul (hF : IC F A) (hG : IC G A) (e : Ix) :
    dD (fun B => F B * G B) 0 [(e, A e)] = dD F 0 [(e, A e)] * G 0 + F 0 * dD G 0 [(e, A e)] := by
  rw [YMFlow.Lib.Taylor.dD_mul F G [(e, A e)] 0 ((hF.sm _).of_le one_le_two) ((hG.sm _).of_le one_le_two)]
  simp [YMFlow.Lib.Graphs.split, YMFlow.Lib.Taylor.dD_nil]

theorem dD2_mul (hF : IC F A) (hG : IC G A) (p : Ix × Ix) : dD (fun B => F B * G B) 0 [(p.1, A p.1), (p.2, A p.2)] =
    (dD F 0 [(p.1, A p.1), (p.2, A p.2)] * G 0 + F 0 * dD G 0 [(p.1, A p.1), (p.2, A p.2)]) +
      (dD F 0 [(p.1, A p.1)] * dD G 0 [(p.2, A p.2)] + dD G 0 [(p.1, A p.1)] * dD F 0 [(p.2, A p.2)]) := by
  rw [YMFlow.Lib.Taylor.dD_mul F G [(p.1, A p.1), (p.2, A p.2)] 0 (hF.sm _) (hG.sm _)]
  simp only [YMFlow.Lib.Graphs.split, YMFlow.Lib.Taylor.dD_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil]
  ring

theorem cross (hF : IC F A) (hG : IC G A) : HasSum (fun p : Ix × Ix => dD F 0 [(p.1, A p.1)] * dD G 0 [(p.2, A p.2)])
    ((∑' e, dD F 0 [(e, A e)]) * ∑' e, dD G 0 [(e, A e)]) := hasSum_prodR hF.s1 hG.s1

theorem mul (hF : IC F A) (hG : IC G A) : IC (fun B => F B * G B) A where
  sm l := YMFlow.Lib.Taylor.SmL_mul (hF.sm l) (hG.sm l)
  s1 := ((hF.s1.mul_right _).add (hG.s1.mul_left _)).congr fun e => (dD1_mul hF hG e).symm
  s2 := (((hF.s2.mul_right _).add (hG.s2.mul_left _)).add ((cross hF hG).summable.add (cross hG hF).summable)).congr fun p =>
    (dD2_mul hF hG p).symm

/-- **Insertion is multiplicative.** -/
theorem ins_mul (hF : IC F A) (hG : IC G A) : insC (fun B => F B * G B) A = insC F A * insC G A := by
  refine T3.ext3 rfl ?_ ?_
  · rw [T3.mul_apply1]
    rw [insC_one, insC_one, insC_one, show insC F A 0 = F 0 from rfl, show insC G A 0 = G 0 from rfl, tsum_congr fun e => dD1_mul hF hG e, (hF.s1.mul_right _).tsum_add (hG.s1.mul_left _), tsum_mul_right, tsum_mul_left, add_comm]
  · rw [T3.mul_apply2]
    rw [insC_one, insC_one, insC_two, insC_two, insC_two, show insC F A 0 = F 0 from rfl, show insC G A 0 = G 0 from rfl, tsum_congr fun p => dD2_mul hF hG p, ((hF.s2.mul_right _).add (hG.s2.mul_left _)).tsum_add
      ((cross hF hG).summable.add (cross hG hF).summable), (hF.s2.mul_right _).tsum_add (hG.s2.mul_left _), tsum_mul_right, tsum_mul_left,
      (cross hF hG).summable.tsum_add (cross hG hF).summable, (cross hF hG).tsum_eq, (cross hG hF).tsum_eq]
    ring

end IC

theorem insC_const (r : ℝ) (A : Ix → Lie N) : insC (fun _ => r) A = r • (1 : T3) := by
  have h1 : ∀ e, dD (fun _ : Ix → Lie N => r) 0 [(e, A e)] = 0 := fun e => by
    unfold dD; rw [show sliceX (fun _ : Ix → Lie N => r) 0 (fieldsL [(e, A e)]) = fun _ => r from rfl]
    exact congrFun (congrArg DFunLike.coe (congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (n := 1) one_ne_zero r) 0)) _
  have h2 : ∀ p : Ix × Ix, dD (fun _ : Ix → Lie N => r) 0 [(p.1, A p.1), (p.2, A p.2)] = 0 := fun p => by
    unfold dD; rw [show sliceX (fun _ : Ix → Lie N => r) 0 (fieldsL [(p.1, A p.1), (p.2, A p.2)]) = fun _ => r from rfl]
    exact congrFun (congrArg DFunLike.coe (congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (n := 2) two_ne_zero r) 0)) _
  refine T3.ext3 ?_ ?_ ?_
  · show r = r * 1; rw [mul_one]
  · show ∑' e : Ix, _ = r * 0; rw [tsum_congr h1, tsum_zero, mul_zero]
  · show 1 / 2 * ∑' p : Ix × Ix, _ = r * 0; rw [tsum_congr h2, tsum_zero, mul_zero, mul_zero]

/-- Finite sums. -/
theorem IC.sum {ι : Type} (s : Finset ι) {F : ι → (Ix → Lie N) → ℝ} (h : ∀ i ∈ s, IC (F i) A) :
    IC (fun B => ∑ i ∈ s, F i B) A ∧ insC (fun B => ∑ i ∈ s, F i B) A = ∑ i ∈ s, insC (F i) A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨IC.const 0 A, by rw [insC_const, zero_smul]⟩
  | insert j s hj ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hF := h j (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert hj]
    exact ⟨hF.add i1, by rw [hF.ins_add i1, i2]⟩

/-! ## Functions which agree near zero -/

/-- The functions agree near zero in every slice. -/
def EvS (F G : (Ix → Lie N) → ℝ) : Prop := ∀ l : List (Ix × Lie N), sliceX F 0 (fieldsL l) =ᶠ[𝓝 0] sliceX G 0 (fieldsL l)

theorem EvS.dD (h : EvS F G) (l : List (Ix × Lie N)) : dD F 0 l = dD G 0 l := by
  rw [YMFlow.Lib.Taylor.dD_eq, YMFlow.Lib.Taylor.dD_eq, ((h l).iteratedFDeriv ℝ l.length).eq_of_nhds]

theorem EvS.val (h : EvS F G) : F 0 = G 0 := by
  have := h.dD []; rwa [YMFlow.Lib.Taylor.dD_nil, YMFlow.Lib.Taylor.dD_nil] at this

theorem EvS.ins (h : EvS F G) : insC F A = insC G A := by
  unfold insC
  rw [h.val, tsum_congr fun e => h.dD [(e, A e)], tsum_congr fun p : Ix × Ix => h.dD [(p.1, A p.1), (p.2, A p.2)]]

/-! ## Functions of finitely many links -/

section Local

variable {K : Finset Ix} (dep : ∀ A A' : Ix → Lie N, (∀ i ∈ K, A i = A' i) → F A = F A') (hs : ∀ n : ℕ, ContDiffAt ℝ n (locF K F) 0)

include dep hs in
theorem dD1_loc (e : Ix) (Y : Lie N) : dD F 0 [(e, Y)] = iteratedFDeriv ℝ 1 (locF K F) 0 fun _ => rsK K (atI e Y) :=
  loc_dD dep hs (fun _ : Fin 1 => e) fun _ => Y

include dep hs in
theorem dD2_loc (e e' : Ix) (Y Y' : Lie N) : dD F 0 [(e, Y), (e', Y')] =
    iteratedFDeriv ℝ 2 (locF K F) 0 ![rsK K (atI e Y), rsK K (atI e' Y')] := by
  refine (loc_dD dep hs ![e, e'] ![Y, Y']).trans (congrArg _ (funext fun i => ?_))
  fin_cases i <;> rfl

theorem rsK_sum (A : Ix → Lie N) : rsK K A = ∑ e ∈ K, rsK K (atI e (A e)) := by
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k.1]
  · exact (if_pos rfl : (if k.1 = k.1 then A k.1 else 0) = _).symm.trans (atI_apply k.1 (A k.1) k.1).symm
  · intro e _ he
    exact (atI_apply e (A e) k.1).trans (if_neg fun q => he q.symm)
  · exact fun h => absurd k.2 h

theorem rsK_off {e : Ix} (he : e ∉ K) (Y : Lie N) : rsK K (atI e Y) = 0 := funext fun k =>
  (atI_apply e Y k.1).trans (if_neg fun q : k.1 = e => he (q ▸ k.2))

include dep hs in
theorem IC.loc (A : Ix → Lie N) : IC F A where
  sm l := by
    have h := loc_slice_smooth dep hs (fieldsL l) 2
    exact h
  s1 := summable_of_ne_finset_zero (s := K) fun e he => by
    rw [dD1_loc dep hs, rsK_off he]
    exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 1) rfl
  s2 := summable_of_ne_finset_zero (s := K ×ˢ K) fun p hp => by
    rw [dD2_loc dep hs]
    by_cases h1 : p.1 ∈ K
    · have h2 : p.2 ∉ K := fun q => hp (Finset.mem_product.2 ⟨h1, q⟩)
      exact ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 2) (rsK_off h2 _)
    · exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) (rsK_off h1 _)

include dep hs in
/-- **The insertion into a function of finitely many links is its Taylor expansion.** -/
theorem insC_loc (A : Ix → Lie N) : insC F A = tT fun t => F (t • A) := by
  set v := rsK K A with hv
  have e0 : (fun t : ℝ => F (t • A)) = fun t => locF K F (t • v) := funext fun t => dep _ _ fun i hi => by
    simp [extK, hi, hv, rsK]
  have hd : ∀ m : ℕ, iteratedDeriv m (fun t : ℝ => locF K F (t • v)) 0 = iteratedFDeriv ℝ m (locF K F) 0 fun _ => v := fun m => by
    let L : ℝ →L[ℝ] (K → Lie N) := ContinuousLinearMap.toSpanSingleton ℝ v
    have h1 : ContDiffAt ℝ m (locF K F) (0 + L 0) := by rw [map_zero, add_zero]; exact hs m
    have h2 := YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine L h1
    rw [iteratedDeriv_eq_iteratedFDeriv, show (fun t : ℝ => locF K F (t • v)) = fun t => locF K F (0 + L t) from
      funext fun t => by rw [zero_add]; rfl, h2, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, add_zero]
    exact congrArg _ (funext fun _ => one_smul ℝ v)
  rw [e0]
  refine T3.ext3 ?_ ?_ ?_
  · rw [tT_apply]
    show F 0 = iteratedDeriv 0 _ 0 / _
    rw [iteratedDeriv_zero, zero_smul]
    simp only [Nat.factorial, Nat.cast_one, div_one]
    exact dep _ _ fun i hi => by simp [extK, hi]
  · rw [tT_apply]
    show ∑' e, dD F 0 [(e, A e)] = iteratedDeriv 1 _ 0 / _
    rw [hd, tsum_eq_sum (s := K) fun e he => by
      rw [dD1_loc dep hs, rsK_off he]; exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 1) rfl]
    simp only [dD1_loc dep hs, iteratedFDeriv_one_apply]
    rw [hv, rsK_sum A, map_sum]
    simp
  · rw [tT_apply]
    show 1 / 2 * ∑' p : Ix × Ix, dD F 0 [(p.1, A p.1), (p.2, A p.2)] = iteratedDeriv 2 _ 0 / _
    rw [hd, tsum_eq_sum (s := K ×ˢ K) fun p hp => by
      rw [dD2_loc dep hs]
      by_cases h1 : p.1 ∈ K
      · have h2 : p.2 ∉ K := fun q => hp (Finset.mem_product.2 ⟨h1, q⟩)
        exact ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 2) (rsK_off h2 _)
      · exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) (rsK_off h1 _), Finset.sum_product]
    simp only [dD2_loc dep hs, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e2 : fderiv ℝ (fderiv ℝ (locF K F)) 0 v v = ∑ e ∈ K, ∑ e' ∈ K,
        fderiv ℝ (fderiv ℝ (locF K F)) 0 (rsK K (atI e (A e))) (rsK K (atI e' (A e'))) := by
      rw [hv]
      have q : ∀ w : K → Lie N, fderiv ℝ (fderiv ℝ (locF K F)) 0 w w = ∑ e ∈ K, ∑ e' ∈ K,
          fderiv ℝ (fderiv ℝ (locF K F)) 0 (rsK K (atI e (A e))) (rsK K (atI e' (A e'))) ∨ w ≠ rsK K A := fun w => by
        by_cases h : w = rsK K A
        · refine .inl ?_
          rw [h, rsK_sum A, map_sum, Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => by simp only [map_sum, _root_.sum_apply]
        · exact .inr h
      exact (q _).resolve_right fun h => h rfl
    rw [e2]
    simp [Nat.factorial]
    ring

end Local

/-! ## `insertCoef` -/

theorem insertCoef_T3 (f : Field ℤ (SU N) → ℝ) (A : Field ℤ (Lie N)) :
    T3.mk (fun n => insertCoef f n A) = insC (fun B => f (expField B)) A := by
  refine T3.ext3 ?_ ?_ ?_
  · show ((Nat.factorial 0 : ℕ) : ℝ)⁻¹ * ∑' es : Fin 0 → Link ℤ, _ = f (expField 0)
    rw [tsum_fintype, Fintype.sum_unique, ← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv]
    exact (congrArg _ (YMFlow.Lib.Taylor.dD_nil _ _)).trans (by simp)
  · show ((Nat.factorial 1 : ℕ) : ℝ)⁻¹ * ∑' es : Fin 1 → Link ℤ, _ = ∑' e, _
    rw [← (Equiv.funUnique (Fin 1) (Link ℤ)).symm.tsum_eq]
    simp only [Nat.factorial_one, Nat.cast_one, _root_.inv_one, one_mul]
    refine tsum_congr fun e => ?_
    rw [← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv]
    rfl
  · show ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ * ∑' es : Fin 2 → Link ℤ, _ = 1 / 2 * ∑' p : Link ℤ × Link ℤ, _
    rw [← (finTwoArrowEquiv (Link ℤ)).symm.tsum_eq]
    refine congrArg₂ (· * ·) (by simp [Nat.factorial]) (tsum_congr fun p => ?_)
    rw [← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv]
    rfl

end YMFlow.M3.Proofs.Graphs
