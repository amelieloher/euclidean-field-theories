module

public import YMFlow.M2.Proofs.OnEvent.TformT
public import YMFlow.Lib.OneStep.XM2
public import YMFlow.M2.Proofs.OnEvent.SbarT
public import YMFlow.Lib.Taylor.RM1

/-!
# OnEvent: the domain of the derivatives of `Ψ` at the fields `B(V)` (09:297-309)

* `psi_dom`: the sums of `PsiDerivZ` converge absolutely at every bounded field of finite support;
* `psi_meas`: the derivative of `Ψ` at a measurable family of such fields is measurable.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2 Filter
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {X : Type*} [MeasurableSpace X]

theorem meas_tsum {ι : Type*} [Countable ι] {f : ι → X → ℝ} (hf : ∀ i, Measurable (f i))
    (hs : ∀ x, Summable fun i => f i x) : Measurable fun x => ∑' i, f i x :=
  measurable_of_tendsto_metrizable' atTop (f := fun (s : Finset ι) x => ∑ i ∈ s, f i x)
    (fun s => Finset.measurable_fun_sum s fun i _ => hf i) (tendsto_pi_nhds.2 fun x => (hs x).hasSum)

/-- The derivatives of a function of finitely many links in terms of the chart at these links. -/
theorem dirDeriv_fin {F : Field ℤ (Lie N) → ℝ} {j : ℕ} (hF : SmoothSlices j F) {Y : Finset (Link ℤ)}
    (hY : DependsOn F (Y : Set (Link ℤ))) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) (A : Field ℤ (Lie N)) :
    dirDeriv F A es Xs = iteratedFDeriv ℝ j (chart F 0 (Y ∪ univ.image es)) (fun f => A f.1) fun i =>
      Pi.single ⟨es i, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩ (Xs i) := by
  classical
  rw [← dirDeriv_chart hF 0 (Y ∪ univ.image es) (fun f => A f.1) (fun i =>
    ⟨es i, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩) Xs]
  refine sub_eq_zero.1 (dirDeriv_agree hY (fun e he => ?_) es Xs)
  rw [zero_add, extL_apply, dif_pos (mem_union_left _ (Finset.mem_coe.1 he))]

theorem meas_dirDeriv {F : Field ℤ (Lie N) → ℝ} {j : ℕ} (hF : SmoothSlices j F)
    (hY : ∃ Y : Finset (Link ℤ), DependsOn F (Y : Set (Link ℤ))) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    Measurable fun A : Field ℤ (Lie N) => dirDeriv F A es Xs := by
  obtain ⟨Y, hY⟩ := hY
  simp only [dirDeriv_fin hF hY es Xs]
  have hc : Continuous fun y => iteratedFDeriv ℝ j (chart F 0 (Y ∪ univ.image es)) y fun i =>
      Pi.single ⟨es i, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩ (Xs i) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ((Y ∪ univ.image es : Finset (Link ℤ)) → Lie N)) ℝ _).continuous.comp
      ((contDiff_chart hF 0 _).continuous_iteratedFDeriv le_rfl)
  exact hc.measurable.comp (measurable_pi_lambda _ fun f => measurable_pi_apply f.1)

theorem sbar_summable {K : Construction N ε} (hR : Remainder.Stmt N ε K) (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1))
    (B : Field ℤ (Lie N)) {j : ℕ} (hj : j < 3) (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N) :
    Summable fun i => dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B es Xs := by
  obtain ⟨c, C, hc, hC, h⟩ := hR.2.2.2.2.1
  have hβ : 0 < F.βs m := beta_pos F hm1.prev
  have hβ' := beta_pos F hm1
  have hr := h F (m + 1) hm1 _ (Real.rpow_nonneg hβ.le _) (scale_le F hm1)
  set t : ℝ := 1 + ∑ i, ‖Xs i‖
  have ht : 0 < t := by positivity
  have hX : ∀ i, ‖t⁻¹ • Xs i‖ ≤ 1 := fun i => by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 ht).le, inv_mul_le_iff₀ ht, mul_one]
    linarith [Finset.single_le_sum (f := fun i => ‖Xs i‖) (fun _ _ => norm_nonneg _) (mem_univ i)]
  obtain ⟨L, hL⟩ : ∃ L : ℕ+, 0 + (∑ i : Fin j, (ldist (es 0) (es i.succ) : ℝ)) ≤ (L : ℕ) := by
    refine ⟨⟨(∑ i : Fin j, ldist (es 0) (es i.succ)) + 1, Nat.succ_pos _⟩, ?_⟩
    simp only [PNat.mk_coe]; push_cast; linarith
  have h1 := (abs_lifts_sub_le hr (by positivity) (sbar_dep hR F hm1 _) (A := B) (A' := B) (es 0) le_rfl
    (fun _ _ => rfl) hL (by omega) (fun i => es i.succ) (fun i => Finset.single_le_sum
      (f := fun i : Fin j => (ldist (es 0) (es i.succ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i))
    (fun i => t⁻¹ • Xs i) hX).1
  have he : (Fin.cons (es 0) fun i : Fin j => es i.succ : Fin (j + 1) → Link ℤ) = es := Fin.cons_self_tail es
  rw [he] at h1
  refine (h1.mul_left (t ^ (j + 1))).congr fun i => ?_
  have hs : SmoothSlices (j + 1) (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) := fun k A es Xs =>
    (hr.1 i k A es Xs).of_le (by exact_mod_cast (by omega : j + 1 ≤ 6))
  rw [← YMFlow.Lib.Taylor.dirDeriv_smul hs]
  congr 1
  funext i
  rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

/-! ## Measurability -/

variable {b : X → Field ℤ (Lie N)}

theorem meas_quad (Kp : Kern) (hb : Measurable b) (hf : ∀ x, (Function.support (b x)).Finite) :
    ∀ (l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N), Measurable fun x => quadDeriv Kp (b x) l es Xs
  | 0, _, _ => measurable_const
  | 1, es, Xs => by
    refine meas_tsum (fun f => ?_) fun x => summable_of_field (hf x) fun f h => by rw [h, inner_zero_right, mul_zero]
    exact (((continuous_const.inner continuous_id).measurable).comp ((measurable_pi_apply f).comp hb)).const_mul _
  | 2, _, _ => measurable_const
  | _ + 3, _, _ => measurable_const

theorem meas_polyDeriv {d : ℕ} (G : CKern (Link ℤ) N d) (hb : Measurable b)
    (hf : ∀ x, (Function.support (b x)).Finite) {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Measurable fun x => G.polyDeriv (b x) es Xs := by
  unfold CKern.polyDeriv
  split_ifs
  · refine (meas_tsum (fun cs => ?_) fun x => (polyDeriv_summable G (hf x) es Xs).of_abs).const_mul _
    unfold polyDerivTerm
    refine Finset.measurable_fun_sum _ fun α _ => ?_
    have h1 : ∀ x i, (derivSlots (b x) es Xs cs i).1 = (derivSlots 0 es Xs cs i).1 := fun x i => by
      unfold derivSlots; split_ifs <;> rfl
    simp only [h1]
    refine (Finset.measurable_fun_prod _ fun i _ => ?_).const_mul _
    refine ((continuous_const.inner continuous_id).measurable).comp ?_
    unfold derivSlots
    split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply _).comp hb
  · exact measurable_const

theorem meas_act (J : Kern) (hb : Measurable b) (hf : ∀ x, (Function.support (b x)).Finite) :
    Measurable fun x => J.act (b x) := by
  refine measurable_pi_lambda _ fun e => ?_
  have hc : Measurable fun x => ∑ a, (∑' f, inner ℝ (lieBasis N a) (J e f • b x f)) • lieBasis N a := by
    refine Finset.measurable_fun_sum _ fun a _ => Measurable.smul_const (meas_tsum (fun f => ?_) fun x => ?_) _
    · exact ((continuous_const.inner (continuous_id.const_smul (J e f))).measurable).comp ((measurable_pi_apply f).comp hb)
    · exact summable_of_field (hf x) fun f h => by rw [h, smul_zero, inner_zero_right]
  refine (congrArg Measurable (funext fun x => ?_)).mp hc
  have hs : Summable fun f => J e f • b x f :=
    summable_of_hasFiniteSupport ((hf x).subset fun f h h' => h (by simp [h']))
  show _ = ∑' f, J e f • b x f
  rw [← (lieBasis N).sum_repr (∑' f, J e f • b x f)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(lieBasis N).repr_apply_apply]
  congr 1
  exact (hs.hasSum.mapL (innerSL ℝ (lieBasis N a))).tsum_eq

/-- **The derivatives of `Ψ` at a measurable family of fields of finite support are measurable.** -/
theorem psi_meas {K : Construction N ε} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (hR : Remainder.Stmt N ε K) (F : Flow K) {m : ℕ}
    (hm1 : F.Def (m + 1)) (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (n : ℕ) {Ω₀ : Type}
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] {Z : Ω₀ → Field ℤ (Lie N)} (hZ : Measurable Z)
    (hb : Measurable b) (hf : ∀ x, (Function.support (b x)).Finite) {j : ℕ} (hj : j < 3)
    (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N)
    (hsum : ∀ x, Summable fun p : F.RemIdx m q × (Fin (j + 1) → Link ℤ) =>
      |remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) (b x) es Xs p.1 p.2|) :
    Measurable fun x => PsiDerivZ F m hm1 W H n P Z (b x) es Xs := by
  unfold PsiDerivZ PjDerivZ
  refine (((meas_tsum (fun i => ?_) fun x => sbar_summable hR F hm1 (b x) hj es Xs).sub
    ((meas_quad _ hb hf _ es Xs).const_mul _)).sub (Finset.measurable_fun_sum _ fun k _ =>
      (Finset.measurable_fun_sum _ fun d _ => meas_polyDeriv _ hb hf es Xs).const_mul _)).sub
    (meas_tsum (fun p => ?_) fun x => (hsum x).of_abs)
  · obtain ⟨c, C, -, -, h⟩ := hR.2.2.2.2.1
    have hr := (h F (m + 1) hm1 _ (Real.rpow_nonneg (beta_pos F hm1.prev).le _) (scale_le F hm1)).1 i
    have hs : SmoothSlices (j + 1) (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) := fun k A es Xs =>
      (hr k A es Xs).of_le (by exact_mod_cast (by omega : j + 1 ≤ 6))
    exact (meas_dirDeriv hs (sbar_dep hR F hm1 _ i) es Xs).comp hb
  · obtain ⟨c', C', -, -, h⟩ := hR.2.2.2.2.2.2.1 q c Cj
    have hs : SmoothSlices (j + 1) (F.remTerm m hm1.prev q W p.1) := fun k A es Xs =>
      ((h F m hm1.prev W).1 p.1 k A es Xs).of_le (by exact_mod_cast (by omega : j + 1 ≤ 6))
    have hg := meas_dirDeriv hs (rem_fin hR F hm1.prev W p.1) p.2 Xs
    have h2 : Measurable fun y : X × Ω₀ => dirDeriv (F.remTerm m hm1.prev q W p.1)
        (((W 0).kernel.jmap K.params).act (b y.1) + Z y.2) p.2 Xs := by
      refine hg.comp (measurable_pi_lambda _ fun e => ?_)
      exact ((measurable_pi_apply e).comp ((meas_act _ hb hf).comp measurable_fst)).add
        ((measurable_pi_apply e).comp (hZ.comp measurable_snd))
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := P)).measurable.const_mul _

/-- **The sums of `PsiDerivZ` converge absolutely** at the bounded fields of finite support. -/
theorem psi_dom {K : Construction N ε} (hR : Remainder.Stmt N ε K) (hGB : GraphsBound.PartBounds K)
    (hGA : GaussAverage.PartAvg N ε K) (H : HaarChart N) {c : ℝ} (hc : 0 < c) {Cj : ℕ → ℝ} {q : ℕ} (n : ℕ) {u CW : ℝ}
    {CR : ℝ → ℝ → ℝ} {D : ℝ} (hD : 1 ≤ D) {W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj}
    (hW : OneStepDataWith K q W u CW CR) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {Ω₀ : Type} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N))
    (hZ : IsCentredGaussianField P Z (scalarCov ((W F m hm1.prev 0).kernel.gamma K.params))) {B : Field ℤ (Lie N)}
    (hB : ∀ e, ‖B e‖ ≤ Real.log (F.βs m) ^ D) (hf : (Function.support B).Finite) {j : ℕ} (hj : j < 3)
    (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N) :
    PsiDerivSummable F m hm1 (W F m hm1.prev) H n P Z B es Xs ∧
      RemGaussAbsSummable F m hm1.prev (W F m hm1.prev) P Z ((W F m hm1.prev 0).kernel.jmap K.params) B es Xs := by
  obtain ⟨η, hη, hη1, hin⟩ := YMFlow.Lib.OneStep.inputs_unif (N := N) hc Cj q n CW
  obtain ⟨hcls, hinp⟩ := hin (W F m hm1.prev) (hW.2.2.1 F m hm1.prev)
  obtain ⟨ν', C, -, hA, -⟩ := hGB n η (c / 2) hη hη1 (half_pos hc)
  obtain ⟨C', hGA⟩ := hGA c Cj q u CW CR D hD 1 one_pos
  obtain ⟨h1, -, h2⟩ := ((hGA W hW F m hm1).2 Ω₀ P Z hZ).1 B hB
  obtain ⟨h3, h4, h5⟩ := h2 j (mem_range.2 hj) es Xs
  exact ⟨⟨(sbar_summable hR F hm1 B hj es Xs).abs, fun e => kprime_rows hf _ e, h1, (hA H q _ _ hcls hinp).1,
    fun k _ d => polyDeriv_summable _ hf es Xs, h3, h4⟩, h5⟩

end YMFlow.M2.Proofs.OnEvent
