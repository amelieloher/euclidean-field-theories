module

public import YMFlow.M2.Proofs.GraphsChange.Kern

/-!
# GraphsChange: `S_J` of the fine kernel of a form is `J^*F` at basis vectors

The mixed tuples with a coarse slot do not contribute (`fineSlots` vanishes there), and `J` vanishes on the tree, so
the sum over the tuples of fine free links is the sum over all tuples of links of `formPullK`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.GraphsChange

open YMFlow YMFlow.M2 Function

variable {N : ℕ} {ε : ℝ}

/-- `J` vanishes on the tree links (`Kern.gamma` is `0` there). -/
theorem jmap_tree (K : Construction N ε) (Kq : Kern) {e : Link ℤ} (he : inTree K.b e) (f : Link ℤ) :
    Kq.jmap K.params e f = 0 := by
  unfold Kern.jmap
  refine (tsum_congr fun e' => ?_).trans tsum_zero
  unfold Kern.gamma
  rw [if_pos (Or.inl (show inTree K.params.b e from he)), zero_mul]

/-- The tuples of fine slots among the mixed tuples. -/
@[expose] def inlT {b l : ℕ} (x : Fin l → FineZ b) : Fin l → FineZ b ⊕ Link ℤ := fun i => Sum.inl (x i)

/-- The links of a tuple of fine free links. -/
@[expose] def valT {b l : ℕ} (x : Fin l → FineZ b) : Fin l → Link ℤ := fun i => (x i).1

theorem inlT_injective {b l : ℕ} : Injective (inlT (b := b) (l := l)) := fun _ _ h =>
  funext fun i => Sum.inl_injective (congrFun h i)

theorem valT_injective {b l : ℕ} : Injective (valT (b := b) (l := l)) := fun _ _ h =>
  funext fun i => Subtype.ext (congrFun h i)

theorem substTerm_inlT (K : Construction N ε) (Kq : Kern) {l : ℕ} (F : Form N l) (s : Fin l → Link ℤ × LieIdx N)
    (x : Fin l → FineZ K.b) :
    substTerm (jZ K Kq) (fineSlots (Co := Link ℤ) (F.fineCoordZ K.b)) s (inlT x) =
      (∏ i, Kq.jmap K.params (valT x i) (s i).1) * F (valT x) (fun i => lieBasis N (s i).2) := by
  unfold substTerm fineSlots Form.fineCoordZ
  split_ifs with h
  · rfl
  · exact absurd (fun i => rfl) h

theorem substTerm_not_inlT (K : Construction N ε) (Kq : Kern) {l : ℕ} (F : Form N l)
    (s : Fin l → Link ℤ × LieIdx N) {e : Fin l → FineZ K.b ⊕ Link ℤ} (he : e ∉ Set.range inlT) :
    substTerm (jZ K Kq) (fineSlots (Co := Link ℤ) (F.fineCoordZ K.b)) s e = 0 := by
  unfold substTerm fineSlots
  rw [dif_neg, mul_zero]
  intro h
  exact he ⟨fun i => (e i).getLeft (h i), funext fun i => Sum.inl_getLeft (e i) (h i)⟩

/-- The summand of `J^*F` at basis vectors. -/
@[expose] def pullTerm (K : Construction N ε) (Kq : Kern) {l : ℕ} (F : Form N l) (s : Fin l → Link ℤ × LieIdx N)
    (y : Fin l → Link ℤ) : ℝ :=
  (∏ i, Kq.jmap K.params (y i) (s i).1) * F y (fun i => lieBasis N (s i).2)

theorem pullTerm_support (K : Construction N ε) (Kq : Kern) {l : ℕ} (F : Form N l)
    (s : Fin l → Link ℤ × LieIdx N) : support (pullTerm K Kq F s) ⊆ Set.range (valT (b := K.b)) := by
  intro y hy
  have h : ∀ i, ¬ inTree K.b (y i) := fun i hi => hy (by
    rw [pullTerm, Finset.prod_eq_zero (f := fun i => Kq.jmap K.params (y i) (s i).1) (Finset.mem_univ i)
      (jmap_tree K Kq hi _), zero_mul])
  exact ⟨fun i => ⟨y i, h i⟩, rfl⟩

theorem abs_pullTerm_le (K : Construction N ε) (Kq : Kern) {l : ℕ} (F : Form N l)
    (s : Fin l → Link ℤ × LieIdx N) (y : Fin l → Link ℤ) :
    |pullTerm K Kq F s y| ≤ ‖(∏ i, Kq.jmap K.params (y i) (s i).1) • F y‖ := by
  have h := ContinuousMultilinearMap.le_opNorm ((∏ i, Kq.jmap K.params (y i) (s i).1) • F y)
    (fun i => lieBasis N (s i).2)
  simp only [OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one] at h
  rw [← Real.norm_eq_abs]
  exact h

/-- **`S_J` of the fine kernel of `F` converges absolutely and is `J^*F` at basis vectors.** -/
theorem substJ_fineSlots (K : Construction N ε) (Kq : Kern) {l : ℕ} (F : Form N l)
    (s : Fin l → Link ℤ × LieIdx N)
    (hsum : Summable fun es : Fin l → Link ℤ => ‖(∏ i, Kq.jmap K.params (es i) (s i).1) • F es‖) :
    (fineSlots (Co := Link ℤ) (F.fineCoordZ K.b)).SubstSummable (jZ K Kq) s ∧
      (fineSlots (Co := Link ℤ) (F.fineCoordZ K.b)).substJ (jZ K Kq) s =
        formPullK (Kq.jmap K.params) F (fun i => (s i).1) (fun i => lieBasis N (s i).2) := by
  have hφ : Summable fun y => |pullTerm K Kq F s y| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_pullTerm_le K Kq F s) hsum
  constructor
  · unfold MKern.SubstSummable
    rw [← inlT_injective.summable_iff (fun e he => by rw [substTerm_not_inlT K Kq F s he, abs_zero])]
    have he : (fun e => |substTerm (jZ K Kq) (fineSlots (Co := Link ℤ) (F.fineCoordZ K.b)) s e|) ∘ inlT =
        (fun y => |pullTerm K Kq F s y|) ∘ valT := by
      funext x
      simp only [comp_apply, substTerm_inlT, pullTerm]
    rw [he]
    exact hφ.comp_injective valT_injective
  · unfold MKern.substJ formPullK
    have hs : Summable fun es : Fin l → Link ℤ => (∏ i, Kq.jmap K.params (es i) (s i).1) • F es :=
      Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) hsum
    rw [ContinuousMultilinearMap.tsum_eval hs]
    rw [← inlT_injective.tsum_eq (fun e he => by_contra fun hn => he (substTerm_not_inlT K Kq F s hn))]
    change _ = ∑' y, pullTerm K Kq F s y
    rw [← valT_injective.tsum_eq (pullTerm_support K Kq F s)]
    exact tsum_congr fun x => substTerm_inlT K Kq F s x

end YMFlow.M2.Proofs.GraphsChange
