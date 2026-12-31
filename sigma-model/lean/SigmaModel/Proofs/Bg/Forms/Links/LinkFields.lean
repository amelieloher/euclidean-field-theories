module

public import SigmaModel.Statements.Bg.Forms.Links
public import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Fields and classes of degrees zero, one, and two

Proof of `Bg.LinkFields` for the gradient and form norms at L213–L231
and the rotation fields at L369–L379.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

namespace FormLinks

variable {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

private theorem arr_apply_real (A : Idx ι n p → ℝ) (I : Idx ι n p) :
    arr A I = (Real.sqrt (p.factorial : ℝ))⁻¹ * A I := by
  simp [arr]

private theorem arrayScale_ne_zero (p : ℕ) : (Real.sqrt (p.factorial : ℝ))⁻¹ ≠ 0 :=
  inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos p))).ne'

private theorem memLp_arr_iff (A : Config ι n → Idx ι n p → ℝ) :
    MemLp (fun q => arr (A q)) 2 ν ↔ ∀ I, MemLp (fun q => A q I) 2 ν := by
  rw [memLp_piLp_iff]
  simp only [show ∀ q I, (arr (A q)).ofLp I = _ from fun q I => arr_apply_real (A q) I]
  constructor
  · intro h I
    simpa only [← mul_assoc, inv_mul_cancel₀ (arrayScale_ne_zero p), one_mul] using
      (h I).const_mul ((Real.sqrt (p.factorial : ℝ))⁻¹)⁻¹
  · intro h I
    exact (h I).const_mul _

private theorem fibre_arr_iff (q : Config ι n) (A : Idx ι n p → ℝ) :
    arr A ∈ fibre ℝ q p ↔
      (∀ (I : Idx ι n p) (k l : Fin p), k ≠ l → A (I ∘ Equiv.swap k l) = -A I) ∧
      ∀ (I : Idx ι n p) (k : Fin p) (x : ι),
        ∑ i, (q x : Amb n) i * A (Function.update I k (x, i)) = 0 := by
  classical
  change ((∀ (I : Idx ι n p) (k l : Fin p), k ≠ l →
      arr A (I ∘ Equiv.swap k l) = -arr A I) ∧
      ∀ (I : Idx ι n p) (k : Fin p) (x : ι),
        ∑ i, (q x : Amb n) i * arr A (Function.update I k (x, i)) = 0) ↔ _
  simp only [arr_apply_real, ← mul_neg, mul_right_inj' (arrayScale_ne_zero p)]
  simp_rw [mul_left_comm ((q _ : Amb n) _) _, ← Finset.mul_sum,
    mul_eq_zero, (arrayScale_ne_zero p), false_or]

private theorem class_unique {W : Config ι n → Idx ι n p → ℝ}
    {v v' : FormSp ℝ ν p} (h : IsClass v W) (h' : IsClass v' W) : v = v' :=
  Subtype.ext (Lp.ext (h.trans h'.symm))

private theorem class_components_memLp {W : Config ι n → Idx ι n p → ℝ}
    {v : FormSp ℝ ν p} (h : IsClass v W) (I : Idx ι n p) :
    MemLp (fun q => W q I) 2 ν :=
  (memLp_arr_iff W).1 ((memLp_congr_ae h).1 (Lp.memLp v.val)) I

private theorem one_fibre_iff (q : Config ι n) (W : ι → Amb n) :
    arr (oneArr fun x i => W x i) ∈ fibre ℝ q 1 ↔
      ∀ x, ⟪(q x : Amb n), W x⟫_ℝ = 0 := by
  classical
  rw [fibre_arr_iff]
  constructor
  · intro h x
    rcases h with ⟨_, h⟩
    by_cases hn : Nonempty (Fin n)
    · simpa [oneArr, PiLp.inner_apply, RCLike.inner_apply, mul_comm] using
        h (fun _ => (x, Classical.choice hn)) 0 x
    · let : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      simp [PiLp.inner_apply]
  · intro h
    refine ⟨fun _ k l hkl => (hkl (Subsingleton.elim k l)).elim, fun I k x => ?_⟩
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    simpa [oneArr, PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h x

private theorem two_fibre_iff (q : Config ι n) (V : ι → ι → Fin n → Fin n → ℝ) :
    arr (twoArr V) ∈ fibre ℝ q 2 ↔
      (∀ x y i j, V y x j i = -V x y i j) ∧
      ∀ x y j, ∑ i, (q x : Amb n) i * V x y i j = 0 := by
  classical
  rw [fibre_arr_iff]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨fun x y i j => ?_, fun x y j => ?_⟩
    · simpa [twoArr, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        using hs ![(x, i), (y, j)] 0 1 h01
    · simpa [twoArr, Function.update_of_ne h10] using ht ![(y, j), (y, j)] 0 x
  · rintro ⟨hs, ht⟩
    refine ⟨fun I k l h => ?_, fun I k x => ?_⟩
    · fin_cases k <;> fin_cases l
      · exact (h rfl).elim
      · simpa [twoArr, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          using hs (I 0).1 (I 1).1 (I 0).2 (I 1).2
      · simpa [twoArr, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          using hs (I 0).1 (I 1).1 (I 0).2 (I 1).2
      · exact (h rfl).elim
    · fin_cases k
      · simpa [twoArr, Function.update_of_ne h10] using ht x (I 1).1 (I 1).2
      · change ∑ i, (q x : Amb n) i * twoArr V (Function.update I 1 (x, i)) = 0
        simp only [twoArr, Function.update_of_ne h01, Function.update_self]
        simp_rw [hs x (I 0).1 _ (I 0).2, mul_neg, Finset.sum_neg_distrib, ht, neg_zero]

private theorem fun_fibre (q : Config ι n) (f : ℝ) : arr (funArr f) ∈ fibre ℝ q 0 := by
  exact (fibre_arr_iff q _).2 ⟨fun _ k => k.elim0, fun _ k => k.elim0⟩

/-- The class of a tangential square-integrable one-form has its given components. -/
theorem one_isClass {W : Config ι n → ι → Amb n} (h : IsOneForm ν W) :
    IsClass (oneCls ℝ ν W) (fun q => oneArr fun x i => W q x i) := by
  apply (FieldClass.proof ℝ ι n 1 ν).1
  · apply (memLp_arr_iff _).2
    intro I
    exact memLp_piLp_iff.1 (h.1 (I 0).1) (I 0).2
  · exact .of_forall fun q => (one_fibre_iff q (W q)).2 (h.2 q)

/-- The class of a tangential square-integrable two-form has its given components. -/
theorem two_isClass {V : Config ι n → ι → ι → Fin n → Fin n → ℝ} (h : IsTwoForm ν V) :
    IsClass (twoCls ν V) (fun q => twoArr (V q)) := by
  apply (FieldClass.proof ℝ ι n 2 ν).1
  · exact (memLp_arr_iff _).2 fun I => h.1 (I 0).1 (I 1).1 (I 0).2 (I 1).2
  · exact .of_forall fun q => (two_fibre_iff q (V q)).2 ⟨h.2.1 q, h.2.2 q⟩

/-- The degree-zero class of a square-integrable function has its given value. -/
theorem fun_isClass {f : Config ι n → ℝ} (h : MemLp f 2 ν) :
    IsClass (funCls ν f) (fun q => funArr (f q)) :=
  (FieldClass.proof ℝ ι n 0 ν).1 _ ((memLp_arr_iff _).2 fun _ => h)
    (.of_forall fun q => fun_fibre q (f q))

/-- A pointwise tangential one-form representative is a field of the main statements. -/
theorem oneForm_of_class {W : Config ι n → ι → Amb n} {v : FormSp ℝ ν 1}
    (h : IsClass v (fun q => oneArr fun x i => W q x i))
    (hf : ∀ q, arr (oneArr fun x i => W q x i) ∈ fibre ℝ q 1) : IsOneForm ν W := by
  refine ⟨fun x => memLp_piLp_iff.2 fun i => ?_, fun q => (one_fibre_iff q (W q)).1 (hf q)⟩
  exact class_components_memLp h (fun _ => (x, i))

/-- A two-form representative with tangential alternating values everywhere defines a field. -/
theorem twoForm_of_class {V : Config ι n → ι → ι → Fin n → Fin n → ℝ} {v : FormSp ℝ ν 2}
    (h : IsClass v (fun q => twoArr (V q)))
    (hf : ∀ q, arr (twoArr (V q)) ∈ fibre ℝ q 2) : IsTwoForm ν V := by
  refine ⟨fun x y i j => ?_, fun q => ((two_fibre_iff q (V q)).1 (hf q)).1,
    fun q => ((two_fibre_iff q (V q)).1 (hf q)).2⟩
  exact class_components_memLp h ![(x, i), (y, j)]

/-- The pairing of two classes in degree one is the integral of the sitewise pairing. -/
theorem one_pairing {W W' : Config ι n → ι → Amb n} {v v' : FormSp ℝ ν 1}
    (h : IsClass v (fun q => oneArr fun x i => W q x i))
    (h' : IsClass v' (fun q => oneArr fun x i => W' q x i)) :
    ⟪v, v'⟫_ℝ = ∫ q, ∑ x, ⟪W q x, W' q x⟫_ℝ ∂ν := by
  have hp := ((FieldClass.proof ℝ ι n 1 ν).2.1 _ _ _ _ h h').2
  rw [hp]
  norm_num only [Nat.factorial_one, Nat.cast_one, inv_one, RCLike.ofReal_one, one_mul]
  congr 1
  funext q
  let e : Idx ι n 1 ≃ ι × Fin n := Equiv.funUnique _ _
  rw [Fintype.sum_equiv e _ (fun j => W q j.1 j.2 * W' q j.1 j.2) (by
    intro I
    simp [oneArr, e, Equiv.funUnique, Equiv.piUnique])]
  simp [Fintype.sum_prod_type, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- The pairing in degree two uses half the sum over ordered pairs of slots. -/
theorem two_pairing {V V' : Config ι n → ι → ι → Fin n → Fin n → ℝ}
    {v v' : FormSp ℝ ν 2} (h : IsClass v (fun q => twoArr (V q)))
    (h' : IsClass v' (fun q => twoArr (V' q))) :
    ⟪v, v'⟫_ℝ = ∫ q, (∑ x, ∑ y, ∑ i, ∑ j, V q x y i j * V' q x y i j) / 2 ∂ν := by
  have hp := ((FieldClass.proof ℝ ι n 2 ν).2.1 _ _ _ _ h h').2
  rw [hp, integral_div, div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹)]
  norm_num only [Nat.factorial, Nat.reduceMul, Nat.cast_ofNat, Nat.cast_one]
  congr 2
  funext q
  rw [Fintype.sum_equiv (finTwoArrowEquiv (ι × Fin n)) _
    (fun j => V q j.1.1 j.2.1 j.1.2 j.2.2 * V' q j.1.1 j.2.1 j.1.2 j.2.2)
    (by intro I; simp [twoArr, finTwoArrowEquiv, piFinTwoEquiv])]
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- The pairing in degree zero is the scalar L² pairing. -/
theorem fun_pairing {f g : Config ι n → ℝ} {v v' : FormSp ℝ ν 0}
    (h : IsClass v (fun q => funArr (f q))) (h' : IsClass v' (fun q => funArr (g q))) :
    ⟪v, v'⟫_ℝ = ∫ q, f q * g q ∂ν := by
  have hp := ((FieldClass.proof ℝ ι n 0 ν).2.1 _ _ _ _ h h').2
  simpa [funArr, Fintype.sum_unique] using hp

private theorem one_representative (v : FormSp ℝ ν 1) :
    ∃ W, IsOneForm ν W ∧ v = oneCls ℝ ν W := by
  obtain ⟨A, _, hf, h⟩ := (FieldClass.proof ℝ ι n 1 ν).2.2 v
  let W (q : Config ι n) (x : ι) : Amb n := WithLp.toLp 2 fun i => A q (fun _ => (x, i))
  have he : (fun q => oneArr fun x i => W q x i) = A := by
    funext q I
    exact congrArg (A q) (funext fun k => congrArg I (Subsingleton.elim 0 k))
  have hw : IsClass v (fun q => oneArr fun x i => W q x i) := he ▸ h
  have hW := oneForm_of_class hw (fun q => by rw [congrFun he q]; exact hf q)
  exact ⟨W, hW, class_unique hw (one_isClass hW)⟩

private theorem two_representative (v : FormSp ℝ ν 2) :
    ∃ V, IsTwoForm ν V ∧ v = twoCls ν V := by
  obtain ⟨A, _, hf, h⟩ := (FieldClass.proof ℝ ι n 2 ν).2.2 v
  let V (q : Config ι n) (x y : ι) (i j : Fin n) := A q ![(x, i), (y, j)]
  have he : (fun q => twoArr (V q)) = A := by
    funext q I
    exact congrArg (A q) ((finTwoArrowEquiv (ι × Fin n)).symm_apply_apply I)
  have hv : IsClass v (fun q => twoArr (V q)) := he ▸ h
  have hV := twoForm_of_class hv (fun q => by rw [congrFun he q]; exact hf q)
  exact ⟨V, hV, class_unique hv (two_isClass hV)⟩

private theorem fun_representative (v : FormSp ℝ ν 0) :
    ∃ f, MemLp f 2 ν ∧ v = funCls ν f := by
  obtain ⟨A, _, _, h⟩ := (FieldClass.proof ℝ ι n 0 ν).2.2 v
  let f (q : Config ι n) := A q Fin.elim0
  have he : (fun q => funArr (f q)) = A := by
    funext q I
    exact congrArg (A q) (Subsingleton.elim _ _)
  have hv : IsClass v (fun q => funArr (f q)) := he ▸ h
  have hf : MemLp f 2 ν := class_components_memLp h Fin.elim0
  exact ⟨f, hf, class_unique hv (fun_isClass hf)⟩

end FormLinks

open FormLinks in
theorem LinkFields.proof : LinkFields.Stmt := by
  intro ι _ n ν _
  refine ⟨fun W h => ?_, fun V h => ?_, fun W W' h h' => ?_, one_representative,
    two_representative, fun f h => ?_, fun_representative⟩
  · have hc := one_isClass h
    exact ⟨hc, by rw [← real_inner_self_eq_norm_sq, one_pairing hc hc]; simp [oneFormSq]⟩
  · have hc := two_isClass h
    exact ⟨hc, by rw [← real_inner_self_eq_norm_sq, two_pairing hc hc]; simp [twoFormSq, pow_two]⟩
  · exact (one_pairing (one_isClass h) (one_isClass h')).symm
  · have hc := fun_isClass h
    exact ⟨hc, by rw [← real_inner_self_eq_norm_sq, fun_pairing hc hc]; simp [pow_two]⟩

end SigmaModel.Bg
