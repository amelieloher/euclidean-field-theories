import SpecialUnitary

/-!
Real simplicity of the gauge Lie algebra in every defining SU dimension.
An elementary proof uses double commutation with a single matrix unit in
the complexification of a real ideal.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS.SU

open Matrix Finset
open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

def unit (i j : Idx n) : Mat n := Matrix.single i j 1
def reUnit (i j : Idx n) := unit i j - unit j i
def imUnit (i j : Idx n) := Complex.I • (unit i j + unit j i)
def bracket (A B : Mat n) := A * B - B * A

lemma unit_star (i j : Idx n) : star (unit i j) = unit j i := by
  rw [unit, star_eq_conjTranspose, conjTranspose_single, star_one]
  rfl

lemma unit_tr (i j : Idx n) (h : i ≠ j) : (unit i j).trace = 0 :=
  Matrix.trace_single_eq_of_ne i j _ h

lemma unit_diag (i : Idx n) : (unit i i).trace = 1 := by
  simp [unit, Matrix.trace]

lemma re_mem (i j : Idx n) (h : i ≠ j) : reUnit i j ∈ (group n).lie := by
  rw [mem, reUnit, star_sub, unit_star, unit_star, neg_sub,
    Matrix.trace_sub, unit_tr i j h, unit_tr j i h.symm, sub_self]
  exact ⟨rfl,rfl⟩

lemma im_mem (i j : Idx n) (h : i ≠ j) : imUnit i j ∈ (group n).lie := by
  rw [mem, imUnit, star_smul, star_add, unit_star, unit_star,
    Complex.star_def, Complex.conj_I, neg_smul, add_comm (unit j i),
    Matrix.trace_smul, Matrix.trace_add, unit_tr i j h, unit_tr j i h.symm]
  simp

private def complexify (J : Submodule ℝ (Mat n)) : Submodule ℂ (Mat n) where
  carrier := {A | ∃ X ∈ J, ∃ Y ∈ J, A = X + Complex.I • Y}
  zero_mem' := ⟨0,J.zero_mem,0,J.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨A,hA,B,hB,rfl⟩ ⟨C,hC,D,hD,rfl⟩
    exact ⟨A+C,J.add_mem hA hC,B+D,J.add_mem hB hD,by rw [smul_add]; abel⟩
  smul_mem' := by
    rintro z _ ⟨A,hA,B,hB,rfl⟩
    refine ⟨z.re • A - z.im • B,J.sub_mem (J.smul_mem _ hA) (J.smul_mem _ hB),
      z.im • A + z.re • B,J.add_mem (J.smul_mem _ hA) (J.smul_mem _ hB),?_⟩
    ext i j
    apply Complex.ext <;> simp [Complex.real_smul] <;> ring

private lemma include_real {J : Submodule ℝ (Mat n)} {X : Mat n} (h : X ∈ J) :
    X ∈ complexify J := ⟨X,h,0,J.zero_mem,by simp⟩

private lemma extract_real {J : Submodule ℝ (Mat n)} (hJ : J ≤ (group n).lie)
    {X : Mat n} (h : X ∈ complexify J) (hs : star X = -X) : X ∈ J := by
  obtain ⟨A,hA,B,hB,rfl⟩ := h
  have ha := (mem.mp (hJ hA)).1
  have hb := (mem.mp (hJ hB)).1
  rw [star_add, ha, star_smul, hb, Complex.star_def, Complex.conj_I,
    neg_smul, smul_neg, neg_neg, neg_add] at hs
  have hz : Complex.I • B = 0 := by
    have := add_left_cancel hs
    apply (smul_eq_zero.mp (show (2:ℂ) • (Complex.I • B) = 0 from ?_)).resolve_left
    · norm_num
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact this.symm
  simpa [hz] using hA

private lemma unit_mem (i j : Idx n) (h : i ≠ j) :
    unit i j ∈ complexify (group n).lie := by
  let J := complexify (group n).lie
  have he : (2:ℂ) • unit i j = reUnit i j - Complex.I • imUnit i j := by
    rw [imUnit,smul_smul,Complex.I_mul_I,neg_one_smul,reUnit,two_smul]
    abel
  exact (J.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp (he.symm ▸
    J.sub_mem (include_real (re_mem i j h)) (J.smul_mem _ (include_real (im_mem i j h))))

private lemma bracket_mem {J : Submodule ℝ (Mat n)}
    (closed : ∀ X : Mat n, X ∈ (group n).lie → ∀ Y ∈ J, X*Y-Y*X ∈ J)
    {X Y : Mat n} (hX : X ∈ complexify (group n).lie) (hY : Y ∈ complexify J) :
    bracket X Y ∈ complexify J := by
  obtain ⟨A,hA,B,hB,rfl⟩ := hX
  obtain ⟨C,hC,D,hD,rfl⟩ := hY
  refine ⟨bracket A C-bracket B D,J.sub_mem (closed _ hA _ hC) (closed _ hB _ hD),
    bracket A D+bracket B C,J.add_mem (closed _ hA _ hD) (closed _ hB _ hC),?_⟩
  simp only [bracket,add_mul,mul_add,smul_sub,smul_add,smul_mul_assoc,mul_smul_comm,
    smul_smul,Complex.I_mul_I,neg_one_smul]
  abel

private lemma isolate (i j : Idx n) (h : i ≠ j) (X : Mat n) :
    bracket (unit i j) (bracket (unit i j) X) =
    ((-2:ℂ)*X j i) • unit i j := by
  have hz : unit i j * unit i j = 0 := Matrix.single_mul_single_of_ne _ _ _ _ h.symm _
  have hx : unit i j * X * unit i j = (X j i) • unit i j := by
    simp [unit, single_mul_mul_single, smul_single]
  rw [bracket, bracket, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc X, hz,
    zero_mul, mul_zero, hx, mul_smul, neg_smul, two_smul]
  abel

private lemma new_unit {J : Submodule ℂ (Mat n)}
    (closed : ∀ (i j : Idx n), i ≠ j → ∀ X ∈ J, bracket (unit i j) X ∈ J)
    {X : Mat n} (hx : X ∈ J) (i j : Idx n) (hne : i ≠ j) (h : X j i ≠ 0) :
    unit i j ∈ J := by
  have h2 := closed i j hne _ (closed i j hne _ hx)
  rw [isolate i j hne] at h2
  exact (J.smul_mem_iff (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) h)).mp h2

private lemma first_unit {J : Submodule ℂ (Mat n)}
    (closed : ∀ (i j : Idx n), i ≠ j → ∀ X ∈ J, bracket (unit i j) X ∈ J)
    {X : Mat n} (hx : X ∈ J) (hn : X ≠ 0) (ht : X.trace = 0) :
    ∃ i j, i ≠ j ∧ unit i j ∈ J := by
  by_cases off : ∃ i j, i ≠ j ∧ X j i ≠ 0
  · obtain ⟨i,j,hij,he⟩ := off
    exact ⟨i,j,hij,new_unit closed hx i j hij he⟩
  push Not at off
  have diff : ∃ i j, X i i ≠ X j j := by
    by_contra! h
    have hu : X.trace = ((n:ℂ)+2)*X 0 0 := by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [sum_congr rfl (fun i _ => h i 0)]
      simp [Idx]
    have hp : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    have hz : X 0 0 = 0 := (mul_eq_zero.mp (hu.symm.trans ht)).resolve_left hp
    apply hn
    ext i j
    by_cases he : j = i
    · subst j
      exact (h i 0).trans hz
    exact off j i he
  obtain ⟨i,j,hd⟩ := diff
  have h : i ≠ j := by rintro rfl; exact hd rfl
  have nz : bracket (unit i j) X i j ≠ 0 := by
    rw [bracket, Matrix.sub_apply, unit, single_mul_apply_same, mul_single_apply_same, one_mul, mul_one]
    exact sub_ne_zero.mpr hd.symm
  exact ⟨j,i,h.symm,new_unit closed (closed i j h _ hx) j i h.symm nz⟩

private lemma compose (a i b : Idx n) (h : a ≠ b) :
    bracket (unit a i) (unit i b) = unit a b := by
  unfold bracket unit
  rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ h.symm, one_mul, sub_zero]

private lemma offdiag {J : Submodule ℂ (Mat n)}
    (closed : ∀ (i j : Idx n), i ≠ j → ∀ X ∈ J, bracket (unit i j) X ∈ J)
    (i j : Idx n) (hu : unit i j ∈ J) :
    ∀ a b, a ≠ b → unit a b ∈ J := by
  have row (b : Idx n) (hb : i ≠ b) : unit i b ∈ J := by
    by_cases eq : j = b
    · rwa [← eq]
    have hz := J.neg_mem (closed j b eq _ hu)
    rw [bracket, neg_sub, ← bracket, compose i j b hb] at hz
    exact hz
  intro a b hab
  by_cases eq : b = i
  · subst b
    exact new_unit closed (row a hab.symm) a i hab (by simp [unit])
  by_cases hi : a = i
  · subst a
    exact row b (Ne.symm eq)
  rw [← compose a i b hab]
  exact closed a i hi _ (row b (Ne.symm eq))

private theorem full {J : Submodule ℂ (Mat n)}
    (closed : ∀ (i j : Idx n), i ≠ j → ∀ X ∈ J, bracket (unit i j) X ∈ J)
    (off : ∀ i j, i ≠ j → unit i j ∈ J)
    (X : Mat n) (ht : X.trace = 0) : X ∈ J := by
  have diag (i : Idx n) : unit i i - unit 0 0 ∈ J := by
    by_cases hi : i = 0
    · rw [hi, sub_self]; exact J.zero_mem
    have hm := closed i 0 hi _ (off _ _ (Ne.symm hi))
    simpa only [bracket,unit,single_mul_single_same,mul_one] using hm
  have part (i j : Idx n) :
      single i j (X i j) - (if j=i then X i i • unit 0 0 else 0) ∈ J := by
    have eq : single i j (X i j) = X i j • unit i j := by simp [unit,smul_single]
    rw [eq]
    by_cases hi : j = i
    · subst j
      rw [if_pos rfl, ← smul_sub]
      exact J.smul_mem _ (diag _)
    · rw [if_neg hi,sub_zero]
      exact J.smul_mem _ (off _ _ (Ne.symm hi))
  have he : (∑ i, ∑ j, (single i j (X i j) - (if j=i then X i i • unit 0 0 else 0))) ∈ J :=
    J.sum_mem fun i _ => J.sum_mem fun j _ => part i j
  have htr : ∑ i, X i i = 0 := ht
  simp only [sum_sub_distrib,sum_ite_eq',mem_univ,if_true,← sum_smul,htr,zero_smul,sub_zero] at he
  rw [← matrix_eq_sum_single] at he
  exact he

private lemma nonabelian (i j : Idx n) (h : i ≠ j) :
    bracket (reUnit i j) (imUnit i j) ≠ 0 := by
  have h1 : unit i j * unit j i = unit i i := by simp [unit,single_mul_single_same]
  have h2 : unit j i * unit i j = unit j j := by simp [unit,single_mul_single_same]
  have h3 : unit i j * unit i j = 0 := single_mul_single_of_ne _ _ _ _ h.symm _
  have h4 : unit j i * unit j i = 0 := single_mul_single_of_ne _ _ _ _ h _
  intro e
  simp only [bracket, reUnit, imUnit, mul_smul_comm, smul_mul_assoc, add_mul, sub_mul, mul_add,
             mul_sub, h1, h2, h3, h4] at e
  have := congrArg (fun A : Mat n => (A i i).im) e
  simp [unit,h.symm] at this

theorem simple (n : ℕ) : (group n).Simple := by
  have ne : (0 : Idx n) ≠ 1 := by exact Fin.zero_ne_one
  refine ⟨⟨reUnit 0 1, re_mem 0 1 ne, imUnit 0 1, im_mem 0 1 ne, nonabelian 0 1 ne⟩,?_⟩
  intro J hJ hbr
  by_cases bot : J = ⊥
  · exact Or.inl bot
  let I : Submodule ℝ (Mat n) := J
  obtain ⟨X,hX,hne⟩ := (Submodule.ne_bot_iff ..).mp (show I ≠ ⊥ from bot)
  have closed (i j : Idx n) (h : i ≠ j) (Y : Mat n) (hY : Y ∈ complexify I) :
      bracket (unit i j) Y ∈ complexify I :=
    bracket_mem (J:=I) hbr (unit_mem i j h) hY
  obtain ⟨i,j,_,hij'⟩ := first_unit closed (include_real hX) hne (mem.mp (hJ hX)).2
  have off := offdiag closed i j hij'
  refine Or.inr (le_antisymm hJ ?_)
  intro Y hY
  have h : star (show Mat n from Y) = -Y ∧ (show Mat n from Y).trace = 0 := mem.mp hY
  exact extract_real (J:=I) hJ (full closed off Y h.2) h.1

#print axioms simple

end YM.HS.SU
