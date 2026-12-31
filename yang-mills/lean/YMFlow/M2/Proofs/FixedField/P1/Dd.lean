module

public import YMFlow.M2.Proofs.FixedField.S2.Charts2

/-!
# l.fixedfield (i), helper: `dirDeriv` as a form

For `F` of class `C^l` along the finite slices at `0`, `dirDeriv F 0 es Xs` is the `l`-th derivative at `0` of the
chart `w ↦ F(extendZero S w)` at the vectors `Xs i` at `es i` (`dirDeriv_eq_chartF`); so it is multilinear in `Xs`,
and `ddForm F l` is the form with these coefficients (`ddForm_apply`). At order two it is symmetric
(`dirDeriv_two_swap`, Mathlib `ContDiffAt.isSymmSndFDerivAt`). `dirDeriv` is additive in `F` (`dirDeriv_add`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.Taylor (iteratedFDeriv_comp_affine)

namespace YMFlow.M2.Proofs.FixedField.P1

open YMFlow

variable {N : ℕ}

/-- `F` on the fields supported in `S`. -/
def chartF (F : Field ℤ (Lie N) → ℝ) (S : Finset (Link ℤ)) (w : S → Lie N) : ℝ := F (extendZero S w)

theorem extendZero_eq_sum (S : Finset (Link ℤ)) (w : S → Lie N) :
    extendZero S w = ∑ p : S × LieIdx N, inner ℝ (lieBasis N p.2) (w p.1) • atLink p.1.1 (lieBasis N p.2) := by
  funext e
  exact S2.extendZero_apply_basis S w e

/-- **The chart is `C^n`** when `F` is `C^n` along the slices at `0`. -/
theorem contDiffAt_chartF {F : Field ℤ (Lie N) → ℝ} {n : ℕ} (h : SmoothSlicesAt n F 0) (S : Finset (Link ℤ)) :
    ContDiffAt ℝ n (chartF F S) 0 := by
  set eq := Fintype.equivFin (S × LieIdx N)
  set K := Fintype.card (S × LieIdx N)
  set es : Fin K → Link ℤ := fun κ => (eq.symm κ).1.1
  set Xs : Fin K → Lie N := fun κ => lieBasis N (eq.symm κ).2
  set φ : (S → Lie N) →L[ℝ] (Fin K → ℝ) := ContinuousLinearMap.pi fun κ =>
    (innerSL ℝ (lieBasis N (eq.symm κ).2)).comp (ContinuousLinearMap.proj (eq.symm κ).1)
  have hφ : ∀ w κ, φ w κ = inner ℝ (lieBasis N (eq.symm κ).2) (w (eq.symm κ).1) := fun w κ => rfl
  have hid : chartF F S = fun w => F (0 + ∑ κ, φ w κ • atLink (es κ) (Xs κ)) := by
    funext w
    simp only [chartF, zero_add, hφ]
    rw [extendZero_eq_sum]
    exact congrArg F (Equiv.sum_comp eq.symm
      (fun p : S × LieIdx N => inner ℝ (lieBasis N p.2) (w p.1) • atLink p.1.1 (lieBasis N p.2))).symm
  have h0 : ContDiffAt ℝ n (fun t : Fin K → ℝ => F (0 + ∑ i, t i • atLink (es i) (Xs i))) (φ 0) := by
    rw [map_zero]; exact h K es Xs
  rw [hid]
  exact h0.comp 0 φ.contDiff.contDiffAt

/-- **`dirDeriv` is the derivative of the chart** at the vectors `Xs i` at the links `l i`. -/
theorem dirDeriv_eq_chartF {F : Field ℤ (Lie N) → ℝ} {S : Finset (Link ℤ)} {n : ℕ}
    (hg : ContDiffAt ℝ n (chartF F S) 0) (l : Fin n → S) (Xs : Fin n → Lie N) :
    dirDeriv F 0 (fun i => (l i).1) Xs =
      iteratedFDeriv ℝ n (chartF F S) 0 (fun i => Pi.single (l i) (Xs i)) := by
  set Λ : (Fin n → ℝ) →L[ℝ] (S → Lie N) :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (Pi.single (l i) (Xs i) : S → Lie N)
  have hΛ : ∀ t, Λ t = ∑ i, t i • (Pi.single (l i) (Xs i) : S → Lie N) := fun t => by
    simp only [Λ, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  have hid : (fun t : Fin n → ℝ => F (0 + ∑ i, t i • atLink (l i).1 (Xs i))) =
      fun t => chartF F S (0 + Λ t) := by
    funext t
    simp only [chartF, zero_add]
    congr 1
    funext e
    rw [hΛ, Finset.sum_apply]
    unfold extendZero
    by_cases he : e ∈ S
    · rw [dif_pos he, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, atLink, Pi.single_apply]
      by_cases hi : e = (l i).1
      · have : (⟨e, he⟩ : S) = l i := Subtype.ext hi
        rw [if_pos hi, if_pos this]
      · have : (⟨e, he⟩ : S) ≠ l i := fun h => hi (congrArg Subtype.val h)
        rw [if_neg hi, if_neg this]
    · rw [dif_neg he]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : e ≠ (l i).1 := fun h => he (h ▸ (l i).2)
      simp [atLink, this]
  unfold dirDeriv
  rw [hid, iteratedFDeriv_comp_affine Λ (p := 0) (x := 0) (by simpa using hg)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, add_zero]
  congr 1
  funext i
  rw [hΛ, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- The links of a tuple, as a finite set. -/
def linksOf {l : ℕ} (es : Fin l → Link ℤ) : Finset (Link ℤ) := Finset.univ.image es

theorem mem_linksOf {l : ℕ} (es : Fin l → Link ℤ) (i : Fin l) : es i ∈ linksOf es :=
  Finset.mem_image_of_mem es (Finset.mem_univ i)

/-- **The form of the derivatives of `F` at `0`.** -/
def ddForm (F : Field ℤ (Lie N) → ℝ) (l : ℕ) : Form N l := fun es =>
  (iteratedFDeriv ℝ l (chartF F (linksOf es)) 0).compContinuousLinearMap
    (fun i => ContinuousLinearMap.single ℝ (fun _ : linksOf es => Lie N) ⟨es i, mem_linksOf es i⟩)

theorem ddForm_apply {F : Field ℤ (Lie N) → ℝ} {l : ℕ} (h : SmoothSlicesAt l F 0) (es : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) : ddForm F l es Xs = dirDeriv F 0 es Xs := by
  have := dirDeriv_eq_chartF (contDiffAt_chartF h (linksOf es))
    (fun i => (⟨es i, mem_linksOf es i⟩ : linksOf es)) Xs
  simp only at this
  rw [this]
  rfl

/-- `dirDeriv` at order two is symmetric for a function of class `C²` along the slices. -/
theorem dirDeriv_two_swap {F : Field ℤ (Lie N) → ℝ} (h : SmoothSlicesAt 2 F 0) (e e' : Link ℤ) (Y Y' : Lie N) :
    dirDeriv F 0 ![e', e] ![Y', Y] = dirDeriv F 0 ![e, e'] ![Y, Y'] := by
  classical
  set S : Finset (Link ℤ) := {e, e'}
  have he : e ∈ S := by simp [S]
  have he' : e' ∈ S := by simp [S]
  have hc := contDiffAt_chartF h S
  have h1 := dirDeriv_eq_chartF hc ![⟨e, he⟩, ⟨e', he'⟩] ![Y, Y']
  have h2 := dirDeriv_eq_chartF hc ![⟨e', he'⟩, ⟨e, he⟩] ![Y', Y]
  have hl1 : (fun i => (![(⟨e, he⟩ : S), ⟨e', he'⟩] i).1) = ![e, e'] := by
    funext i; fin_cases i <;> rfl
  have hl2 : (fun i => (![(⟨e', he'⟩ : S), ⟨e, he⟩] i).1) = ![e', e] := by
    funext i; fin_cases i <;> rfl
  rw [hl1] at h1
  rw [hl2] at h2
  rw [h1, h2, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have hs := (hc.isSymmSndFDerivAt (by simp)) (Pi.single ⟨e', he'⟩ Y')
    (Pi.single ⟨e, he⟩ Y)
  simpa using hs

theorem ddForm_two_isSymm {F : Field ℤ (Lie N) → ℝ} (h : SmoothSlicesAt 2 F 0) : (ddForm F 2).IsSymm := by
  intro σ es Xs
  rw [ddForm_apply h, ddForm_apply h]
  have h2 : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
  rcases h2 σ with rfl | rfl
  · rfl
  · have he : es ∘ Equiv.swap 0 1 = ![es 1, es 0] := by funext i; fin_cases i <;> rfl
    have hX : Xs ∘ Equiv.swap 0 1 = ![Xs 1, Xs 0] := by funext i; fin_cases i <;> rfl
    have he' : es = ![es 0, es 1] := by funext i; fin_cases i <;> rfl
    have hX' : Xs = ![Xs 0, Xs 1] := by funext i; fin_cases i <;> rfl
    rw [he, hX, dirDeriv_two_swap h, ← he', ← hX']

/-- `dirDeriv` is additive in the function, for functions of class `C^k` along the slices. -/
theorem dirDeriv_add {F G : Field ℤ (Lie N) → ℝ} {k : ℕ} (hF : SmoothSlicesAt k F 0) (hG : SmoothSlicesAt k G 0)
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    dirDeriv (fun A => F A + G A) 0 es Xs = dirDeriv F 0 es Xs + dirDeriv G 0 es Xs := by
  unfold dirDeriv
  beta_reduce
  rw [fun_iteratedFDeriv_add_apply (hF k es Xs) (hG k es Xs)]
  rfl

theorem dirDeriv_const_mul {F : Field ℤ (Lie N) → ℝ} {k : ℕ} (hF : SmoothSlicesAt k F 0) (a : ℝ)
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    dirDeriv (fun A => a * F A) 0 es Xs = a * dirDeriv F 0 es Xs := by
  unfold dirDeriv
  have h := iteratedFDeriv_const_smul_apply' (a := a) (hF k es Xs)
  simp only [smul_eq_mul] at h
  beta_reduce
  rw [h]
  rfl

theorem smoothSlicesAt_const_mul {F : Field ℤ (Lie N) → ℝ} {k : ℕ} (a : ℝ) (hF : SmoothSlicesAt k F 0) :
    SmoothSlicesAt k (fun A => a * F A) 0 :=
  fun m es Xs => contDiffAt_const.mul (hF m es Xs)

theorem smoothSlicesAt_sum {ι : Type} (s : Finset ι) {F : ι → Field ℤ (Lie N) → ℝ} {k : ℕ}
    (hF : ∀ i ∈ s, SmoothSlicesAt k (F i) 0) : SmoothSlicesAt k (fun A => ∑ i ∈ s, F i A) 0 := by
  classical
  intro m es Xs
  show ContDiffAt ℝ k (fun t : Fin m → ℝ => ∑ i ∈ s, F i (0 + ∑ j, t j • atLink (es j) (Xs j))) 0
  exact ContDiffAt.sum fun i hi => hF i hi m es Xs

theorem dirDeriv_sum {ι : Type} (s : Finset ι) {F : ι → Field ℤ (Lie N) → ℝ} {k : ℕ}
    (hF : ∀ i ∈ s, SmoothSlicesAt k (F i) 0) (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    dirDeriv (fun A => ∑ i ∈ s, F i A) 0 es Xs = ∑ i ∈ s, dirDeriv (F i) 0 es Xs := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold dirDeriv
    simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, SmoothSlicesAt k (F i) 0 := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [dirDeriv_add (hF a (Finset.mem_insert_self a s)) (smoothSlicesAt_sum s hs), ih hs]

end YMFlow.M2.Proofs.FixedField.P1
