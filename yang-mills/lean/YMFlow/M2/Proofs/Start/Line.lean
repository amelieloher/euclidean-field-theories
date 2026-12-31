module

public import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Misc.Misc12

/-!
# l.start: a function of finitely many links along the line `s ↦ sA`

A function `r` of the fields of `ℤ⁴` which depends on the links of a finite set `Y` and has six continuous
derivatives along the slices is a `C⁶` function `ρ` of its components on `Y` (`contDiff_rhoY`); its
derivatives at given links are those of `ρ` (`dirDeriv_eq_rho`). Along the line `s ↦ sA` the derivative of
`D^j r(sA)(e)[X]` is `Σ_{y ∈ Y} D^{j+1} r(sA)(y, e)[A_y, X]` (`hasDerivAt_line`), whence the bounds of the
first and second order Taylor remainders (`abs_sub_le_line`, `abs_sub_sub_le_line`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow Set

variable {N : ℕ}

/-- The extension by `0` of a field on the links of `Y`. -/
@[expose] def extY (Y : Finset (Link ℤ)) (v : Y → Lie N) : Field ℤ (Lie N) :=
  fun e => if h : e ∈ Y then v ⟨e, h⟩ else 0

/-- The function `r` of the components on `Y`. -/
@[expose] def rhoY (r : Field ℤ (Lie N) → ℝ) (Y : Finset (Link ℤ)) : (Y → Lie N) → ℝ :=
  fun v => r (extY Y v)

theorem rhoY_res {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)} (hr : DependsOn r (Y : Set (Link ℤ)))
    (A : Field ℤ (Lie N)) : rhoY r Y (Lib.Misc.rT Y A) = r A := by
  unfold rhoY
  apply hr
  intro e he
  have he' : e ∈ Y := he
  simp [extY, Lib.Misc.rT, he']

theorem resY_add (Y : Finset (Link ℤ)) (A B : Field ℤ (Lie N)) :
    Lib.Misc.rT Y (A + B) = Lib.Misc.rT Y A + Lib.Misc.rT Y B := rfl

theorem resY_smul (Y : Finset (Link ℤ)) (s : ℝ) (A : Field ℤ (Lie N)) :
    Lib.Misc.rT Y (s • A) = s • Lib.Misc.rT Y A := rfl

theorem resY_sum {ι : Type} (Y : Finset (Link ℤ)) (S : Finset ι) (A : ι → Field ℤ (Lie N)) :
    Lib.Misc.rT Y (∑ i ∈ S, A i) = ∑ i ∈ S, Lib.Misc.rT Y (A i) := by
  funext y
  simp [Lib.Misc.rT, Finset.sum_apply]

/-- **`ρ` is `C⁶`**: it is a slice through `0` in the directions of an orthonormal basis at the links of
`Y`, composed with the coordinates. -/
theorem contDiff_rhoY {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)}
    (hr : DependsOn r (Y : Set (Link ℤ))) (hs : SmoothSlices 6 r) : ContDiff ℝ 6 (rhoY r Y) := by
  classical
  set ι := {y // y ∈ Y} × LieIdx N
  set n := Fintype.card ι
  set eqv : Fin n ≃ ι := (Fintype.equivFin ι).symm
  set T : (Y → Lie N) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun k =>
    (innerSL ℝ (lieBasis N (eqv k).2)).comp (ContinuousLinearMap.proj (eqv k).1)
  have hT : ∀ v k, T v k = inner ℝ (lieBasis N (eqv k).2) (v (eqv k).1) := fun v k => rfl
  have key : rhoY r Y = (fun t : Fin n → ℝ =>
      r (0 + ∑ k, t k • atLink ((eqv k).1 : Link ℤ) (lieBasis N (eqv k).2))) ∘ T := by
    funext v
    simp only [Function.comp_apply, rhoY]
    apply hr
    intro e he
    have he' : e ∈ Y := he
    simp only [zero_add, hT, Finset.sum_apply, Pi.smul_apply, atLink]
    rw [Equiv.sum_comp eqv (fun p : ι => inner ℝ (lieBasis N p.2) (v p.1) •
      (Pi.single (p.1 : Link ℤ) (lieBasis N p.2) : Field ℤ (Lie N)) e), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (⟨e, he'⟩ : {y // y ∈ Y})]
    · simp only [Pi.single_eq_same, extY, dif_pos he']
      exact ((lieBasis N).sum_repr' (v ⟨e, he'⟩)).symm
    · intro y _ hy
      have hne : e ≠ (y : Link ℤ) := fun h => hy (Subtype.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [key]
  exact (hs n 0 _ _).comp T.contDiff

/-- **The derivatives of `r` are those of `ρ`**, up to the order `4`. -/
theorem dirDeriv_eq_rho {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)}
    (hr : DependsOn r (Y : Set (Link ℤ))) (hs : SmoothSlices 6 r) {j : ℕ} (hj : j ≤ 4)
    (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    dirDeriv r A es Xs =
      iteratedFDeriv ℝ j (rhoY r Y) (Lib.Misc.rT Y A) (fun i => Lib.Misc.rT Y (atLink (es i) (Xs i))) := by
  unfold dirDeriv
  set w : Fin j → (Y → Lie N) := fun i => Lib.Misc.rT Y (atLink (es i) (Xs i))
  have hsl : (fun t : Fin j → ℝ => r (A + ∑ i, t i • atLink (es i) (Xs i))) =
      fun t => rhoY r Y (YMFlow.Lib.Taylor.sliceL w t + Lib.Misc.rT Y A) := by
    funext t
    rw [← rhoY_res hr, resY_add, resY_sum, YMFlow.Lib.Taylor.sliceL_apply, add_comm]
    rfl
  rw [hsl, YMFlow.Lib.Taylor.iteratedFDeriv_affine ((contDiff_rhoY hr hs).of_le (by norm_num))
    (YMFlow.Lib.Taylor.sliceL w) (Lib.Misc.rT Y A) hj]
  simp only [YMFlow.Lib.Taylor.sliceL_single, w]

/-- A continuous multilinear map is additive in its first argument over finite sums. -/
theorem cml_cons_sum {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) ℝ) (w : Fin n → E) {α : Type}
    (S : Finset α) (u : α → E) :
    M (Fin.cons (∑ a ∈ S, u a) w) = ∑ a ∈ S, M (Fin.cons (u a) w) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact M.map_coord_zero (0 : Fin (n + 1)) (by simp)
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, M.cons_add, ih]

theorem resY_eq_sum (Y : Finset (Link ℤ)) (A : Field ℤ (Lie N)) :
    Lib.Misc.rT Y A = ∑ y ∈ Y, Lib.Misc.rT Y (atLink y (A y)) := by
  classical
  funext z
  simp only [Lib.Misc.rT, Finset.sum_apply, atLink, Pi.single_apply]
  rw [Finset.sum_ite_eq Y z.1 (fun y => A y), if_pos z.2]

/-- **The derivative along the line** `s ↦ sA`, up to the order `3`. -/
theorem hasDerivAt_line {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)}
    (hr : DependsOn r (Y : Set (Link ℤ))) (hs : SmoothSlices 6 r) {j : ℕ} (hj : j < 4)
    (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) (s : ℝ) :
    HasDerivAt (fun s : ℝ => dirDeriv r (s • A) es Xs)
      (∑ y ∈ Y, dirDeriv r (s • A) (Fin.cons y es) (Fin.cons (A y) Xs)) s := by
  set w : Fin j → (Y → Lie N) := fun i => Lib.Misc.rT Y (atLink (es i) (Xs i))
  have e1 : (fun s : ℝ => dirDeriv r (s • A) es Xs) =
      fun s => iteratedFDeriv ℝ j (rhoY r Y) (s • Lib.Misc.rT Y A) w := by
    funext s
    rw [dirDeriv_eq_rho hr hs hj.le, resY_smul]
  rw [e1]
  have h := YMFlow.Lib.Taylor.hasDerivAt_iterLine ((contDiff_rhoY hr hs).of_le (by norm_num)) hj w
    (Lib.Misc.rT Y A) s
  refine h.congr_deriv ?_
  rw [resY_eq_sum Y A, cml_cons_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [dirDeriv_eq_rho hr hs (by omega), resY_smul, ← resY_eq_sum Y A]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [w]

/-- **First order**: `|D^j r(A) - D^j r(0)|` is at most a bound of the derivative along the line. -/
theorem abs_sub_le_line {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)}
    (hr : DependsOn r (Y : Set (Link ℤ))) (hs : SmoothSlices 6 r) {j : ℕ} (hj : j < 4)
    (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) {M : ℝ}
    (hM : ∀ s ∈ Ico (0 : ℝ) 1,
      |∑ y ∈ Y, dirDeriv r (s • A) (Fin.cons y es) (Fin.cons (A y) Xs)| ≤ M) :
    |dirDeriv r A es Xs - dirDeriv r 0 es Xs| ≤ M := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => dirDeriv r (s • A) es Xs)
    (fun s _ => (hasDerivAt_line hr hs hj A es Xs s).hasDerivWithinAt)
    (fun s hs' => by rw [Real.norm_eq_abs]; exact hM s hs')
  simpa only [one_smul, zero_smul, Real.norm_eq_abs] using h

/-- **Second order**: `|D^j r(A) - D^j r(0) - Σ_y D^{j+1} r(0)(y, ·)[A_y, ·]|` is at most a bound of the
second derivative along the line. -/
theorem abs_sub_sub_le_line {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)}
    (hr : DependsOn r (Y : Set (Link ℤ))) (hs : SmoothSlices 6 r) {j : ℕ} (hj : j < 3)
    (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) {M : ℝ}
    (hM : ∀ s ∈ Ico (0 : ℝ) 1, |∑ y ∈ Y, ∑ z ∈ Y, dirDeriv r (s • A) (Fin.cons z (Fin.cons y es))
      (Fin.cons (A z) (Fin.cons (A y) Xs))| ≤ M) :
    |dirDeriv r A es Xs - dirDeriv r 0 es Xs -
      ∑ y ∈ Y, dirDeriv r 0 (Fin.cons y es) (Fin.cons (A y) Xs)| ≤ M := by
  set f' : ℝ → ℝ := fun s => ∑ y ∈ Y, dirDeriv r (s • A) (Fin.cons y es) (Fin.cons (A y) Xs)
  have hf' : ∀ s, HasDerivAt f' (∑ y ∈ Y, ∑ z ∈ Y, dirDeriv r (s • A) (Fin.cons z (Fin.cons y es))
      (Fin.cons (A z) (Fin.cons (A y) Xs))) s := fun s =>
    HasDerivAt.fun_sum fun y _ => hasDerivAt_line hr hs (by omega) A _ _ s
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_lt_one⟩)
  have hdiff : ∀ s ∈ Ico (0 : ℝ) 1, |f' s - f' 0| ≤ M := by
    intro s hs'
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := f') (C := M)
      (fun x _ => (hf' x).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact hM x hx) s
      ⟨hs'.1, hs'.2.le⟩
    rw [Real.norm_eq_abs, sub_zero] at h
    exact h.trans (by nlinarith [hs'.2])
  set g : ℝ → ℝ := fun s => dirDeriv r (s • A) es Xs - s * f' 0
  have hg : ∀ s, HasDerivAt g (f' s - f' 0) s := fun s => by
    have h1 := hasDerivAt_line hr hs (by omega) A es Xs s
    have h2 := (hasDerivAt_id s).mul_const (f' 0)
    exact (h1.sub h2).congr_deriv (by simp [f'])
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g)
    (fun s _ => (hg s).hasDerivWithinAt) (fun s hs' => by rw [Real.norm_eq_abs]; exact hdiff s hs')
  simp only [g, f', one_smul, zero_smul, one_mul, zero_mul, sub_zero, Real.norm_eq_abs] at h
  convert h using 2
  ring

/-- **Exchange of the first two links** of a derivative of order at most `4`. -/
theorem dirDeriv_swap {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)}
    (hr : DependsOn r (Y : Set (Link ℤ))) (hs : SmoothSlices 6 r) {k : ℕ} (hk : k ≤ 2)
    (A : Field ℤ (Lie N)) (a b : Link ℤ) (es : Fin k → Link ℤ) (u v : Lie N) (Xs : Fin k → Lie N) :
    dirDeriv r A (Fin.cons a (Fin.cons b es)) (Fin.cons u (Fin.cons v Xs)) =
      dirDeriv r A (Fin.cons b (Fin.cons a es)) (Fin.cons v (Fin.cons u Xs)) := by
  rw [dirDeriv_eq_rho hr hs (by omega), dirDeriv_eq_rho hr hs (by omega)]
  rw [← YMFlow.Lib.Taylor.iteratedFDeriv_swap01
    (((contDiff_rhoY hr hs).of_le (by exact_mod_cast (show k + 2 ≤ 6 by omega))).contDiffAt)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simp
  · simp
  · have h0 : (i.succ.succ : Fin (k + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (i.succ.succ : Fin (k + 2)) ≠ 1 := fun h => by
      have := congrArg Fin.val h; simp at this
    simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 h1]

theorem resY_atLink_sum (Y : Finset (Link ℤ)) (y : Link ℤ) {α : Type} (S : Finset α) (c : α → ℝ)
    (u : α → Lie N) :
    Lib.Misc.rT Y (atLink y (∑ a ∈ S, c a • u a)) = ∑ a ∈ S, c a • Lib.Misc.rT Y (atLink y (u a)) := by
  classical
  funext z
  simp only [Lib.Misc.rT, atLink, Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- **Linearity in the first direction** of a derivative of order at most `4`. -/
theorem dirDeriv_cons_sum {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)}
    (hr : DependsOn r (Y : Set (Link ℤ))) (hs : SmoothSlices 6 r) {k : ℕ} (hk : k ≤ 3)
    (A : Field ℤ (Lie N)) (y : Link ℤ) (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) {α : Type}
    (S : Finset α) (c : α → ℝ) (u : α → Lie N) :
    dirDeriv r A (Fin.cons y es) (Fin.cons (∑ a ∈ S, c a • u a) Xs) =
      ∑ a ∈ S, c a * dirDeriv r A (Fin.cons y es) (Fin.cons (u a) Xs) := by
  simp only [dirDeriv_eq_rho hr hs (show k + 1 ≤ 4 by omega)]
  have hv : ∀ w : Lie N, (fun i : Fin (k + 1) =>
      Lib.Misc.rT Y (atLink ((Fin.cons y es : Fin (k + 1) → Link ℤ) i)
        ((Fin.cons w Xs : Fin (k + 1) → Lie N) i))) =
      Fin.cons (Lib.Misc.rT Y (atLink y w)) (fun i => Lib.Misc.rT Y (atLink (es i) (Xs i))) := by
    intro w
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  simp only [hv, resY_atLink_sum, cml_cons_sum, ContinuousMultilinearMap.cons_smul, smul_eq_mul]

end YMFlow.M2.Proofs.Start
