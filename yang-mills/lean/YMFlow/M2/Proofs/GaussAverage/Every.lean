module

public import YMFlow.M2.Proofs.GaussAverage.Deriv

/-!
# l.gaussaverage, helper: consequences of (e.everyfield) for one tuple of links

For a family of terms with (e.everyfield) (`EveryFieldFam c C β r`) the sum over the terms of the sizes of
their derivatives at a tuple `(e₁, e_2, …)` is at most `C β^C e^{-cρ/(1+(log β)²)}`, `ρ` the largest distance
from `e₁` of a link of the tuple (the terms with a nonzero derivative depend on every link of the tuple); the
same for the terms depending on a link at distance `≥ R`. The termwise derivatives are absolutely summable.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The largest distance from `e₁` of the links `e_k`. -/
@[expose] def rho (e₁ : Link ℤ) {j : ℕ} (es : Fin j → Link ℤ) : ℕ :=
  Finset.univ.sup fun k => ldist e₁ (es k)

theorem ldist_le_rho (e₁ : Link ℤ) {j : ℕ} (es : Fin j → Link ℤ) (k : Fin j) :
    ldist e₁ (es k) ≤ rho e₁ es :=
  Finset.le_sup (f := fun k => ldist e₁ (es k)) (Finset.mem_univ k)

/-- The bound of (e.everyfield). -/
@[expose] def Eb (c C β x : ℝ) : ℝ := C * β ^ C * Real.exp (-(c * x) / (1 + Real.log β ^ 2))

theorem Eb_nonneg {c C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β) (x : ℝ) : 0 ≤ Eb c C β x := by
  unfold Eb; have := Real.rpow_nonneg hβ C; positivity

theorem smoothSlices_mono {f : Field ℤ (Lie N) → ℝ} {n m : ℕ} (h : SmoothSlices n f) (hmn : m ≤ n) :
    SmoothSlices m f :=
  fun k A es Xs => (h k A es Xs).of_le (by exact_mod_cast hmn)

theorem dirDerivSup_eq_zero {f : Field ℤ (Lie N) → ℝ} {A : Field ℤ (Lie N)} {j : ℕ}
    {es : Fin j → Link ℤ} (h : ∀ Xs, dirDeriv f A es Xs = 0) : dirDerivSup f A es = 0 := by
  unfold dirDerivSup
  simp [h]

variable {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}

/-- A term with a nonzero derivative at `(e₁, es)` depends on `e₁` and on a link at distance `ρ(es)`. -/
theorem dep_of_ne_zero (hev : EveryFieldFam c C β r) {j : ℕ} (hj : j < 6) (i : ι)
    (F : Field ℤ (Lie N)) (e₁ : Link ℤ) (es : Fin j → Link ℤ)
    (h : dirDerivSup (r i) F (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) ≠ 0) :
    DependsOnLink (r i) e₁ ∧ ∃ f, DependsOnLink (r i) f ∧ (rho e₁ es : ℝ) ≤ (ldist e₁ f : ℝ) := by
  have hs : SmoothSlices (j + 1) (r i) := smoothSlices_mono (hev.1 i) (by omega)
  have hdep : ∀ k : Fin (j + 1), DependsOnLink (r i) ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) k) := by
    intro k
    by_contra hk
    exact h (dirDerivSup_eq_zero fun Xs => dirDeriv_eq_zero_of_not_dep hs F _ Xs k hk)
  refine ⟨by simpa using hdep 0, ?_⟩
  rcases (Finset.univ : Finset (Fin j)).eq_empty_or_nonempty with h0 | h0
  · refine ⟨e₁, by simpa using hdep 0, ?_⟩
    have : rho e₁ es = 0 := by unfold rho; rw [h0, Finset.sup_empty]; rfl
    rw [this]; exact_mod_cast Nat.zero_le _
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ h0 fun k => ldist e₁ (es k)
    refine ⟨es k, by simpa using hdep k.succ, ?_⟩
    unfold rho; rw [hk]

/-- The sum over a set of terms which have nonzero derivatives at `(e₁, es)` only when they are counted in
(e.everyfield) at distance `R`. -/
theorem tsum_indicator_le (hev : EveryFieldFam c C β r) {j : ℕ} (hj : j < 6) (F : Field ℤ (Lie N))
    (e₁ : Link ℤ) (es : Fin j → Link ℤ) (R : ℝ) (hR : 0 ≤ R) (T : Set ι)
    (hT : ∀ i ∈ T, dirDerivSup (r i) F (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) ≠ 0 →
      ∃ f, DependsOnLink (r i) f ∧ R ≤ (ldist e₁ f : ℝ)) :
    ∑' i, T.indicator (fun i => dirDerivSup (r i) F (Fin.cons e₁ es : Fin (j + 1) → Link ℤ)) i ≤
      ENNReal.ofReal (Eb c C β R) := by
  set S : Set ι := {i | DependsOnLink (r i) e₁ ∧ ∃ f, DependsOnLink (r i) f ∧ R ≤ (ldist e₁ f : ℝ)}
  set g := fun i => dirDerivSup (r i) F (Fin.cons e₁ es : Fin (j + 1) → Link ℤ)
  have h1 : ∀ i, T.indicator g i ≤ S.indicator g i := by
    intro i
    by_cases hiT : i ∈ T
    · rw [Set.indicator_of_mem hiT]
      by_cases hg : g i = 0
      · rw [hg]; exact zero_le
      · have hS : i ∈ S := ⟨(dep_of_ne_zero hev hj i F e₁ es hg).1, hT i hiT hg⟩
        rw [Set.indicator_of_mem hS]
    · rw [Set.indicator_of_notMem hiT]; exact zero_le
  calc ∑' i, T.indicator g i ≤ ∑' i, S.indicator g i := ENNReal.tsum_le_tsum h1
    _ = ∑' i : S, g i := (tsum_subtype S g).symm
    _ ≤ everyFieldSumFam r F e₁ R j :=
        ENNReal.tsum_le_tsum fun i => ENNReal.le_tsum (f := fun es' : Fin j → Link ℤ =>
          dirDerivSup (r i.1) F (Fin.cons e₁ es' : Fin (j + 1) → Link ℤ)) es
    _ ≤ _ := hev.2 F e₁ R hR j hj

/-- **All terms at a tuple**: `Σ_i |D r_i(F)(e₁, es)| ≤ E(ρ(es))`. -/
theorem tsum_sup_le (hev : EveryFieldFam c C β r) {j : ℕ} (hj : j < 6) (F : Field ℤ (Lie N))
    (e₁ : Link ℤ) (es : Fin j → Link ℤ) {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ rho e₁ es) :
    ∑' i, dirDerivSup (r i) F (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) ≤
      ENNReal.ofReal (Eb c C β R) := by
  have := tsum_indicator_le hev hj F e₁ es R hR0 Set.univ fun i _ hi => by
    obtain ⟨-, f, hf, hd⟩ := dep_of_ne_zero hev hj i F e₁ es hi
    exact ⟨f, hf, hR.trans hd⟩
  simpa using this

/-- The far set: the terms which depend on a link at distance `≥ R` from `e₁`. -/
@[expose] def farSet (r : ι → Field ℤ (Lie N) → ℝ) (e₁ : Link ℤ) (R : ℝ) : Set ι :=
  {i | ∃ f, DependsOnLink (r i) f ∧ R ≤ (ldist e₁ f : ℝ)}

/-- **The far terms at a tuple**: at most `E(R)`. -/
theorem tsum_far_le (hev : EveryFieldFam c C β r) {j : ℕ} (hj : j < 6) (F : Field ℤ (Lie N))
    (e₁ : Link ℤ) (es : Fin j → Link ℤ) {R : ℝ} (hR0 : 0 ≤ R) :
    ∑' i, (farSet r e₁ R).indicator
        (fun i => dirDerivSup (r i) F (Fin.cons e₁ es : Fin (j + 1) → Link ℤ)) i ≤
      ENNReal.ofReal (Eb c C β R) :=
  tsum_indicator_le hev hj F e₁ es R hR0 _ fun _ hi _ => hi

/-- `Σ_i |D r_i(F)[X]| ≤ M^{j+1} E(0)` in any directions. -/
theorem tsum_enorm_le (hev : EveryFieldFam c C β r) {j : ℕ} (hj : j < 6) (F : Field ℤ (Lie N))
    (E : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N) :
    ∑' i, ‖dirDeriv (r i) F E Xs‖ₑ ≤
      ENNReal.ofReal (dirSize Xs ^ (j + 1)) * ENNReal.ofReal (Eb c C β 0) := by
  have hE : E = Fin.cons (E 0) (Fin.tail E) := (Fin.cons_self_tail E).symm
  calc ∑' i, ‖dirDeriv (r i) F E Xs‖ₑ ≤
        ∑' i, ENNReal.ofReal (dirSize Xs ^ (j + 1)) * dirDerivSup (r i) F E :=
        ENNReal.tsum_le_tsum fun i =>
          enorm_dirDeriv_le (smoothSlices_mono (hev.1 i) (by omega)) F E Xs
    _ = ENNReal.ofReal (dirSize Xs ^ (j + 1)) * ∑' i, dirDerivSup (r i) F E := ENNReal.tsum_mul_left
    _ ≤ _ := by
        gcongr
        rw [hE]
        exact tsum_sup_le hev hj F _ _ le_rfl (Nat.cast_nonneg _)

/-- **The termwise derivatives are absolutely summable** at every field. -/
theorem summable_abs (hev : EveryFieldFam c C β r) {j : ℕ} (hj : j < 6) (F : Field ℤ (Lie N))
    (E : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N) :
    Summable fun i => |dirDeriv (r i) F E Xs| := by
  have h := tsum_enorm_le hev hj F E Xs
  have hne : ∑' i, ‖dirDeriv (r i) F E Xs‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
  have := ENNReal.summable_toReal hne
  simpa [Real.enorm_eq_ofReal_abs] using this

end YMFlow.M2.Proofs.GaussAverage
