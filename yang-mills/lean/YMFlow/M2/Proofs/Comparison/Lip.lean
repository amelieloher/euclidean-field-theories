module

public import YMFlow.M2.Proofs.Comparison.Family
public import YMFlow.M2.Proofs.Comparison.Slice

/-!
# p.comparison: the far tail and the local Lipschitz bound for families with (e.everyfield)

For a family `r` with `EveryFieldFam c C β r` whose terms depend on finitely many links:
* `far_family`: the sizes of the derivatives at `e, es` with the weight `(1 + diam)^D`, over the tuples of
  diameter at least `ρ`, sum to at most a power of `β` and of `log β` times `exp(-cρ/(8(1+log²β)))`;
* `lip_family`: if two fields differ by at most `δ` at the links within distance `ρ` of `e`, the termwise
  derivatives at `e, es` differ, summed over the terms, by at most `2Cβ^C exp(-cρ/(1+log²β)) + δCβ^C`
  (mean value theorem along the segment, Step 4 of the proof of p.comparison).
-/

public section

noncomputable section

open scoped ENNReal NNReal
open YMFlow

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ}

/-! ## Dependence on the near links -/

/-- A function of the links of `X` which does not depend on the links of `X` outside `p` is a function
of the links of `X` in `p`. -/
theorem dependsOn_filter {f : Field ℤ (Lie N) → ℝ} {X : Finset (Link ℤ)}
    (hf : DependsOn f (X : Set (Link ℤ))) (p : Link ℤ → Prop) [DecidablePred p]
    (hp : ∀ x ∈ X, ¬ p x → ¬ M2.DependsOnLink f x) :
    DependsOn f ((X.filter p : Finset (Link ℤ)) : Set (Link ℤ)) := by
  classical
  intro U U' h
  set Y := X.filter fun x => ¬ p x with hY
  have hind : ∀ S : Finset (Link ℤ), S ⊆ Y →
      f (fun e => if e ∈ S then U e else U' e) = f U' := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert y S hyS ih =>
      intro hsub
      have hyY : y ∈ Y := hsub (Finset.mem_insert_self y S)
      rw [← ih ((Finset.subset_insert y S).trans hsub)]
      have hnd : ¬ M2.DependsOnLink f y := by
        rw [hY, Finset.mem_filter] at hyY
        exact hp y hyY.1 hyY.2
      by_contra hne
      refine hnd ⟨_, _, fun e he => ?_, hne⟩
      by_cases heS : e ∈ S
      · simp [heS]
      · simp [heS, he]
  rw [← hind Y le_rfl]
  refine hf _ _ fun e he => ?_
  by_cases hpe : p e
  · have : e ∉ Y := by simp [hY, hpe]
    simp only [this, if_false]
    exact h e (by simp [Finset.mem_coe.1 he, hpe])
  · have : e ∈ Y := by simp [hY, Finset.mem_coe.1 he, hpe]
    simp [this]

/-! ## Sizes of derivatives -/

theorem dirDerivSup_congr_dep {k : ℕ} {f : Field ℤ (Lie N) → ℝ} {X : Set (Link ℤ)}
    (hf : DependsOn f X) {A₁ A₂ : Field ℤ (Lie N)} (h : ∀ x ∈ X, A₁ x = A₂ x) (es : Fin k → Link ℤ) :
    dirDerivSup f A₁ es = dirDerivSup f A₂ es := by
  unfold dirDerivSup
  simp_rw [dirDeriv_congr_dep hf h es]

/-- The size of a derivative does not change when the first two slots are exchanged. -/
theorem dirDerivSup_swap {k n : ℕ} {f : Field ℤ (Lie N) → ℝ} (hf : SmoothSlices n f) (hk : k + 2 ≤ n)
    (B : Field ℤ (Lie N)) (x e : Link ℤ) (es : Fin k → Link ℤ) :
    dirDerivSup f B (Fin.cons x (Fin.cons e es) : Fin (k + 2) → Link ℤ) =
      dirDerivSup f B (Fin.cons e (Fin.cons x es) : Fin (k + 2) → Link ℤ) := by
  set σ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 1
  have hT : (Fin.cons x (Fin.cons e es) : Fin (k + 2) → Link ℤ) =
      (Fin.cons e (Fin.cons x es) : Fin (k + 2) → Link ℤ) ∘ σ := by
    funext i
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => ?_) i') i
    · simp [σ]
    · simp [σ]
    · have h0 : (i''.succ.succ : Fin (k + 2)) ≠ 0 := Fin.succ_ne_zero _
      have h1 : (i''.succ.succ : Fin (k + 2)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [σ, Equiv.swap_apply_of_ne_of_ne h0 h1]
  unfold dirDerivSup
  rw [hT]
  apply le_antisymm
  · refine iSup₂_le fun Xs hXs => ?_
    have e1 : Xs = (Xs ∘ σ.symm) ∘ σ := by funext i; simp
    rw [e1, dirDeriv_perm hf (by omega) B _ _ σ]
    exact le_iSup₂ (f := fun (Ys : Fin (k + 2) → Lie N) (_ : ∀ i, ‖Ys i‖ ≤ 1) =>
      (‖dirDeriv f B (Fin.cons e (Fin.cons x es)) Ys‖₊ : ℝ≥0∞)) (Xs ∘ σ.symm) (fun i => hXs _)
  · refine iSup₂_le fun Ys hYs => ?_
    rw [← dirDeriv_perm hf (by omega) B _ Ys σ]
    exact le_iSup₂ (f := fun (Xs : Fin (k + 2) → Lie N) (_ : ∀ i, ‖Xs i‖ ≤ 1) =>
      (‖dirDeriv f B ((Fin.cons e (Fin.cons x es) : Fin (k + 2) → Link ℤ) ∘ σ) Xs‖₊ : ℝ≥0∞))
      (Ys ∘ σ) (fun i => hYs _)

/-! ## The mean value step for one term -/

/-- The derivative along the segment from `A'` to `A` of the derivative at `e, es` of a smooth function
of finitely many links within distance `ρ` of `e`, where `A` and `A'` differ by at most `δ`. -/
theorem near_term_deriv {g : Field ℤ (Lie N) → ℝ} (hg : SmoothSlices 6 g) {X : Finset (Link ℤ)}
    (hX : DependsOn g (X : Set (Link ℤ))) (A A' : Field ℤ (Lie N)) (e : Link ℤ) {δ : ℝ}
    (hAA : ∀ x ∈ X, ‖A x - A' x‖ ≤ δ) {j' : ℕ} (hj : j' < 5) (es : Fin j' → Link ℤ)
    (Xs : Fin (j' + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∃ φ' : ℝ → ℝ, (∀ τ : ℝ, HasDerivAt (fun τ : ℝ => dirDeriv g (A' + τ • (A - A'))
        (Fin.cons e es) Xs) (φ' τ) τ) ∧
      ∀ τ : ℝ, ENNReal.ofReal |φ' τ| ≤ ENNReal.ofReal δ *
        ∑' tl : Fin (j' + 1) → Link ℤ, dirDerivSup g (A' + τ • (A - A'))
          (Fin.cons e tl : Fin (j' + 2) → Link ℤ) := by
  classical
  set m := X.card
  set xs : Fin m → Link ℤ := fun j => (X.equivFin.symm j).1 with hxs
  have hxsX : ∀ j, xs j ∈ X := fun j => (X.equivFin.symm j).2
  have hxs_inj : Function.Injective xs := fun a b h => X.equivFin.symm.injective (Subtype.ext h)
  set vs : Fin m → Lie N := fun j => (A - A') (xs j) with hvs
  set w : Field ℤ (Lie N) := ∑ j, atLink (xs j) (vs j) with hw
  have hwX : ∀ x ∈ X, w x = (A - A') x := by
    intro x hx
    obtain ⟨j, hj⟩ : ∃ j, xs j = x := ⟨X.equivFin ⟨x, hx⟩, by simp [hxs]⟩
    rw [hw, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [atLink, hj, hvs]
    · intro b _ hb
      have : xs b ≠ x := fun h => hb (hxs_inj (h.trans hj.symm))
      simp [atLink, Ne.symm this]
    · simp
  have hfield : ∀ τ : ℝ, ∀ x ∈ (X : Set (Link ℤ)), (A' + τ • (A - A')) x = (A' + τ • w) x := by
    intro τ x hx
    simp [hwX x (Finset.mem_coe.1 hx)]
  refine ⟨fun τ => ∑ j, dirDeriv g (A' + τ • w) (Fin.cons (xs j) (Fin.cons e es))
      (Fin.cons (vs j) Xs), fun τ => ?_, fun τ => ?_⟩
  · have e1 : (fun τ : ℝ => dirDeriv g (A' + τ • (A - A')) (Fin.cons e es) Xs) =
        fun τ : ℝ => dirDeriv g (A' + τ • w) (Fin.cons e es) Xs :=
      funext fun τ => dirDeriv_congr_dep hX (hfield τ) _ _
    rw [e1]
    exact hasDerivAt_dirDeriv_line hg (by omega) A' xs vs (Fin.cons e es) Xs τ
  · -- the bound
    have hterm : ∀ j, ENNReal.ofReal |dirDeriv g (A' + τ • w) (Fin.cons (xs j) (Fin.cons e es))
        (Fin.cons (vs j) Xs)| ≤ ENNReal.ofReal δ *
        dirDerivSup g (A' + τ • (A - A')) (Fin.cons e (Fin.cons (xs j) es) : Fin (j' + 2) → Link ℤ) := by
      intro j
      rw [← Real.enorm_eq_ofReal_abs]
      refine (enorm_dirDeriv_le_prod hg (by omega) _ _ _).trans ?_
      rw [dirDerivSup_congr_dep hX (fun x hx => (hfield τ x hx).symm), dirDerivSup_swap hg (by omega)]
      gcongr
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      calc ‖vs j‖ₑ * ∏ i : Fin (j' + 1), ‖(Fin.cons (vs j) Xs : Fin (j' + 2) → Lie N) i.succ‖ₑ
          ≤ ‖vs j‖ₑ * 1 := by
            gcongr
            refine Finset.prod_le_one' fun i _ => ?_
            simp only [Fin.cons_succ]
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hXs i)
        _ ≤ ENNReal.ofReal δ := by
            rw [mul_one, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hAA _ (hxsX j))
    calc ENNReal.ofReal |∑ j, dirDeriv g (A' + τ • w) (Fin.cons (xs j) (Fin.cons e es))
          (Fin.cons (vs j) Xs)|
        ≤ ∑ j, ENNReal.ofReal |dirDeriv g (A' + τ • w) (Fin.cons (xs j) (Fin.cons e es))
          (Fin.cons (vs j) Xs)| := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
          exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ j, ENNReal.ofReal δ * dirDerivSup g (A' + τ • (A - A'))
          (Fin.cons e (Fin.cons (xs j) es) : Fin (j' + 2) → Link ℤ) := Finset.sum_le_sum fun j _ => hterm j
      _ = ENNReal.ofReal δ * ∑ tl ∈ Finset.univ.image fun j => (Fin.cons (xs j) es : Fin (j' + 1) → Link ℤ),
          dirDerivSup g (A' + τ • (A - A')) (Fin.cons e tl : Fin (j' + 2) → Link ℤ) := by
          rw [← Finset.mul_sum, Finset.sum_image]
          intro a _ b _ hab
          exact hxs_inj (by simpa using congrFun hab 0)
      _ ≤ _ := by gcongr; exact ENNReal.sum_le_tsum _

/-! ## Sums over the terms -/

/-- A sum of `if P i then g i else 0` is the sum over the subtype. -/
theorem tsum_ite_eq_subtype {ι : Type} (P : ι → Prop) [DecidablePred P] (g : ι → ℝ≥0∞) :
    ∑' i, (if P i then g i else 0) = ∑' i : {i // P i}, g i := by
  refine Eq.trans ?_ (tsum_subtype {i | P i} g).symm
  refine tsum_congr fun i => ?_
  by_cases hi : P i
  · rw [if_pos hi, Set.indicator_of_mem (show i ∈ {i | P i} from hi)]
  · rw [if_neg hi, Set.indicator_of_notMem (show i ∉ {i | P i} from hi)]

/-- The mean value theorem for a finite sum of absolute differences. -/
theorem sum_abs_sub_le {ι : Type} (S : Finset ι) (φ φ' : ι → ℝ → ℝ)
    (hd : ∀ i ∈ S, ∀ τ, HasDerivAt (φ i) (φ' i τ) τ) {M : ℝ}
    (hM : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∑ i ∈ S, |φ' i τ| ≤ M) :
    ∑ i ∈ S, |φ i 1 - φ i 0| ≤ M := by
  classical
  set σ : ι → ℝ := fun i => if 0 ≤ φ i 1 - φ i 0 then 1 else -1 with hσdef
  have hσ : ∀ i, |φ i 1 - φ i 0| = σ i * (φ i 1 - φ i 0) := by
    intro i
    by_cases h : 0 ≤ φ i 1 - φ i 0
    · rw [hσdef]; dsimp only; rw [if_pos h, abs_of_nonneg h, one_mul]
    · rw [hσdef]; dsimp only; rw [if_neg h, abs_of_neg (not_le.1 h)]; ring
  have hσ1 : ∀ i, |σ i| = 1 := fun i => by
    by_cases h : 0 ≤ φ i 1 - φ i 0
    · rw [hσdef]; dsimp only; rw [if_pos h, abs_one]
    · rw [hσdef]; dsimp only; rw [if_neg h, abs_neg, abs_one]
  set ψ : ℝ → ℝ := fun τ => ∑ i ∈ S, σ i * φ i τ with hψdef
  have hψ : ∀ τ, HasDerivAt ψ (∑ i ∈ S, σ i * φ' i τ) τ := fun τ =>
    HasDerivAt.fun_sum fun i hi => (hd i hi τ).const_mul (σ i)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := ψ) (a := 0) (b := 1) (C := M)
    (fun x _ => (hψ x).hasDerivWithinAt) (fun x hx => ?_) 1 (by simp)
  · have e1 : ψ 1 - ψ 0 = ∑ i ∈ S, |φ i 1 - φ i 0| := by
      simp only [hψdef, ← Finset.sum_sub_distrib, ← mul_sub, hσ]
    rw [e1, Real.norm_eq_abs, sub_zero, mul_one] at hmv
    exact (le_abs_self _).trans hmv
  · refine (norm_sum_le _ _).trans ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (hM x (Set.Ico_subset_Icc_self hx))
    rw [Real.norm_eq_abs, abs_mul, hσ1, one_mul]

/-- **The local Lipschitz bound** for a family with (e.everyfield) whose terms depend on finitely
many links: if `A` and `A'` differ by at most `δ` at the links within distance `ρ` of `e`, the termwise
derivatives at `e, es` in unit directions differ, summed over the terms, by at most
`2 C β^C exp(-cρ/(1 + log²β)) + δ C β^C`. -/
theorem lip_family {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (hF : M2.EveryFieldFam c C β r)
    (hdep : ∀ i, ∃ X : Finset (Link ℤ), DependsOn (r i) (X : Set (Link ℤ)))
    (hC : 0 < C) (hβ : 0 < β)
    (A A' : Field ℤ (Lie N)) (e : Link ℤ) {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hAA : ∀ f, (ldist e f : ℝ) < ρ → ‖A f - A' f‖ ≤ δ)
    {j' : ℕ} (hj : j' < 5) (es : Fin j' → Link ℤ) (Xs : Fin (j' + 1) → Lie N)
    (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' i, ‖dirDeriv (r i) A (Fin.cons e es) Xs - dirDeriv (r i) A' (Fin.cons e es) Xs‖ₑ ≤
      2 * ENNReal.ofReal (C * β ^ C * Real.exp (-(c * ρ) / (1 + Real.log β ^ 2))) +
        ENNReal.ofReal δ * ENNReal.ofReal (C * β ^ C) := by
  classical
  set T : ι → ℝ≥0∞ := fun i =>
    ‖dirDeriv (r i) A (Fin.cons e es) Xs - dirDeriv (r i) A' (Fin.cons e es) Xs‖ₑ with hT
  set Pf : ι → Prop := fun i => M2.DependsOnLink (r i) e ∧
    ∃ f, M2.DependsOnLink (r i) f ∧ ρ ≤ (ldist e f : ℝ) with hPf
  set Pn : ι → Prop := fun i => M2.DependsOnLink (r i) e ∧
    ¬ ∃ f, M2.DependsOnLink (r i) f ∧ ρ ≤ (ldist e f : ℝ) with hPn
  set sA : Field ℤ (Lie N) → ι → ℝ≥0∞ := fun B i =>
    dirDerivSup (r i) B (Fin.cons e es : Fin (j' + 1) → Link ℤ) with hsA
  have hsplit : ∀ i, T i ≤ (if Pf i then sA A i + sA A' i else 0) + (if Pn i then T i else 0) := by
    intro i
    by_cases hd : M2.DependsOnLink (r i) e
    · by_cases hfar : ∃ f, M2.DependsOnLink (r i) f ∧ ρ ≤ (ldist e f : ℝ)
      · have h1 : Pf i := ⟨hd, hfar⟩
        have h2 : ¬ Pn i := fun h => h.2 hfar
        rw [if_pos h1, if_neg h2, add_zero]
        exact enorm_sub_le.trans (add_le_add
          (YMFlow.Lib.OneStep.enorm_le_dirDerivSup _ _ _ _ hXs)
          (YMFlow.Lib.OneStep.enorm_le_dirDerivSup _ _ _ _ hXs))
      · have h2 : Pn i := ⟨hd, hfar⟩
        rw [if_pos h2]
        exact le_add_self
    · have hz : ∀ B : Field ℤ (Lie N), dirDeriv (r i) B (Fin.cons e es) Xs = 0 :=
        fun B => dirDeriv_eq_zero_of_not_dep B _ Xs 0 (by simpa using hd)
      simp [hT, hz]
  -- the far terms
  have hfar : ∑' i, (if Pf i then sA A i + sA A' i else 0) ≤
      2 * ENNReal.ofReal (C * β ^ C * Real.exp (-(c * ρ) / (1 + Real.log β ^ 2))) := by
    have hone : ∀ B, ∑' i, (if Pf i then sA B i else 0) ≤
        ENNReal.ofReal (C * β ^ C * Real.exp (-(c * ρ) / (1 + Real.log β ^ 2))) := by
      intro B
      refine le_trans ?_ (hF.2 B e ρ hρ j' (by omega))
      rw [tsum_ite_eq_subtype]
      exact ENNReal.tsum_le_tsum fun i => ENNReal.le_tsum es
    have hadd : ∀ i, (if Pf i then sA A i + sA A' i else 0) =
        (if Pf i then sA A i else 0) + (if Pf i then sA A' i else 0) := fun i => by
      split_ifs <;> simp
    simp_rw [hadd]
    rw [ENNReal.tsum_add, two_mul]
    exact add_le_add (hone A) (hone A')
  -- the near terms
  have hnear : ∑' i, (if Pn i then T i else 0) ≤ ENNReal.ofReal δ * ENNReal.ofReal (C * β ^ C) := by
    have hex : ∀ i, Pn i → ∃ φ' : ℝ → ℝ, (∀ τ : ℝ, HasDerivAt (fun τ : ℝ =>
        dirDeriv (r i) (A' + τ • (A - A')) (Fin.cons e es) Xs) (φ' τ) τ) ∧
        ∀ τ : ℝ, ENNReal.ofReal |φ' τ| ≤ ENNReal.ofReal δ *
          ∑' tl : Fin (j' + 1) → Link ℤ, dirDerivSup (r i) (A' + τ • (A - A'))
            (Fin.cons e tl : Fin (j' + 2) → Link ℤ) := by
      intro i hi
      obtain ⟨X, hX⟩ := hdep i
      have hX' := dependsOn_filter hX (fun f => (ldist e f : ℝ) < ρ) fun x _ hx hdx =>
        hi.2 ⟨x, hdx, not_lt.1 hx⟩
      exact near_term_deriv (hF.1 i) hX' A A' e
        (fun x hx => hAA x (Finset.mem_filter.1 hx).2) hj es Xs hXs
    choose! φ' hφ'1 hφ'2 using hex
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun S => ?_
    rw [← Finset.sum_filter]
    set S' := S.filter Pn
    have hTeq : ∀ i, T i = ENNReal.ofReal |dirDeriv (r i) (A' + (1 : ℝ) • (A - A')) (Fin.cons e es) Xs -
        dirDeriv (r i) (A' + (0 : ℝ) • (A - A')) (Fin.cons e es) Xs| := fun i => by
      rw [hT, ← Real.enorm_eq_ofReal_abs]
      simp
    simp_rw [hTeq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _, ← ENNReal.ofReal_mul hδ]
    refine ENNReal.ofReal_le_ofReal (sum_abs_sub_le S' (fun i τ =>
      dirDeriv (r i) (A' + τ • (A - A')) (Fin.cons e es) Xs) φ'
      (fun i hi τ => hφ'1 i (Finset.mem_filter.1 hi).2 τ) fun τ _ => ?_)
    have hCb : 0 ≤ δ * (C * β ^ C) := by positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hCb, ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _,
      ENNReal.ofReal_mul hδ]
    set Aτ := A' + τ • (A - A')
    calc ∑ i ∈ S', ENNReal.ofReal |φ' i τ|
        ≤ ∑ i ∈ S', ENNReal.ofReal δ * ∑' tl : Fin (j' + 1) → Link ℤ,
            dirDerivSup (r i) Aτ (Fin.cons e tl : Fin (j' + 2) → Link ℤ) :=
          Finset.sum_le_sum fun i hi => hφ'2 i (Finset.mem_filter.1 hi).2 τ
      _ = ENNReal.ofReal δ * ∑ i ∈ S', (if M2.DependsOnLink (r i) e ∧
            ∃ f, M2.DependsOnLink (r i) f ∧ (0 : ℝ) ≤ (ldist e f : ℝ) then ∑' tl : Fin (j' + 1) →
              Link ℤ, dirDerivSup (r i) Aτ (Fin.cons e tl : Fin (j' + 2) → Link ℤ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [if_pos ⟨(Finset.mem_filter.1 hi).2.1, e, (Finset.mem_filter.1 hi).2.1,
            Nat.cast_nonneg _⟩]
      _ ≤ ENNReal.ofReal δ * M2.everyFieldSumFam r Aτ e 0 (j' + 1) := by
          gcongr
          refine (ENNReal.sum_le_tsum _).trans (le_of_eq ?_)
          rw [tsum_ite_eq_subtype]
          rfl
      _ ≤ ENNReal.ofReal δ * ENNReal.ofReal (C * β ^ C) := by
          gcongr
          refine (hF.2 Aτ e 0 le_rfl (j' + 1) (by omega)).trans (le_of_eq ?_)
          simp
  calc ∑' i, T i ≤ ∑' i, ((if Pf i then sA A i + sA A' i else 0) + (if Pn i then T i else 0)) :=
        ENNReal.tsum_le_tsum hsplit
    _ = (∑' i, (if Pf i then sA A i + sA A' i else 0)) + ∑' i, (if Pn i then T i else 0) :=
        ENNReal.tsum_add
    _ ≤ _ := add_le_add hfar hnear

/-! ## The far tail -/

/-- `x^D ≤ (D/κ)^D e^{κx}` for `x ≥ 0`, `D ≥ 0`, `κ > 0`. -/
theorem rpow_le_exp_mul {x D κ : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D) (hκ : 0 < κ) :
    x ^ D ≤ (D / κ) ^ D * Real.exp (κ * x) := by
  rcases hD.eq_or_lt with rfl | hD
  · simp only [Real.rpow_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  · set y := κ * x / D with hydef
    have hy : 0 ≤ y := by positivity
    have hxy : x = D / κ * y := by rw [hydef]; field_simp
    have hyle : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    calc x ^ D = (D / κ) ^ D * y ^ D := by rw [hxy, Real.mul_rpow (by positivity) hy]
      _ ≤ (D / κ) ^ D * Real.exp y ^ D := by gcongr
      _ = (D / κ) ^ D * Real.exp (κ * x) := by
          rw [← Real.exp_mul, hydef]
          congr 2
          field_simp

/-- **The far tail** for a family with (e.everyfield): the sizes of the derivatives at `e, es` with the
weight `(1 + diam)^D`, over the tuples of diameter at least `ρ`. -/
theorem far_family {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (hF : M2.EveryFieldFam c C β r) (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β)
    (A : Field ℤ (Lie N)) (e : Link ℤ) {j' : ℕ} (hj : j' < 6) {D ρ : ℝ} (hD : 0 ≤ D) :
    ∑' es : Fin j' → Link ℤ, ∑' i,
        (if ρ ≤ (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ) then
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ)) ^ D) else 0) *
        dirDerivSup (r i) A (Fin.cons e es : Fin (j' + 1) → Link ℤ) ≤
      ENNReal.ofReal ((8 * D * (1 + Real.log β ^ 2) / c) ^ D * Real.exp c *
        (C * β ^ C * (1 + 2 * (1 + Real.log β ^ 2) / c)) *
        Real.exp (-(c * ρ) / (8 * (1 + Real.log β ^ 2)))) := by
  set L2 : ℝ := 1 + Real.log β ^ 2 with hL2
  have hL2p : 1 ≤ L2 := by have := sq_nonneg (Real.log β); linarith
  set κ : ℝ := c / (8 * L2) with hκdef
  have hκ : 0 < κ := by positivity
  have hκc : κ ≤ c / 8 := by
    rw [hκdef]; exact div_le_div_of_nonneg_left hc.le (by norm_num) (by linarith)
  set M : ℝ := (D / κ) ^ D * Real.exp κ * Real.exp (-(κ * ρ)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hpt : ∀ d : ℕ, (if ρ ≤ (d : ℝ) then ENNReal.ofReal ((1 + (d : ℝ)) ^ D) else 0) ≤
      ENNReal.ofReal M * ENNReal.ofReal (Real.exp (2 * κ * d)) := by
    intro d
    split_ifs with hρd
    · rw [← ENNReal.ofReal_mul hM0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := rpow_le_exp_mul (x := 1 + (d : ℝ)) (by positivity) hD hκ
      calc (1 + (d : ℝ)) ^ D ≤ (D / κ) ^ D * Real.exp (κ * (1 + d)) := h1
        _ ≤ M * Real.exp (2 * κ * d) := by
          rw [hM, mul_assoc, mul_assoc]
          gcongr
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith
    · exact zero_le
  calc _ ≤ ∑' es : Fin j' → Link ℤ, ∑' i, ENNReal.ofReal M * (ENNReal.ofReal
          (Real.exp ((2 * κ) * (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ))) *
          dirDerivSup (r i) A (Fin.cons e es : Fin (j' + 1) → Link ℤ)) := by
        refine ENNReal.tsum_le_tsum fun es => ENNReal.tsum_le_tsum fun i => ?_
        rw [← mul_assoc]
        gcongr
        exact hpt _
    _ = ENNReal.ofReal M * ∑' es : Fin j' → Link ℤ, ∑' i, ENNReal.ofReal
          (Real.exp ((2 * κ) * (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ))) *
          dirDerivSup (r i) A (Fin.cons e es : Fin (j' + 1) → Link ℤ) := by
        simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (C * β ^ C * Real.exp (2 * κ) * (1 + 2 * L2 / c)) := by
        gcongr
        refine lc_exp_bound hF hc hC hβ A e hj (by positivity) ?_
        rw [hκdef, ← hL2]; field_simp; norm_num
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hM0]
        refine ENNReal.ofReal_le_ofReal ?_
        have hDκ : D / κ = 8 * D * L2 / c := by rw [hκdef]; field_simp
        have hρκ : κ * ρ = c * ρ / (8 * L2) := by rw [hκdef]; field_simp
        have hexp : Real.exp κ * Real.exp (2 * κ) ≤ Real.exp c := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        rw [hM, hDκ, show -(c * ρ) / (8 * L2) = -(κ * ρ) by rw [hρκ]; ring]
        have hA : 0 ≤ (8 * D * L2 / c) ^ D := by positivity
        have hB : 0 ≤ C * β ^ C * (1 + 2 * L2 / c) := by positivity
        calc (8 * D * L2 / c) ^ D * Real.exp κ * Real.exp (-(κ * ρ)) *
              (C * β ^ C * Real.exp (2 * κ) * (1 + 2 * L2 / c))
            = (8 * D * L2 / c) ^ D * (Real.exp κ * Real.exp (2 * κ)) *
              (C * β ^ C * (1 + 2 * L2 / c)) * Real.exp (-(κ * ρ)) := by ring
          _ ≤ (8 * D * L2 / c) ^ D * Real.exp c * (C * β ^ C * (1 + 2 * L2 / c)) *
              Real.exp (-(κ * ρ)) := by gcongr

end YMFlow.M2.Proofs.Comparison
