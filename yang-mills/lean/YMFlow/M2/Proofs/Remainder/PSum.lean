module

public import YMFlow.M2.Proofs.Remainder.PReindex
public import YMFlow.M2.Statements.Contraction
import YMFlow.Lib.Taylor.Taylor12

/-!
# Derivatives in general directions, of sums, and the joint summability over the lifts

`dirDeriv` is multilinear in the directions, so a derivative in any directions is bounded by the sup over
unit directions times `Π (‖X_i‖ + 1)`; a term which does not depend on the first link has derivative `0`.
So (e.everyfield) at `R = 0` bounds the sum over the terms and the tuples of lifts of the absolute values
of the derivatives (09:23-25).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ}

/-- The diagonal scaling `t ↦ (c_i t_i)`. -/
def diagL {k : ℕ} (c : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun i => c i • ContinuousLinearMap.proj i

section

variable {R : Type} [CommRing R] [DecidableEq R]

omit [CommRing R] in
theorem dirDeriv_smul_dirs {n k : ℕ} (F : Field R (Lie N) → ℝ) (hF : SmoothSlices n F)
    (hk : k ≤ n) (A : Field R (Lie N)) (es : Fin k → Link R) (Ys : Fin k → Lie N) (c : Fin k → ℝ) :
    dirDeriv F A es (fun i => c i • Ys i) = (∏ i, c i) * dirDeriv F A es Ys := by
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hk
  unfold dirDeriv
  have h : (fun t : Fin k → ℝ => F (A + ∑ i, t i • atLink (es i) (c i • Ys i))) =
      (fun t => F (A + ∑ i, t i • atLink (es i) (Ys i))) ∘ diagL c := by
    funext t
    simp only [Function.comp_apply, diagL, ContinuousLinearMap.pi_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [atLink, ← Pi.single_smul', smul_smul, mul_comm]
  rw [h, (diagL c).iteratedFDeriv_comp_right (hF _ _ _ _) 0 hk',
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  have h2 : (fun i => diagL c (Pi.single i 1 : Fin k → ℝ)) = fun i => c i • Pi.single i 1 := by
    funext i l
    simp only [diagL, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hl
    · subst hl; rfl
    · simp
  rw [h2, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

omit [CommRing R] in
theorem ofReal_abs_dirDeriv_le {n k : ℕ} (F : Field R (Lie N) → ℝ) (hF : SmoothSlices n F)
    (hk : k ≤ n) (A : Field R (Lie N)) (es : Fin k → Link R) (Xs : Fin k → Lie N) :
    ENNReal.ofReal |dirDeriv F A es Xs| ≤
      ENNReal.ofReal (∏ i, (‖Xs i‖ + 1)) * dirDerivSup F A es := by
  set c : Fin k → ℝ := fun i => ‖Xs i‖ + 1
  have hc : ∀ i, 0 < c i := fun i => by positivity
  set Ys : Fin k → Lie N := fun i => (c i)⁻¹ • Xs i
  have hX : Xs = fun i => c i • Ys i := by
    funext i
    simp only [Ys, smul_inv_smul₀ (hc i).ne']
  have hY : ∀ i, ‖Ys i‖ ≤ 1 := fun i => by
    simp only [Ys, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hc i)]
    rw [inv_mul_le_iff₀ (hc i)]
    simp [c]
  rw [hX, dirDeriv_smul_dirs F hF hk, abs_mul,
    abs_of_pos (Finset.prod_pos fun i _ => hc i), ENNReal.ofReal_mul (Finset.prod_nonneg
      fun i _ => (hc i).le)]
  refine mul_le_mul' le_rfl ?_
  rw [← Real.enorm_eq_ofReal_abs, enorm_eq_nnnorm]
  exact le_iSup₂ (f := fun (Xs : Fin k → Lie N) (_ : ∀ i, ‖Xs i‖ ≤ 1) =>
    (‖dirDeriv F A es Xs‖₊ : ℝ≥0∞)) Ys hY

omit [CommRing R] in
theorem dirDeriv_add {n k : ℕ} {f g : Field R (Lie N) → ℝ} (hf : SmoothSlices n f)
    (hg : SmoothSlices n g) (hk : k ≤ n) (A : Field R (Lie N)) (es : Fin k → Link R)
    (Xs : Fin k → Lie N) :
    dirDeriv (fun B => f B + g B) A es Xs = dirDeriv f A es Xs + dirDeriv g A es Xs := by
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hk
  unfold dirDeriv
  rw [show (fun t : Fin k → ℝ => f (A + ∑ i, t i • atLink (es i) (Xs i)) +
      g (A + ∑ i, t i • atLink (es i) (Xs i))) = (fun t => f (A + ∑ i, t i • atLink (es i) (Xs i))) +
      (fun t => g (A + ∑ i, t i • atLink (es i) (Xs i))) from rfl,
    iteratedFDeriv_add_apply ((hf _ _ _ _).of_le hk').contDiffAt
      ((hg _ _ _ _).of_le hk').contDiffAt]
  rfl

omit [CommRing R] in
theorem dirDeriv_neg {k : ℕ} (f : Field R (Lie N) → ℝ) (A : Field R (Lie N)) (es : Fin k → Link R)
    (Xs : Fin k → Lie N) :
    dirDeriv (fun B => -f B) A es Xs = -dirDeriv f A es Xs := by
  unfold dirDeriv
  rw [show (fun t : Fin k → ℝ => -f (A + ∑ i, t i • atLink (es i) (Xs i))) =
      -(fun t => f (A + ∑ i, t i • atLink (es i) (Xs i))) from rfl, iteratedFDeriv_neg_apply]
  rfl

omit [CommRing R] in
theorem dirDeriv_sum {ι : Type} (u : Finset ι) {n k : ℕ} {f : ι → Field R (Lie N) → ℝ}
    (hf : ∀ i, SmoothSlices n (f i)) (hk : k ≤ n) (A : Field R (Lie N)) (es : Fin k → Link R)
    (Xs : Fin k → Lie N) :
    dirDeriv (fun B => ∑ i ∈ u, f i B) A es Xs = ∑ i ∈ u, dirDeriv (f i) A es Xs := by
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hk
  unfold dirDeriv
  rw [iteratedFDeriv_sum fun i _ => (hf i _ _ _ _).of_le hk']
  simp

omit [CommRing R] in
theorem smoothSlices_add {n : ℕ} {f g : Field R (Lie N) → ℝ} (hf : SmoothSlices n f)
    (hg : SmoothSlices n g) : SmoothSlices n fun B => f B + g B :=
  fun k A es Xs => (hf k A es Xs).add (hg k A es Xs)

omit [CommRing R] in
theorem smoothSlices_neg {n : ℕ} {f : Field R (Lie N) → ℝ} (hf : SmoothSlices n f) :
    SmoothSlices n fun B => -f B :=
  fun k A es Xs => (hf k A es Xs).neg

omit [CommRing R] in
theorem smoothSlices_sum {ι : Type} (u : Finset ι) {n : ℕ} {f : ι → Field R (Lie N) → ℝ}
    (hf : ∀ i, SmoothSlices n (f i)) : SmoothSlices n fun B => ∑ i ∈ u, f i B :=
  fun k A es Xs => ContDiff.sum fun i _ => hf i k A es Xs

end

/-- A term which does not depend on the first link has derivative `0`. -/
theorem dirDeriv_cons_eq_zero {n j : ℕ} (F : Field ℤ (Lie N) → ℝ) (hF : SmoothSlices n F)
    (hj : j + 1 ≤ n) (e : Link ℤ) (hd : ¬M2.DependsOnLink F e) (B : Field ℤ (Lie N))
    (es : Fin j → Link ℤ) (Xs : Fin (j + 1) → Lie N) :
    dirDeriv F B (Fin.cons e es) Xs = 0 := by
  refine Lib.Taylor.iteratedFDeriv_units_eq_zero _ 0 (fun t => ?_)
    ((hF _ B _ Xs).contDiffAt.of_le (by exact_mod_cast hj))
  by_contra hne
  refine hd ⟨_, _, fun f hf => ?_, hne⟩
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = 0
  · subst h
    simp [atLink, hf]
  · rw [Function.update_of_ne h]

/-- **Joint summability over the terms and the lifts**, from (e.everyfield) at `R = 0`. -/
theorem summable_joint {ι : Type} (r : ι → Field ℤ (Lie N) → ℝ) (hsm : ∀ i, SmoothSlices 6 (r i))
    (B : Field ℤ (Lie N)) (e : Link ℤ) {j' : ℕ} (hj : j' < 6)
    (hfin : M2.everyFieldSumFam r B e 0 j' ≠ ⊤) {L : ℕ+} (es : Fin j' → Link (Torus L))
    (Xs : Fin (j' + 1) → Lie N) :
    Summable fun p : ι × (∀ i, Lifts L (es i)) =>
      |dirDeriv (r p.1) B (Fin.cons e (fun i => (p.2 i).1)) Xs| := by
  classical
  set M := ENNReal.ofReal (∏ i, (‖Xs i‖ + 1))
  set S : ι → ℝ≥0∞ := fun i =>
    ∑' es' : Fin j' → Link ℤ, dirDerivSup (r i) B (Fin.cons e es' : Fin (j' + 1) → Link ℤ)
  set g : ι × (∀ i, Lifts L (es i)) → ℝ≥0∞ := fun p =>
    if M2.DependsOnLink (r p.1) e then
      dirDerivSup (r p.1) B (Fin.cons e (fun i => (p.2 i).1) : Fin (j' + 1) → Link ℤ) else 0
  have h1 : ∀ p, ENNReal.ofReal |dirDeriv (r p.1) B (Fin.cons e (fun i => (p.2 i).1)) Xs| ≤
      M * g p := by
    intro p
    by_cases hd : M2.DependsOnLink (r p.1) e
    · simp only [g, if_pos hd]
      exact ofReal_abs_dirDeriv_le _ (hsm p.1) (by omega) B _ Xs
    · rw [dirDeriv_cons_eq_zero _ (hsm p.1) (by omega) e hd]
      simp
  have hinj : Function.Injective fun fs : (∀ i, Lifts L (es i)) => fun i => (fs i).1 := by
    intro fs fs' h
    funext i
    exact Subtype.ext (congrFun h i)
  have h2 : ∀ i, ∑' fs : (∀ i, Lifts L (es i)), g (i, fs) ≤
      (if M2.DependsOnLink (r i) e then S i else 0) := by
    intro i
    by_cases hd : M2.DependsOnLink (r i) e
    · simp only [g, if_pos hd]
      exact ENNReal.tsum_comp_le_tsum_of_injective hinj
        (fun es' : Fin j' → Link ℤ => dirDerivSup (r i) B (Fin.cons e es' : Fin (j' + 1) → Link ℤ))
    · simp [g, hd]
  have h3 : ∀ i, (if M2.DependsOnLink (r i) e then S i else 0) =
      Set.indicator {i | M2.DependsOnLink (r i) e ∧
        ∃ f, M2.DependsOnLink (r i) f ∧ (0 : ℝ) ≤ (ldist e f : ℝ)} S i := by
    intro i
    by_cases hd : M2.DependsOnLink (r i) e
    · rw [if_pos hd, Set.indicator_of_mem]
      exact ⟨hd, e, hd, Nat.cast_nonneg _⟩
    · rw [if_neg hd, Set.indicator_of_notMem]
      exact fun h => hd h.1
  have h4 : ∑' p, g p ≤ M2.everyFieldSumFam r B e 0 j' := by
    rw [ENNReal.tsum_prod']
    refine (ENNReal.tsum_le_tsum h2).trans (le_of_eq ?_)
    simp only [h3]
    unfold M2.everyFieldSumFam
    exact (tsum_subtype _ S).symm
  have h5 : ∑' p : ι × (∀ i, Lifts L (es i)), ENNReal.ofReal |dirDeriv (r p.1) B (Fin.cons e (fun i => (p.2 i).1)) Xs| ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ ((ENNReal.tsum_le_tsum h1).trans
      (le_of_eq ENNReal.tsum_mul_left))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hfin h4)
  have := ENNReal.summable_toReal h5
  simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using this

end YMFlow.M2.Proofs.Remainder
