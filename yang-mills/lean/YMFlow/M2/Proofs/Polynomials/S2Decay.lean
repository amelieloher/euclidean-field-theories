module

public import YMFlow.M2.Proofs.Polynomials.RGlob
public import YMFlow.Lib.LatticeSym.LatticeSym03

/-!
# Polynomials, helper (Step 2): decay of the derivatives of `𝓡` on the torus

A derivative of `𝓡` at links `e_1, …, e_{j}` of the torus is the sum over the lifts of `e_2, …, e_j` and over the
terms of `𝓡` on `ℤ⁴` (x.remainder, `Periodisation`). A term contributes only if it depends on the lift `e` of
`e_1` and on every lift `f_k` of `e_k` (a derivative in a link on which a function does not depend vanishes), and
`|e - f_k| ≥ |e_1 - e_k|` on the torus. So the sum is at most the sum (e.everyfield) with `R = |e_1 - e_k|`, at
most `Cβ^C exp(-c|e_1-e_k|/(1+(log β)²))`. Also: the first three derivatives of `𝓡` are bounded on the torus.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **A derivative in a link on which the function does not depend vanishes** (any slot). -/
theorem dirDeriv_eq_zero_of_slot {n : ℕ} {G : Field ℤ (Lie N) → ℝ} (A : Field ℤ (Lie N))
    (es : Fin n → Link ℤ) (Xs : Fin n → Lie N)
    (hs : ContDiff ℝ n (fun t : Fin n → ℝ => G (A + ∑ i, t i • atLink (es i) (Xs i))))
    (k : Fin n) (hG : ¬ M2.DependsOnLink G (es k)) : dirDeriv G A es Xs = 0 := by
  set φ := fun t : Fin n → ℝ => G (A + ∑ i, t i • atLink (es i) (Xs i))
  set P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i => if i = k then 0 else ContinuousLinearMap.proj i
  have hP : ∀ t, P t = Function.update t k 0 := fun t => by
    funext i
    by_cases hi : i = k
    · subst hi; simp [P]
    · simp [P, hi]
  have hφ : φ = φ ∘ P := by
    funext t
    simp only [Function.comp, hP]
    by_contra hne
    refine hG ⟨_, _, fun e' he' => ?_, hne⟩
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = k
    · subst hi
      simp [atLink, he']
    · rw [Function.update_of_ne hi]
  unfold dirDeriv
  change iteratedFDeriv ℝ n φ 0 _ = 0
  rw [hφ, ContinuousLinearMap.iteratedFDeriv_comp_right _ hs 0 le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ContinuousMultilinearMap.map_coord_zero _ k ?_
  rw [hP]
  funext i
  by_cases hi : i = k
  · subst hi; simp
  · simp [Function.update_of_ne hi, Ne.symm hi]

/-- The sum over the lifts is at most the sum of (e.everyfield) with `R` the torus distance of `e` and `e_k`. -/
theorem tsum_lifts_le_far {ι : Type} (r : ι → Field ℤ (Lie N) → ℝ) (hr : ∀ i, SmoothSlices 6 (r i))
    (A : Field ℤ (Lie N)) (e : Link ℤ) {L : ℕ+} {j' : ℕ} (hj : j' < 6)
    (es : Fin j' → Link (Torus L)) (Xs : Fin (j' + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) (k : Fin j') :
    ∑' (fs : (i : Fin j') → {f : Link ℤ // projLink L f = es i}) (t : ι),
      ENNReal.ofReal |dirDeriv (r t) A (Fin.cons e (fun i => (fs i).1)) Xs| ≤
        everyFieldSumFam r A e (ldist (projLink L e) (es k) : ℝ) j' := by
  rw [ENNReal.tsum_comm]
  unfold everyFieldSumFam
  set R : ℝ := (ldist (projLink L e) (es k) : ℝ)
  set P : ι → Prop := fun i => DependsOnLink (r i) e ∧ ∃ f, DependsOnLink (r i) f ∧ R ≤ (ldist e f : ℝ)
  set g : ι → ℝ≥0∞ := fun i => ∑' es' : Fin j' → Link ℤ,
    dirDerivSup (r i) A (Fin.cons e es' : Fin (j' + 1) → Link ℤ)
  refine le_of_le_of_eq (b := ∑' t, {i | P i}.indicator g t) (ENNReal.tsum_le_tsum fun t => ?_)
    (tsum_subtype {i | P i} g).symm
  have hsm : ∀ fs : (i : Fin j') → {f : Link ℤ // projLink L f = es i},
      ContDiff ℝ (j' + 1) (fun t' : Fin (j' + 1) → ℝ => r t (A + ∑ i, t' i •
        atLink ((Fin.cons e (fun i => (fs i).1) : Fin (j' + 1) → Link ℤ) i) (Xs i))) := fun fs =>
    (hr t (j' + 1) A _ Xs).of_le (by exact_mod_cast (by omega : j' + 1 ≤ 6))
  by_cases hP : t ∈ {i | P i}
  · rw [Set.indicator_of_mem hP]
    have hinj : Function.Injective
        (fun fs : (i : Fin j') → {f : Link ℤ // projLink L f = es i} => fun i => (fs i).1) :=
      fun a b h => funext fun i => Subtype.ext (congrFun h i)
    refine (ENNReal.tsum_le_tsum fun fs => ofReal_abs_dirDeriv_le (r t) A _ Xs hX).trans ?_
    exact ENNReal.tsum_comp_le_tsum_of_injective hinj
      (fun es' : Fin j' → Link ℤ => dirDerivSup (r t) A (Fin.cons e es' : Fin (j' + 1) → Link ℤ))
  · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun fs => ?_) bot_le
    by_cases hdep : DependsOnLink (r t) e
    · have hfk : ¬ DependsOnLink (r t) (fs k).1 := by
        intro hd
        refine hP ⟨hdep, (fs k).1, hd, ?_⟩
        have key : ∀ f : Link ℤ, projLink L f = es k → ldist (projLink L e) (es k) ≤ ldist e f :=
          fun f hf => by
            rw [← hf]
            exact YMFlow.Lib.LatticeSym.pdist_proj_le L e.1 f.1
        have h1 := key (fs k).1 (fs k).2
        simp only [R]
        exact_mod_cast h1
      rw [dirDeriv_eq_zero_of_slot A _ Xs (hsm fs) k.succ (by simpa using hfk)]
      simp
    · rw [dirDeriv_eq_zero_of_slot A _ Xs (hsm fs) 0 (by simpa using hdep)]
      simp

/-- **Decay of a derivative of `𝓡` in the distance of the first link and another one.** -/
theorem abs_dirDeriv_remainderR_decay (hR : M2.Remainder.Stmt N ε K) {q : ℕ} {c' : ℝ} {Cj' : ℕ → ℝ}
    {c C : ℝ} (F : Flow K) (m : ℕ) (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj')
    (hEF : EveryFieldFam c C (F.βs m) (F.remTerm m hm q W))
    (A : Field (Torus (F.side m)) (Lie N)) {j' : ℕ} (hj : j' < 6)
    (es : Fin (j' + 1) → Link (Torus (F.side m))) (Xs : Fin (j' + 1) → Lie N)
    (hX : ∀ i, ‖Xs i‖ ≤ 1) (k : Fin j') :
    |dirDeriv (remainderR F m hm W) A es Xs| ≤
      max (C * F.βs m ^ C * Real.exp (-(c * (ldist (es 0) (es k.succ) : ℝ)) / (1 + Real.log (F.βs m) ^ 2))) 0 := by
  set e := liftLink (es 0)
  have hes : es = Fin.cons (projLink (F.side m) e) (Fin.tail es) := by
    rw [projLink_liftLink, Fin.cons_self_tail]
  have h := ((hR.2.2.2.2.2.2.2 q c' Cj' F m hm W A).2 j' hj e (Fin.tail es) Xs)
  dsimp only at h
  obtain ⟨hs1, hs2, heq⟩ := h
  have hR' : (ldist (es 0) (es k.succ) : ℝ) = (ldist (projLink (F.side m) e) (Fin.tail es k) : ℝ) := by
    simp [e, projLink_liftLink, Fin.tail]
  rw [hR']
  rw [hes, heq]
  refine (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 ?_
  have hn : ∀ {α : Type} (f : α → ℝ), Summable (fun a => |f a|) →
      ENNReal.ofReal |∑' a, f a| ≤ ∑' a, ENNReal.ofReal |f a| := fun f hf => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hf]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs])
  refine (hn _ hs2).trans ?_
  refine (ENNReal.tsum_le_tsum fun fs => hn _ (hs1 fs)).trans ?_
  refine (tsum_lifts_le_far _ hEF.1 _ e hj (Fin.tail es) Xs hX k).trans ?_
  refine (hEF.2 _ e _ (Nat.cast_nonneg _) j' hj).trans (ENNReal.ofReal_le_ofReal ?_)
  exact le_max_left _ _

/-- **The first `j' + 1 ≤ 6` derivatives of `𝓡` are bounded on the torus.** -/
theorem exists_norm_iteratedFDeriv_remainderR_le6 (hR : M2.Remainder.Stmt N ε K) {q : ℕ} {c' : ℝ}
    {Cj' : ℕ → ℝ} (F : Flow K) (m : ℕ) (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj') :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ A, ∀ j' < 6, ‖iteratedFDeriv ℝ (j' + 1) (remainderR F m hm W) A‖ ≤ M := by
  obtain ⟨c, C, -, -, hC⟩ := hR.2.2.2.2.2.2.1 q c' Cj'
  set B := max (C * F.βs m ^ C) 0
  set k : ℝ := (Fintype.card (Link (Torus (F.side m)) × LieIdx N) : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hRc : ContDiff ℝ 6 (remainderR F m hm W) :=
    YMFlow.Lib.Taylor.contDiff_of_smoothSlices (hR.2.2.2.2.2.2.2 q c' Cj' F m hm W 0).1
  refine ⟨∑ i ∈ Finset.range 7, k ^ i * B, Finset.sum_nonneg fun _ _ => by positivity, fun A j' hj => ?_⟩
  have h := norm_iteratedFDeriv_le (j := j' + 1) (hRc.of_le (by exact_mod_cast (by omega : j' + 1 ≤ 6))) A
    (le_max_right _ _) fun es as => abs_dirDeriv_remainderR_le hR F m hm W (hC F m hm W) A (by omega) es _
      fun i => ((lieBasis N).orthonormal.1 (as i)).le
  refine h.trans ?_
  exact Finset.single_le_sum (f := fun i => k ^ i * B) (fun _ _ => by positivity)
    (Finset.mem_range.2 (by omega))

end YMFlow.M2.Proofs.Polynomials
