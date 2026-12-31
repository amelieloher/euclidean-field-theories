module

public import YMFlow.Lib.OneStep.XU1

/-!
# Derivatives of a term of `ℤ⁴` read at a periodic field (09:23-25)

For `g` depending on the links of a finite set `Z`, the torus function `A ↦ g(per A)` has the torus slice
`t ↦ g(per A + Σ_{(i,f)} t_i [f ↦ e_i] X_i δ_f)` over the pairs `(i, f)`, `f ∈ Z`: a slice of `g` composed
with the linear map `t ↦ (t_i)_{(i,f)}`. So it is as smooth as the slices of `g`, and by multilinearity its
derivative in the directions `X_i` at the torus links `e_i` is the sum, over the choices of lifts `f_i ∈ Z`
of the `e_i`, of the derivatives of `g` at `per A`; written as a sum over all the lifts (the others give `0`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- The lifts of a torus link. -/
abbrev Lifts (L : ℕ+) (e : Link (Torus L)) : Type := {f : Link ℤ // projLink L f = e}

section

variable (Z : Finset (Link ℤ)) {k : ℕ} (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N)

open Classical in
/-- The direction of the pair `(i, f)`: `X_i` if `f` lies above `e_i`, else `0`. -/
def pDir (q : Fin k × Z) : Lie N := if projLink L q.2.1 = es q.1 then Xs q.1 else 0

/-- The enumeration of the pairs. -/
def pEnum : Fin (Fintype.card (Fin k × Z)) ≃ Fin k × Z := (Fintype.equivFin (Fin k × Z)).symm

/-- `t ↦ (t_i)_{(i,f)}`, in the enumeration. -/
def pM : (Fin k → ℝ) →L[ℝ] (Fin (Fintype.card (Fin k × Z)) → ℝ) :=
  ContinuousLinearMap.pi fun m => ContinuousLinearMap.proj (pEnum Z m).1

/-- The slice of `g` over the pairs. -/
def pG (g : Field ℤ (Lie N) → ℝ) (A : Field (Torus L) (Lie N))
    (w : Fin (Fintype.card (Fin k × Z)) → ℝ) : ℝ :=
  g (periodic L A + ∑ m, w m • atLink (pEnum Z m).2.1 (pDir Z es Xs (pEnum Z m)))

end

theorem periodic_add (A B : Field (Torus L) (Lie N)) :
    periodic L (A + B) = periodic L A + periodic L B := rfl

theorem sum_pairs_apply (Z : Finset (Link ℤ)) {k : ℕ} (es : Fin k → Link (Torus L))
    (Xs : Fin k → Lie N) (t : Fin k → ℝ) {f : Link ℤ} (hf : f ∈ Z) :
    (∑ m, pM Z (k := k) t m • atLink (pEnum Z m).2.1 (pDir Z es Xs (pEnum Z m))) f =
      (periodic L (∑ i, t i • atLink (es i) (Xs i))) f := by
  classical
  simp only [Finset.sum_apply, Pi.smul_apply, periodic, atLink, Pi.single_apply]
  have hM : ∀ m, pM Z t m = t (pEnum Z m).1 := fun m => rfl
  simp only [hM]
  rw [Equiv.sum_comp (pEnum Z) (fun q => t q.1 • if f = q.2.1 then pDir Z es Xs q else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (⟨f, hf⟩ : Z) fun z hz => by
    rw [if_neg fun h => hz (Subtype.ext h.symm), smul_zero]]
  simp only [if_true, pDir]

theorem torusSlice_eq (g : Field ℤ (Lie N) → ℝ) (Z : Finset (Link ℤ))
    (hdep : DependsOn g (Z : Set (Link ℤ))) (A : Field (Torus L) (Lie N)) {k : ℕ}
    (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N) :
    (fun t : Fin k → ℝ => g (periodic L (A + ∑ i, t i • atLink (es i) (Xs i)))) =
      pG Z es Xs g A ∘ pM Z := by
  funext t
  refine hdep _ _ fun f hf => ?_
  rw [periodic_add, Pi.add_apply, Pi.add_apply, sum_pairs_apply Z es Xs t hf]

theorem contDiff_torusSlice {n : ℕ} (g : Field ℤ (Lie N) → ℝ) (Z : Finset (Link ℤ))
    (hdep : DependsOn g (Z : Set (Link ℤ))) (hsm : SmoothSlices n g) (A : Field (Torus L) (Lie N))
    {k : ℕ} (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N) :
    ContDiff ℝ n (fun t : Fin k → ℝ => g (periodic L (A + ∑ i, t i • atLink (es i) (Xs i)))) := by
  rw [torusSlice_eq g Z hdep]
  exact (hsm _ _ _ _).comp (pM Z).contDiff

/-- The torus function `A ↦ g(per A)` is as smooth as `g` along the slices. -/
theorem smoothSlices_periodic {n : ℕ} (g : Field ℤ (Lie N) → ℝ) (Z : Finset (Link ℤ))
    (hdep : DependsOn g (Z : Set (Link ℤ))) (hsm : SmoothSlices n g) :
    SmoothSlices n (fun A : Field (Torus L) (Lie N) => g (periodic L A)) :=
  fun _ A es Xs => contDiff_torusSlice g Z hdep hsm A es Xs

end YMFlow.M2.Proofs.Remainder
