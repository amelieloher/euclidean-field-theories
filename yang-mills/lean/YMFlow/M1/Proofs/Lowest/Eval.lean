module

public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The coefficients of `derivForm` and the value on finitely supported fields (helper)

`derivForm F X l es` is `D^l f(0)` composed with the insertions at the links `es` (zero outside `X`).
Here: `derivForm F X l = 0` gives `D^l f(0) = 0`, and the value `evalFin` of the form on finitely
supported fields is `D^l f(0)` on the restrictions of the fields to `X`.
-/

public section

namespace YMFlow.M1.Lowest

variable {N : ℕ}

theorem derivForm_apply_of_mem (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) {l : ℕ}
    (es : Fin l → Link ℤ) (h : ∀ i, es i ∈ X) (Y : Fin l → Lie N) :
    derivForm G X l es Y =
      derivX G X 1 l (fun i => Pi.single (⟨es i, h i⟩ : X) (Y i)) := by
  simp [derivForm, h]

theorem derivForm_apply_of_not_mem (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) {l : ℕ}
    (es : Fin l → Link ℤ) (h : ¬ ∀ i, es i ∈ X) : derivForm G X l es = 0 := by
  simp [derivForm, h]

theorem derivX_eq_zero_of_derivForm (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) {l : ℕ}
    (h : derivForm G X l = 0) : derivX G X 1 l = 0 := by
  classical
  ext v
  have hv : v = fun i => ∑ e : X, Pi.single e (v i e) := by
    funext i; exact (Finset.univ_sum_single (v i)).symm
  rw [hv, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  have := derivForm_apply_of_mem G X (fun i => (r i : Link ℤ)) (fun i => (r i).2) (fun i => v i (r i))
  have h0 : derivForm G X l (fun i => (r i : Link ℤ)) = 0 := by rw [h]; rfl
  rw [h0] at this
  simpa using this.symm

/-- The value of `derivForm` on finitely supported fields is `D^l f(0)` on their restrictions to `X`. -/
theorem evalFin_derivForm (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) {l : ℕ}
    (A : Fin l → (Link ℤ →₀ Lie N)) :
    (derivForm G X l).evalFin A = derivX G X 1 l (fun i (e : X) => A i e) := by
  classical
  set H : (Fin l → Link ℤ) → ℝ := fun es => derivForm G X l es (fun i => A i (es i)) with hH
  have hsum : (derivForm G X l).evalFin A = ∑ es ∈ Fintype.piFinset (fun i => (A i).support), H es :=
    rfl
  -- both sums are the sum over `I`
  set I : Finset (Fin l → Link ℤ) := Fintype.piFinset (fun i => (A i).support ∩ X) with hI
  have h1 : ∑ es ∈ Fintype.piFinset (fun i => (A i).support), H es = ∑ es ∈ I, H es := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro es hes
      simp only [hI, Fintype.mem_piFinset, Finset.mem_inter] at hes ⊢
      exact fun i => (hes i).1
    · intro es hes hnot
      simp only [hI, Fintype.mem_piFinset, Finset.mem_inter, not_forall] at hes hnot
      obtain ⟨i, hi⟩ := hnot
      have hiX : es i ∉ X := fun hX => hi ⟨hes i, hX⟩
      have : ¬ ∀ j, es j ∈ X := fun hall => hiX (hall i)
      simp [hH, derivForm_apply_of_not_mem G X es this]
  have h2 : ∑ es ∈ Fintype.piFinset (fun _ : Fin l => X), H es = ∑ es ∈ I, H es := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro es hes
      simp only [hI, Fintype.mem_piFinset, Finset.mem_inter] at hes ⊢
      exact fun i => (hes i).2
    · intro es hes hnot
      simp only [hI, Fintype.mem_piFinset, Finset.mem_inter, not_forall] at hes hnot
      obtain ⟨i, hi⟩ := hnot
      have hiA : A i (es i) = 0 := by
        by_contra hne
        exact hi ⟨Finsupp.mem_support_iff.2 hne, hes i⟩
      simp only [hH]
      exact (derivForm G X l es).map_coord_zero i hiA
  -- the sum over `X`-valued tuples
  have h3 : ∑ es ∈ Fintype.piFinset (fun _ : Fin l => X), H es =
      ∑ r : Fin l → X, H (fun i => (r i : Link ℤ)) := by
    have himg : (Finset.univ : Finset (Fin l → X)).image (fun r i => (r i : Link ℤ)) =
        Fintype.piFinset (fun _ : Fin l => X) := by
      ext es
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨r, rfl⟩ i; exact (r i).2
      · intro h; exact ⟨fun i => ⟨es i, h i⟩, rfl⟩
    rw [← himg, Finset.sum_image]
    intro r _ r' _ hr
    funext i
    exact Subtype.ext (congrFun hr i)
  have h4 : derivX G X 1 l (fun i (e : X) => A i e) = ∑ r : Fin l → X, H (fun i => (r i : Link ℤ)) := by
    have hv : (fun i (e : X) => A i e) = fun i => ∑ e : X, Pi.single e (A i e) := by
      funext i; exact (Finset.univ_sum_single _).symm
    rw [hv, ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hH]
    rw [derivForm_apply_of_mem G X (fun i => (r i : Link ℤ)) (fun i => (r i).2)]
  rw [hsum, h1, ← h2, h3, h4]

end YMFlow.M1.Lowest
