import YM.Gauge.Casimir
import Mathlib.Analysis.Calculus.MeanValue

/-!
The defining matrix representation of SU(n+2) as a native Wilson gauge
group. We identify its infinitesimal generators directly from the
determinant, for every n including zero.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS.SU

open Matrix NormedSpace Filter Function Finset
open scoped Topology Matrix.Norms.Frobenius InnerProductSpace

abbrev Idx (n : ℕ) := Fin (n+2)
abbrev Mat (n : ℕ) := Matrix (Idx n) (Idx n) ℂ

def group (n : ℕ) : Gauge where
  n := n+1
  imageGroup :=
    { carrier := {u | u.val.det = 1}
      one_mem' := det_one
      mul_mem' := by
        intro u v hu hv
        change (u.val*v.val).det = 1
        rw [det_mul, hu, hv, one_mul]
      inv_mem' := by
        intro u hu
        change (star u.val).det = 1
        rw [star_eq_conjTranspose, det_conjTranspose, hu, star_one] }
  closed_imageGroup := isClosed_eq
    (show Continuous fun u : GaugeU (n+1) => u.val.det by fun_prop) continuous_const

variable {n : ℕ}

private lemma moved_twice {α : Type} (σ : Equiv.Perm α) (h : σ ≠ 1) (i : α) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! fix
  apply h
  ext j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hn
    exact hn (σ.injective (fix _ hn))
  exact fix j hj

private lemma det_tangent {f : ℝ → Mat n} {X : Mat n} (hf : HasDerivAt f X 0)
    (h0 : f 0 = 1) : HasDerivAt (fun t => (f t).det) X.trace 0 := by
  let term (σ : Equiv.Perm (Idx n)) (t : ℝ) :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, f t (σ i) i
  have der (i j : Idx n) : HasDerivAt (fun t => f t i j) (X i j) 0 :=
    (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt _ hf
  have summand (σ : Equiv.Perm (Idx n)) :
      HasDerivAt (term σ) (if σ = 1 then X.trace else 0) 0 := by
    have mul := HasDerivAt.fun_finsetProd (u:=univ) (f:=fun i t => f t (σ i) i)
      (f':=fun i => X (σ i) i) (fun i _ => der (σ i) i)
    have h := mul.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
    unfold term
    by_cases id : σ = 1
    · subst σ
      simpa [h0, Matrix.trace, Matrix.one_apply] using h
    · have off (i : Idx n) : (∏ j ∈ univ.erase i, f 0 (σ j) j) = 0 := by
        obtain ⟨j,hj,hσ⟩ := moved_twice σ id i
        exact prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) (by simp [h0, one_apply, hσ])
      simpa [id, off] using h
  have total := HasDerivAt.fun_sum (u:=univ) (fun σ _ => summand σ)
  simp only [sum_ite_eq', mem_univ, if_true] at total
  refine total.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact Matrix.det_apply' (f t)

private lemma derivative (X : Mat n) :
    HasDerivAt (fun t : ℝ => (exp (t • X)).det) X.trace 0 :=
  det_tangent (f:=fun t : ℝ => exp (t • X))
    (by simpa using! hasDerivAt_exp_smul_const X (0:ℝ)) (by simp)

private lemma constant_det (X : Mat n) (hx : X.trace = 0) (t : ℝ) :
    (exp (t • X)).det = 1 := by
  let f (z : ℝ) := (exp (z • X)).det
  have atZero : HasDerivAt f (0:ℂ) 0 := by rw [← hx]; exact derivative X
  have all (r : ℝ) : HasDerivAt f 0 r := by
    have shift : HasDerivAt (fun x : ℝ => x-r) 1 r := (hasDerivAt_id' r).sub_const r
    have along : HasDerivAt f 0 (r-r) := by simpa using atZero
    have g := (along.scomp (h:=fun x : ℝ => x-r) r shift).const_mul (f r)
    rw [smul_zero, mul_zero] at g
    apply g.congr_of_eventuallyEq
    filter_upwards with x
    change (exp (x • X)).det = (exp (r • X)).det * (exp ((x-r) • X)).det
    rw [← Matrix.det_mul]
    apply congrArg (fun A : Mat n => A.det)
    calc
      _ = exp (r • X + (x-r) • X) := by rw [← add_smul, add_sub_cancel]
      _ = _ := exp_add_of_commute (((Commute.refl X).smul_left r).smul_right (x-r))
  have eq := is_const_of_deriv_eq_zero (f:=f) (fun x => (all x).differentiableAt)
    (fun x => (all x).deriv) t 0
  simpa [f] using eq

theorem mem {X : Mat n} :
    X ∈ (group n).lie ↔ star X = -X ∧ X.trace = 0 := by
  constructor
  · intro h
    refine ⟨(group n).generates_skew h, ?_⟩
    have hd : (fun t : ℝ => (exp (t • X)).det) = fun _ => 1 := by
      funext t
      obtain ⟨u,hu⟩ := (show (group n).Generates X from h) t
      exact (congrArg (fun A : Mat n => A.det) hu.symm).trans u.property
    have h' := derivative X
    rw [hd] at h'
    exact h'.unique (hasDerivAt_const _ _)
  · rintro ⟨hs,ht⟩
    intro t
    have hu : exp (t • X) ∈ unitary (Mat n) := by
      apply exp_mem_unitary_of_mem_skewAdjoint
      change star (t • X) = -(t • X)
      rw [star_smul, star_trivial, hs, smul_neg]
    exact ⟨⟨⟨exp (t • X),hu⟩,constant_det X ht t⟩,rfl⟩

#print axioms mem

end YM.HS.SU
