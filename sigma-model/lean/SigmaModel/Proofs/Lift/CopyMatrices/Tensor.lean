module

public import SigmaModel.Statements.Lift.Copy

/-!
# Degree one and degree two entry majorants

The two-factor expansion and the row and column budgets of L4162–L4164.
-/

@[expose] public section

namespace SigmaModel.LiftCopyProof

noncomputable section

/-- Row and column mass of a nonnegative finite kernel. -/
structure Mass {A B : Type} [Fintype A] [Fintype B] (K : A → B → ℝ) (r c : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  row : ∀ x, ∑ y, K x y ≤ r
  col : ∀ y, ∑ x, K x y ≤ c

namespace Mass

variable {A B : Type} [Fintype A] [Fintype B] {K D : A → B → ℝ} {r c s t : ℝ}

theorem kernelLe (h : Mass K r c) : KernelLe (fun _ _ => 0) 0 K r c := by
  constructor
  · intro x
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (h.nonneg _ _)] using h.row x
  · intro y
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (h.nonneg _ _)] using h.col y

theorem weaken (h : Mass K r c) (hr : r ≤ s) (hc : c ≤ t) : Mass K s t :=
  ⟨h.nonneg, fun x => (h.row x).trans hr, fun y => (h.col y).trans hc⟩

theorem add (h : Mass K r c) (h' : Mass D s t) :
    Mass (fun x y => K x y + D x y) (r+s) (c+t) where
  nonneg x y := add_nonneg (h.nonneg x y) (h'.nonneg x y)
  row x := by rw [Finset.sum_add_distrib]; exact add_le_add (h.row x) (h'.row x)
  col y := by rw [Finset.sum_add_distrib]; exact add_le_add (h.col y) (h'.col y)

theorem single (h : Mass K r c) : Mass (fun (x : Fin 1 → A) (y : Fin 1 → B) =>
    K (x 0) (y 0)) r c where
  nonneg x y := h.nonneg _ _
  row x := by
    rw [← (Equiv.funUnique (Fin 1) B).symm.sum_comp]
    exact h.row (x 0)
  col y := by
    rw [← (Equiv.funUnique (Fin 1) A).symm.sum_comp]
    exact h.col (y 0)

private theorem pair_sum {Y : Type} [Fintype Y] (f g : Y → ℝ) :
    (∑ y : Fin 2 → Y, f (y 0) * g (y 1)) = (∑ y, f y) * ∑ y, g y := by
  rw [← (finTwoArrowEquiv Y).symm.sum_comp]
  simp only [Fintype.sum_prod_type, finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Two independent labels give the product of the row and column masses. -/
theorem pair (h : Mass K r c) (h' : Mass D s t)
    (hr : 0 ≤ r) (hc : 0 ≤ c) :
    Mass (fun (x : Fin 2 → A) (y : Fin 2 → B) => K (x 0) (y 0) * D (x 1) (y 1))
      (r*s) (c*t) where
  nonneg x y := mul_nonneg (h.nonneg _ _) (h'.nonneg _ _)
  row x := by
    rw [pair_sum]
    exact mul_le_mul (h.row _) (h'.row _) (Finset.sum_nonneg fun y _ => h'.nonneg _ y) hr
  col y := by
    rw [pair_sum (fun x => K x (y 0)) (fun x => D x (y 1))]
    exact mul_le_mul (h.col _) (h'.col _) (Finset.sum_nonneg fun x _ => h'.nonneg x _) hc

end Mass

/-- Finite tensor powers in degrees one and two, with uniform entry majorants. -/
theorem degree_majorants {A B Ω : Type} [Fintype A] [Fintype B]
    (h : ℕ) (hh : h = 1 ∨ h = 2)
    (F T : Ω → A → B → ℝ) (K D : A → B → ℝ) {r s N : ℝ}
    (hr : 1 ≤ r) (hs : 0 ≤ s) (hN : 0 ≤ N)
    (hK : Mass K r (r*N)) (hD : Mass D s (s*N))
    (hF : ∀ ω x y, |F ω x y| ≤ K x y)
    (hT : ∀ ω x y, |T ω x y| ≤ K x y)
    (hE : ∀ ω x y, |F ω x y - T ω x y| ≤ D x y) :
    ∃ J E : (Fin h → A) → (Fin h → B) → ℝ,
      Mass J (r^2) (r^2*N^h) ∧ Mass E (2*r*s) (2*r*s*N^h) ∧
      ∀ ω x y, |liftDegreeKernel h (F ω) x y| ≤ J x y ∧
        |liftDegreeKernel h (F ω) x y - liftDegreeKernel h (T ω) x y| ≤ E x y := by
  rcases hh with rfl | rfl
  · refine ⟨_, _, hK.single.weaken (by nlinarith) (by
      rw [pow_one]; gcongr; nlinarith), hD.single.weaken (by nlinarith) (by
      rw [pow_one]; gcongr; nlinarith), ?_⟩
    intro ω x y
    simpa only [liftDegreeKernel, Fin.prod_univ_one] using
      And.intro (hF ω (x 0) (y 0)) (hE ω (x 0) (y 0))
  · let J (x : Fin 2 → A) (y : Fin 2 → B) := K (x 0) (y 0) * K (x 1) (y 1)
    let E (x : Fin 2 → A) (y : Fin 2 → B) :=
      D (x 0) (y 0) * K (x 1) (y 1) + K (x 0) (y 0) * D (x 1) (y 1)
    have hK' := hK.pair hK (by linarith) (by positivity)
    have hD' := (hD.pair hK hs (by positivity)).add
      (hK.pair hD (by linarith) (by positivity))
    refine ⟨J,E,?_,?_,?_⟩
    · convert hK' using 1 <;> ring
    · convert hD' using 1 <;> ring
    · intro ω x y
      simp only [liftDegreeKernel, Fin.prod_univ_two]
      constructor
      · rw [abs_mul]
        exact mul_le_mul (hF ω _ _) (hF ω _ _) (abs_nonneg _) (hK.nonneg _ _)
      · have he : F ω (x 0) (y 0) * F ω (x 1) (y 1) -
            T ω (x 0) (y 0) * T ω (x 1) (y 1) =
            (F ω (x 0) (y 0) - T ω (x 0) (y 0)) * F ω (x 1) (y 1) +
              T ω (x 0) (y 0) * (F ω (x 1) (y 1) - T ω (x 1) (y 1)) := by ring
        rw [he]
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul (hE ω _ _) (hF ω _ _) (abs_nonneg _) (hD.nonneg _ _))
          (mul_le_mul (hT ω _ _) (hE ω _ _) (abs_nonneg _) (hK.nonneg _ _))

end
end SigmaModel.LiftCopyProof
