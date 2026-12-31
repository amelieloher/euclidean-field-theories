module

public import SigmaModel.Statements.Lift.Moments

/-! Centering two coefficient factors of a tensor with vanishing marginal sums,
L4117–L4122. -/

public section

namespace SigmaModel.LiftMomentDerivativeAux

open Classical
noncomputable section

variable {G : Type} [Fintype G]

/-- The contraction of a matrix with zero row and column sums, written as squared differences. -/
theorem centered_one (M : G → G → ℝ) (a : G → ℝ)
    (hrow : ∀ y, ∑ z, M y z = 0) (hcol : ∀ z, ∑ y, M y z = 0) :
    (∑ y, ∑ z, (a y * a z) * M y z) =
      ∑ y, ∑ z, (-1 / 2 : ℝ) * M y z * (a z - a y) * (a z - a y) := by
  have h1 : (∑ y, ∑ z, M y z * a y ^ 2) = 0 := by
    simp_rw [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]
  have h2 : (∑ y, ∑ z, M y z * a z ^ 2) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
  have he (y z : G) : (-1 / 2 : ℝ) * M y z * (a z - a y) * (a z - a y) =
      (a y * a z) * M y z - (1 / 2 : ℝ) * (M y z * a y ^ 2 + M y z * a z ^ 2) := by
    ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [h1, h2]
  ring

/-- Recentering the first two derivative slots of an ordered tensor. -/
theorem centered_many (h : ℕ) (M : G → (Fin (h + 2) → G) → ℝ) (a : G → ℝ)
    (hc : ∀ y z j, ∑ x, M y (Function.update z j x) = 0) :
    (∑ y, ∑ z, (a y * ∏ j, a (z j)) * M y z) =
      ∑ y, ∑ z, (M y z * (a y * ∏ j : Fin h, a (z j.succ.succ))) *
        (a (z 0) - a y) * (a (z 1) - a y) := by
  apply Finset.sum_congr rfl
  intro y _
  let t (x v : G) (w : Fin h → G) : Fin (h+2) → G := Fin.cons x (Fin.cons v w)
  let e := Fin.consEquiv (fun _ : Fin (h + 2) => G)
  let e' := Fin.consEquiv (fun _ : Fin (h + 1) => G)
  have hE (f : (Fin (h + 2) → G) → ℝ) :
      (∑ z, f z) =
        ∑ w : Fin h → G, ∑ x : G, ∑ v : G, f (t x v w) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp_rw [← e'.sum_comp, Fintype.sum_prod_type]
    have he (x v : G) (w : Fin h → G) : e (x, e' (v, w)) =
        t x v w := rfl
    simp only [he]
    conv_lhs =>
      enter [2, x]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hE, hE]
  apply Finset.sum_congr rfl
  intro w _
  let N (x v : G) := M y (t x v w)
  have hx (v : G) : ∑ x, N x v = 0 := by
    have he (x : G) : Function.update (t y v w) 0 x =
        t x v w := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [t]
      · simp [t]
    have hh := hc y (t y v w) 0
    simp_rw [he] at hh
    exact hh
  have hv (x : G) : ∑ v, N x v = 0 := by
    have he (v : G) : Function.update (t x y w) 1 v =
        t x v w := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [t]
      · refine Fin.cases ?_ (fun l => ?_) k
        · simp [t]
        · have hn : l.succ.succ ≠ (1 : Fin (h + 2)) := by
            intro he
            have := congrArg Fin.val he
            simp at this
          simp [t, Function.update_of_ne hn]
    have hh := hc y (t x y w) 1
    simp_rw [he] at hh
    exact hh
  let c := a y * ∏ j : Fin h, a (w j)
  have hl (x v : G) :
      (a y * ∏ j, a (t x v w j)) *
        M y (t x v w) = c * (a x * a v * N x v) := by
    simp only [t, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, c, N]
    ring
  have hr (x v : G) :
      (M y (t x v w) *
        (a y * ∏ j : Fin h, a (t x v w j.succ.succ))) *
        (a (t x v w 0) - a y) *
        (a (t x v w 1) - a y) =
      c * ((a x * a v * N x v) - a y * (a x * N x v) -
        a y * (a v * N x v) + a y ^ 2 * N x v) := by
    simp only [t, Fin.cons_zero, Fin.cons_succ, show (1 : Fin (h+2)) = Fin.succ 0 from rfl,
      c, N]
    ring
  simp_rw [hl, hr, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2 : (∑ x, ∑ v, a v * N x v) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hx, mul_zero, Finset.sum_const_zero]
  simp_rw [← Finset.mul_sum]
  simp only [hv, mul_zero, Finset.sum_const_zero, h2]
  ring


variable [AddCommGroup G]

/-- Index a tensor by the offsets from its first site. -/
theorem translate_offsets {h : ℕ} (f : G → (Fin h → G) → ℝ) :
    (∑ y, ∑ z, f y z) = ∑ z : Fin h → G, ∑ y, f y (fun j => y + z j) := by
  calc
    _ = ∑ y, ∑ z : Fin h → G, f y (fun j => y + z j) := by
      apply Finset.sum_congr rfl
      intro y _
      exact (Equiv.sum_comp (Equiv.piCongrRight (fun _ : Fin h => Equiv.addLeft y))
        (f y)).symm
    _ = _ := Finset.sum_comm

theorem centered_one_offsets (M : G → (Fin 1 → G) → ℝ) (a : G → ℝ)
    (hc₀ : ∀ z, ∑ y, M y z = 0)
    (hc₁ : ∀ y z j, ∑ x, M y (Function.update z j x) = 0) :
    (∑ y, ∑ z, (a y * ∏ j, a (z j)) * M y z) =
      ∑ z : Fin 1 → G, ∑ y, M y (fun j => y + z j) * (-1 / 2 : ℝ) *
        (a (y + z 0) - a y) * (a (y + z 0) - a y) := by
  have hE (f : (Fin 1 → G) → ℝ) : (∑ z, f z) = ∑ z : G, f (fun _ => z) :=
    (Equiv.sum_comp (Equiv.funUnique (Fin 1) G).symm f).symm
  have hrow (y : G) : ∑ z : G, M y (fun _ => z) = 0 := by
    have he (x : G) : Function.update (fun _ : Fin 1 => y) 0 x = fun _ => x := by
      funext j
      have : j = 0 := Subsingleton.elim _ _
      subst j
      simp
    simpa only [he] using hc₁ y (fun _ => y) 0
  calc
    _ = ∑ y, ∑ z : G, (a y * a z) * M y (fun _ => z) := by simp only [hE, Fin.prod_univ_one]
    _ = ∑ y, ∑ z : G, (-1 / 2 : ℝ) * M y (fun _ => z) * (a z - a y) * (a z - a y) :=
      centered_one _ a hrow (fun z => hc₀ (fun _ => z))
    _ = ∑ y, ∑ z : Fin 1 → G, M y z * (-1 / 2 : ℝ) * (a (z 0) - a y) *
        (a (z 0) - a y) := by simp only [hE, mul_comm (-1 / 2 : ℝ)]
    _ = _ := translate_offsets _

theorem centered_many_offsets (h : ℕ) (M : G → (Fin (h+2) → G) → ℝ) (a : G → ℝ)
    (hc : ∀ y z j, ∑ x, M y (Function.update z j x) = 0) :
    (∑ y, ∑ z, (a y * ∏ j, a (z j)) * M y z) =
      ∑ z : Fin (h+2) → G, ∑ y, M y (fun j => y + z j) *
        (a y * ∏ j : Fin h, a (y + z j.succ.succ)) *
        (a (y + z 0) - a y) * (a (y + z 1) - a y) := by
  rw [centered_many h M a hc]
  exact translate_offsets _


/-- The centered representation for all positive derivative orders, with a measurable
coefficient of absolute value at most one. -/
theorem centered_representation {Ω : Type} [MeasurableSpace Ω] {h : ℕ} (hh : 1 ≤ h)
    (a : Ω → G → ℝ) (ha : Measurable a) (hb : ∀ ω y, |a ω y| ≤ 1)
    (M : Ω → G → (Fin h → G) → ℝ)
    (hc₀ : ∀ ω z, ∑ y, M ω y z = 0)
    (hc₁ : ∀ ω y z j, ∑ x, M ω y (Function.update z j x) = 0) :
    ∃ j k : Fin h, ∃ c : (Fin h → G) → G → Ω → ℝ,
      (∀ z y, Measurable (c z y)) ∧ (∀ z y ω, |c z y ω| ≤ 1) ∧
      ∀ ω, (∑ y, ∑ z, (a ω y * ∏ l, a ω (z l)) * M ω y z) =
        ∑ z : Fin h → G, ∑ y, M ω y (fun l => y + z l) * c z y ω *
          (a ω (y + z j) - a ω y) * (a ω (y + z k) - a ω y) := by
  cases h with
  | zero => omega
  | succ h =>
    cases h with
    | zero =>
      exact ⟨0, 0, fun _ _ _ => -1/2, fun _ _ => measurable_const, fun _ _ _ => by norm_num,
        fun ω => centered_one_offsets (M ω) (a ω) (hc₀ ω) (hc₁ ω)⟩
    | succ h =>
      let c (z : Fin (h+2) → G) (y : G) (ω : Ω) :=
        a ω y * ∏ l : Fin h, a ω (y + z l.succ.succ)
      refine ⟨0, 1, c, ?_, ?_, fun ω => centered_many_offsets h (M ω) (a ω) (hc₁ ω)⟩
      · intro z y
        exact ((measurable_pi_apply y).comp ha).mul
          (Finset.measurable_prod _ fun l _ => (measurable_pi_apply (y + z l.succ.succ)).comp ha)
      · intro z y ω
        unfold c
        rw [abs_mul, Finset.abs_prod]
        have hprod (s : Finset (Fin h)) : (∏ l ∈ s, |a ω (y + z l.succ.succ)|) ≤ 1 := by
          induction s using Finset.induction_on with
          | empty => simp
          | insert l s hl ih =>
            rw [Finset.prod_insert hl]
            calc
              _ ≤ 1 * ∏ l ∈ s, |a ω (y + z l.succ.succ)| :=
                mul_le_mul_of_nonneg_right (hb _ _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
              _ ≤ 1 := by simpa using ih
        calc
          _ ≤ 1 * ∏ l : Fin h, |a ω (y + z l.succ.succ)| :=
            mul_le_mul_of_nonneg_right (hb _ _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          _ ≤ 1 := by simpa using hprod Finset.univ

end
end SigmaModel.LiftMomentDerivativeAux
