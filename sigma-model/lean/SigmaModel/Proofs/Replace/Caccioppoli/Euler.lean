module

public import SigmaModel.Statements.Replace.Spread
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Differenced Euler equation for CompactReplaceCaccioppoli (P2:L1320–1324). -/

public section

namespace SigmaModel.ReplaceCaccioppoli

open Compact Replace
open scoped Matrix

noncomputable section

variable {R : ℕ} [NeZero R]

@[expose] def form (K : Matrix (Site R R) (Site R R) ℝ) (v z : Site R R → Amb 3) : ℝ :=
  ∑ x, ∑ y, K x y * inner ℝ (z x) (v y)

@[expose] def forward (v : Site R R → Amb 3) (i : Fin 2) (x : Site R R) : Amb 3 :=
  v (x + step R R i) - v x

omit [NeZero R] in
theorem forward_diff (v : Site R R → Amb 3) (i : Fin 2) (x : Site R R) :
    forward v i x = diff v (x,i) := by simp [forward, diff, Bond.tip]

omit [NeZero R] in
theorem forward_comm (v : Site R R → Amb 3) (i j : Fin 2) (x : Site R R) :
    forward (forward v i) j x = forward (forward v j) i x := by
  simp only [forward]
  rw [add_right_comm x (step R R j) (step R R i)]
  abel

theorem form_symm {K : Matrix (Site R R) (Site R R) ℝ}
    (hK : K.transpose = K) (v z : Site R R → Amb 3) :
    form K v z = form K z v := by
  unfold form
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have h := congrFun (congrFun hK x) y
  change K y x = K x y at h
  rw [h, real_inner_comm]

private theorem line_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : V) : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const b).const_add a

theorem objective_deriv (d : Tests) (c : ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ) (v z : Site R R → Amb 3)
    (hK : (K - c • lapMatrix R).transpose = K - c • lapMatrix R)
    (hXi : ContDiff ℝ 2 (Xi d c)) :
    fderiv ℝ (objective d c K) v z =
      form (K - c • lapMatrix R) v z +
        ∑ e : Bond R, inner ℝ (gradient (Xi d c) (diff v e)) (diff z e) := by
  let M := K - c • lapMatrix R
  have hd : Differentiable ℝ (objective d c K) := by
    unfold objective matrixEnergy diff
    have h := hXi.differentiable (by norm_num)
    apply Differentiable.add
    · have hsum : Differentiable ℝ (fun v : Site R R → Amb 3 =>
          ∑ x, ∑ y, (K - c • lapMatrix R) x y * inner ℝ (v x) (v y)) := by
        apply Differentiable.fun_sum
        intro x _
        apply Differentiable.fun_sum
        intro y _
        exact (differentiable_const _).mul (Differentiable.inner ℝ (by fun_prop) (by fun_prop))
      fun_prop
    · fun_prop
  have ha := (hd v).hasFDerivAt
  have hb : HasDerivAt (fun t : ℝ => objective d c K (v + t • z))
      (fderiv ℝ (objective d c K) v z) 0 := by
    have ha' : HasFDerivAt (objective d c K) (fderiv ℝ (objective d c K) v)
        (v + (0:ℝ) • z) := by simpa using ha
    have hh := ha'.comp_hasDerivAt 0 (line_deriv v z)
    simpa only [Function.comp_def] using hh
  have hmat : HasDerivAt (fun t : ℝ => matrixEnergy M (v+t • z))
      (form M v z) 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun y _ =>
        (HasDerivAt.inner ℝ (line_deriv (v x) (z x)) (line_deriv (v y) (z y))).const_mul
          (M x y)))
    have hsum' := hsum.div_const 2
    have hder : (∑ x, ∑ y, M x y *
        (inner ℝ (v x) (z y) + inner ℝ (z x) (v y))) / 2 = form M v z := by
      rw [show (∑ x, ∑ y, M x y *
        (inner ℝ (v x) (z y) + inner ℝ (z x) (v y))) =
        form M z v + form M v z by
          simp only [form, mul_add, Finset.sum_add_distrib]]
      rw [form_symm hK]
      ring
    simpa only [matrixEnergy, Pi.add_apply, Pi.smul_apply, zero_smul, add_zero, hder] using hsum'
  have hlocal : HasDerivAt (fun t : ℝ => ∑ e : Bond R, Xi d c (diff (v+t • z) e))
      (∑ e : Bond R, inner ℝ (gradient (Xi d c) (diff v e)) (diff z e)) 0 := by
    apply HasDerivAt.fun_sum
    intro e _
    have h := ((hXi.differentiable (by norm_num)) (diff v e)).hasFDerivAt
    have h' : HasFDerivAt (Xi d c) (fderiv ℝ (Xi d c) (diff v e))
        (diff v e + (0:ℝ) • diff z e) := by simpa using h
    have hh := h'.comp_hasDerivAt 0 (line_deriv (diff v e) (diff z e))
    rw [← inner_gradient_left] at hh
    convert hh using 1
    funext t
    simp only [Function.comp_def, diff, Pi.add_apply, Pi.smul_apply, smul_sub]
    abel
  have hh := hmat.fun_add hlocal
  exact hb.unique (by simpa only [objective, M] using hh)

theorem sum_translate {G A : Type*} [AddGroup G] [Fintype G] [AddCommMonoid A]
    (f : G → A) (a : G) : ∑ x, f (x+a) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight a) f

theorem lap_symm : (lapMatrix R).transpose = lapMatrix R := by
  ext x y
  simp only [lapMatrix, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem lap_translate (a x y : Site R R) :
    lapMatrix R (x+a) (y+a) = lapMatrix R x y := by
  unfold lapMatrix
  rw [Fintype.sum_prod_type (fun e : Bond R =>
    gradKer (step R R) e (x+a) * gradKer (step R R) e (y+a)),
    Fintype.sum_prod_type (fun e : Bond R => gradKer (step R R) e x * gradKer (step R R) e y)]
  let f (s : Site R R) := ∑ j : Fin 2, gradKer (step R R) (s,j) (x+a) *
    gradKer (step R R) (s,j) (y+a)
  change ∑ s, f s = _
  rw [← sum_translate f a]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  simp only [gradKer, add_right_comm s a (step R R j)]
  simp
  split_ifs <;> rfl

theorem form_translate {K : Matrix (Site R R) (Site R R) ℝ}
    (hK : ∀ a x y, K (x+a) (y+a) = K x y)
    (v z : Site R R → Amb 3) (a : Site R R) :
    form K v (fun x => z (x-a)) = form K (fun y => v (y+a)) z := by
  unfold form
  rw [← sum_translate (fun x => ∑ y, K x y * inner ℝ (z (x-a)) (v y)) a]
  apply Finset.sum_congr rfl
  intro x _
  rw [← sum_translate (fun y => K (x+a) y * inner ℝ (z (x+a-a)) (v y)) a]
  simp only [hK, add_sub_cancel_right]

theorem differenced_euler (d : Tests) (c : ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ) (v z : Site R R → Amb 3) (i : Fin 2)
    (hK : K.transpose = K) (htrans : ∀ a x y, K (x+a) (y+a) = K x y)
    (hXi : ContDiff ℝ 2 (Xi d c))
    (h₁ : fderiv ℝ (objective d c K) v z = 0)
    (h₂ : fderiv ℝ (objective d c K) v (fun x => z (x-step R R i)) = 0) :
    form (K-c • lapMatrix R) (forward v i) z +
      ∑ x, ∑ j : Fin 2, inner ℝ (forward z j x)
        (forward (fun y => gradient (Xi d c) (forward v j y)) i x) = 0 := by
  let M := K - c • lapMatrix R
  have hs : M.transpose = M := by simp [M, Matrix.transpose_sub, Matrix.transpose_smul, hK,
    lap_symm]
  have ht (a x y : Site R R) : M (x+a) (y+a) = M x y := by
    simp [M, htrans, lap_translate]
  rw [objective_deriv d c K v z hs hXi] at h₁
  rw [objective_deriv d c K v _ hs hXi, form_translate ht] at h₂
  rw [Fintype.sum_prod_type] at h₁ h₂
  let f (x : Site R R) := ∑ j : Fin 2,
    inner ℝ (gradient (Xi d c) (diff v (x,j)))
      (diff (fun y => z (y-step R R i)) (x,j))
  change form M (fun y => v (y+step R R i)) z + ∑ x, f x = 0 at h₂
  rw [← sum_translate f (step R R i)] at h₂
  have hloc (x : Site R R) : f (x+step R R i) =
      ∑ j : Fin 2, inner ℝ (gradient (Xi d c) (forward v j (x+step R R i)))
        (forward z j x) := by
    unfold f
    apply Finset.sum_congr rfl
    intro j _
    simp only [forward_diff, diff, Bond.tip]
    rw [add_right_comm x (step R R i) (step R R j), add_sub_cancel_right,
      add_sub_cancel_right]
  simp only [hloc] at h₂
  have hform : form M (forward v i) z =
      form M (fun y => v (y+step R R i)) z - form M v z := by
    simp only [form, forward, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  rw [hform]
  have hlocal : (∑ x, ∑ j : Fin 2, inner ℝ (forward z j x)
      (forward (fun y => gradient (Xi d c) (forward v j y)) i x)) =
      (∑ x, ∑ j : Fin 2, inner ℝ (gradient (Xi d c) (forward v j (x+step R R i)))
        (forward z j x)) -
      (∑ x, ∑ j : Fin 2, inner ℝ (gradient (Xi d c) (diff v (x,j))) (diff z (x,j))) := by
    simp only [forward, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_sub_right, ← forward_diff z j x, ← forward_diff v j x]
    simp only [forward]
    rw [real_inner_comm (gradient (Xi d c) (v (x+step R R j)-v x)),
      real_inner_comm (gradient (Xi d c) (v (x+step R R i+step R R j)-v (x+step R R i)))]
  rw [hlocal]
  linarith

end
end SigmaModel.ReplaceCaccioppoli
