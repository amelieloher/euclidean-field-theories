module

public import SigmaModel.Proofs.Replace.Boundary.Geometry

/-! Polarization and coercivity for CompactReplaceQuadraticSaving (P2:L1411–1424). -/

public section

namespace SigmaModel.Replace
open Compact

noncomputable section

def pairForm {R : ℕ} [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ)
    (f g : Site R R → Amb 3) : ℝ :=
  ∑ x, ∑ y, K x y * inner ℝ (f x) (g y)

theorem pairForm_comm {R : ℕ} [NeZero R] {K : Matrix (Site R R) (Site R R) ℝ}
    (hs : K.transpose = K) (f g : Site R R → Amb 3) :
    pairForm K f g = pairForm K g f := by
  unfold pairForm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [real_inner_comm, show K y x = K x y from congrFun (congrFun hs x) y]

theorem pairForm_add_left {R : ℕ} [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ)
    (f g w : Site R R → Amb 3) :
    pairForm K (f+g) w = pairForm K f w + pairForm K g w := by
  simp [pairForm, inner_add_left, mul_add, Finset.sum_add_distrib]

theorem pairForm_difference {R : ℕ} [NeZero R] {K : Matrix (Site R R) (Site R R) ℝ}
    (hs : K.transpose = K) (hz : ∀ x, ∑ y, K x y = 0) (f g : Site R R → Amb 3) :
    pairForm K f g =
      -(∑ x, ∑ y, K x y * inner ℝ (f x-f y) (g x-g y))/2 := by
  have hc (y : Site R R) : ∑ x, K x y = 0 := by
    simp_rw [show ∀ x, K x y = K y x from fun x => congrFun (congrFun hs y) x]
    exact hz y
  have ha : ∑ x, ∑ y, K x y * inner ℝ (f x) (g x) = 0 := by
    simp [← Finset.sum_mul, hz]
  have hb : ∑ x, ∑ y, K x y * inner ℝ (f y) (g y) = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hc]
  have hflip : ∑ x, ∑ y, K x y * inner ℝ (f y) (g x) = pairForm K f g := by
    unfold pairForm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [show K y x = K x y from congrFun (congrFun hs x) y]
  simp only [inner_sub_left, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  rw [ha, hb, hflip, ← pairForm]
  ring

theorem pairForm_coercive {R : ℕ} [NeZero R] {c C rate : ℝ}
    {K : Matrix (Site R R) (Site R R) ℝ} (hK : IsQuadratic c C rate K)
    (f : Site R R → Amb 3) :
    2*c*(∑ e : Bond R, ‖diff f e‖^2) ≤ pairForm K f f := by
  have h (i : Fin 3) := hK.2.2.1 (fun x => f x i)
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => h i)
  have hl : (∑ i : Fin 3, 2*c*dirichlet (fun x => f x i)) =
      2*c*∑ e : Bond R, ‖diff f e‖^2 := by
    simp only [dirichlet, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [diff, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hr : (∑ i : Fin 3, quadratic K (fun x => f x i)) = pairForm K f f := by
    unfold quadratic pairForm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hl, hr] at hs
  exact hs

theorem spinQuadratic_difference {R : ℕ} [NeZero R]
    {K : Matrix (Site R R) (Site R R) ℝ} (hs : K.transpose = K)
    (q v : Config (Site R R) 3) :
    let z := ambient q - ambient v
    spinQuadratic K q - spinQuadratic K v =
      pairForm K z z / 2 + pairForm K z (ambient v) := by
  let z := ambient q - ambient v
  have he : ambient q = z + ambient v := by dsimp [z]; abel
  change pairForm K (ambient q) (ambient q) / 2 -
    pairForm K (ambient v) (ambient v) / 2 =
      pairForm K z z / 2 + pairForm K z (ambient v)
  rw [he, pairForm_add_left, pairForm_comm hs z (z+ambient v),
    pairForm_comm hs (ambient v) (z+ambient v), pairForm_add_left, pairForm_add_left,
    pairForm_comm hs (ambient v) z]
  ring

end
end SigmaModel.Replace
