module

public import YMFlow.M1.Proofs.Taylor.Act4
public import YMFlow.M1.Proofs.Taylor.DirSum
public import YMFlow.M1.Defs.Torus

/-!
# The quadratic form of the kernel (for Statement 6.5)

`Bf v w = Σ_{e,e'} K^Λ(e,e') ⟨v_e, w_{e'}⟩` is bilinear, and symmetric when `K^Λ` is; `Bf A A / 2` is the quadratic
part of `Y₀`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {L : ℕ+}

/-- `Σ_{e,e'} K(e,e') ⟨v_e, w_{e'}⟩` for a kernel `K` on the links of the torus. -/
def Bf (K : Link (Torus L) → Link (Torus L) → ℝ) (v w : Field (Torus L) (Lie N)) : ℝ :=
  ∑ e, ∑ e', K e e' * inner ℝ (v e) (w e')

theorem Bf_add_left (K : Link (Torus L) → Link (Torus L) → ℝ) (v v' w : Field (Torus L) (Lie N)) :
    Bf K (v + v') w = Bf K v w + Bf K v' w := by
  unfold Bf
  simp only [Pi.add_apply, inner_add_left, mul_add, Finset.sum_add_distrib]

theorem Bf_add_right (K : Link (Torus L) → Link (Torus L) → ℝ) (v w w' : Field (Torus L) (Lie N)) :
    Bf K v (w + w') = Bf K v w + Bf K v w' := by
  unfold Bf
  simp only [Pi.add_apply, inner_add_right, mul_add, Finset.sum_add_distrib]

theorem Bf_smul_left (K : Link (Torus L) → Link (Torus L) → ℝ) (c : ℝ) (v w : Field (Torus L) (Lie N)) :
    Bf K (c • v) w = c * Bf K v w := by
  unfold Bf
  simp only [Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by ring

theorem Bf_smul_right (K : Link (Torus L) → Link (Torus L) → ℝ) (c : ℝ) (v w : Field (Torus L) (Lie N)) :
    Bf K v (c • w) = c * Bf K v w := by
  unfold Bf
  simp only [Pi.smul_apply, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by ring

theorem Bf_symm {K : Link (Torus L) → Link (Torus L) → ℝ} (hK : ∀ e e', K e e' = K e' e)
    (v w : Field (Torus L) (Lie N)) : Bf K v w = Bf K w v := by
  unfold Bf
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  rw [hK, real_inner_comm]

theorem Bf_atLink (K : Link (Torus L) → Link (Torus L) → ℝ) (v : Field (Torus L) (Lie N)) (e : Link (Torus L))
    (X : Lie N) : Bf K v (atLink e X) = ∑ e', K e' e * inner ℝ (v e') X := by
  unfold Bf
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.sum_eq_single e]
  · simp [atLink]
  · intro e'' _ hne; simp [atLink, hne]
  · simp

/-- The derivative of the quadratic form along a line. -/
theorem hasDerivAt_Bf (K : Link (Torus L) → Link (Torus L) → ℝ) (A u : Field (Torus L) (Lie N)) :
    HasDerivAt (fun t : ℝ => Bf K (A + t • u) (A + t • u)) (Bf K A u + Bf K u A) 0 := by
  have h : (fun t : ℝ => Bf K (A + t • u) (A + t • u)) =
      fun t : ℝ => Bf K A A + t * (Bf K A u + Bf K u A) + t ^ 2 * Bf K u u := by
    funext t
    simp only [Bf_add_left, Bf_add_right, Bf_smul_left, Bf_smul_right]
    ring
  rw [h]
  have := ((hasDerivAt_const (0 : ℝ) (Bf K A A)).add ((hasDerivAt_id (0 : ℝ)).mul_const (Bf K A u + Bf K u A))).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (Bf K u u))
  exact (this.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)

end YMFlow.M1.Taylor
