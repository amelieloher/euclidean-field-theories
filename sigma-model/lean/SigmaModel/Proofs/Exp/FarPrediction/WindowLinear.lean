module

public import SigmaModel.Statements.Obs.Window

/-! The window defect applied to a linear field in `FarPrediction` (L1380–L1393). -/

public section

namespace SigmaModel.FarPrediction

variable {I : Type} [DecidableEq I] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The covariance is symmetric by its definition as the symmetrized window inverse. -/
theorem windowCov_symmetric (A d : I → I → ℝ) (S : Finset I) (r v : ℝ) (x y : I) :
    windowCov A d S r v x y = windowCov A d S r v y x := by
  unfold windowCov
  rw [add_comm]

/-- The transpose of the window defect is the error of applying the precision on the right. -/
theorem window_cov_mul (A d : I → I → ℝ) (S : Finset I) (r : ℝ)
    (hA : ∀ x y, A x y = A y x) {x z : I} (hx : x ∈ S) (hz : z ∈ S) :
    (∑ y ∈ S, windowCov A d S r 0 x y * A y z) =
      (if x = z then 1 else 0) + windowDefect A d S r 0 z x := by
  rw [windowDefect, ite_eq_left (show z ∈ S ∧ x ∈ S from ⟨hz, hx⟩)]
  have he : (∑ y ∈ S, windowCov A d S r 0 x y * A y z) =
      ∑ y ∈ S, (A z y + if z = y then (0 : ℝ) else 0) * windowCov A d S r 0 y x := by
    apply Finset.sum_congr rfl
    intro y _
    rw [windowCov_symmetric A d S r 0 x y, hA y z]
    simp
    ring
  rw [he, show (if x = z then (1 : ℝ) else 0) = if z = x then 1 else 0 by simp [eq_comm]]
  ring

/-- On the free set the composed precision and covariance reproduce a field up to the defect. -/
theorem window_field (A d : I → I → ℝ) (S : Finset I) (r : ℝ)
    (hA : ∀ x y, A x y = A y x) {x : I} (hx : x ∈ S) (w : I → E) :
    (∑ y ∈ S, windowCov A d S r 0 x y • (∑ z ∈ S, A y z • w z)) =
      w x + ∑ z ∈ S, windowDefect A d S r 0 z x • w z := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  trans ∑ z ∈ S, ((if x = z then 1 else 0) + windowDefect A d S r 0 z x) • w z
  · exact Finset.sum_congr rfl fun z hz => by rw [window_cov_mul A d S r hA hx hz]
  · simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · exact fun h => (h hx).elim

/-- The selected Gram matrix can be substituted under the window readout wherever the
covariance row is nonzero. -/
theorem window_selected {J : Type} (A d : I → I → ℝ) (S : Finset I) (R : Finset J)
    (D : J → I → ℝ) (r : ℝ) (hA : ∀ x y, A x y = A y x) {x : I} (hx : x ∈ S)
    (hD : ∀ y ∈ S, windowCov A d S r 0 x y ≠ 0 →
      ∀ z ∈ S, (∑ h ∈ R, D h y * D h z) = A y z)
    (w : I → E) :
    (∑ y ∈ S, windowCov A d S r 0 x y •
      (∑ h ∈ R, D h y • ∑ z ∈ S, D h z • w z)) =
        w x + ∑ z ∈ S, windowDefect A d S r 0 z x • w z := by
  rw [← window_field A d S r hA hx w]
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hC : windowCov A d S r 0 x y = 0
  · simp [hC]
  congr 1
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  exact Finset.sum_congr rfl fun z hz => by rw [hD y hy hC z hz]

end SigmaModel.FarPrediction
