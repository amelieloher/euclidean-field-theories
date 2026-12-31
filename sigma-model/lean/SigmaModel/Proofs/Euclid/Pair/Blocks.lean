module

public import SigmaModel.Statements.Euclid.Coupling

/-!
# Euclidean block estimates for the synchronous coupling
P2:L2566–2569, L2579–2586.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace SigmaModel.EuclidPair

noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ}

omit [Fintype ι] in
theorem site_sub (u v : EuclidCoords ι d) (x : ι) :
    euclidSite (u - v) x = euclidSite u x - euclidSite v x := by
  rfl

omit [Fintype ι] in
theorem site_continuous (x : ι) : Continuous (fun u : EuclidCoords ι d => euclidSite u x) := by
  unfold euclidSite
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)

/-- A bound on all linear tests bounds the Euclidean norm itself. -/
theorem norm_le_of_bilinear_test {u : Fin d → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ v : Fin d → ℝ, |∑ i, v i * u i| ≤ D *
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ ≤ D := by
  let U : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
  have hs : ∑ i, u i * u i = ‖U‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [U, Real.norm_eq_abs, pow_two]
  have hu := h u
  rw [hs, abs_of_nonneg (sq_nonneg _)] at hu
  change ‖U‖ ≤ D
  by_contra! hbad
  have hpos : 0 < ‖U‖ := hD.trans_lt hbad
  nlinarith [mul_pos hpos (sub_pos.mpr hbad)]

/-- Block bounds for a matrix control its transpose acting on a source. -/
theorem transpose_site_le
    (A : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)
    (L : ι → ι → ℝ) (hL : ∀ x y, 0 ≤ L x y)
    (hA : ∀ x y (v w : Fin d → ℝ),
      |∑ k, ∑ l, v k * A (x,k) (y,l) * w l| ≤
        L x y * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ *
          ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖)
    (f : EuclidCoords ι d) (x : ι) :
    ‖euclidSite (fun c => ∑ e, A e c * f e) x‖ ≤
      ∑ y, L y x * ‖euclidSite f y‖ := by
  apply norm_le_of_bilinear_test (sum_nonneg fun y _ => mul_nonneg (hL y x) (norm_nonneg _))
  intro v
  have heq : (∑ i, v i * ∑ e, A e (x,i) * f e) =
      ∑ y, ∑ k, ∑ l, f (y,k) * A (y,k) (x,l) * v l := by
    simp only [Fintype.sum_prod_type, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    ring
  rw [heq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun y _ => hA y x (fun k => f (y,k)) v

/-- The Euclidean length of the entries bounds the block bilinear form. -/
theorem hs_bilinear (A : Fin d → Fin d → ℝ) (v w : Fin d → ℝ) :
    |∑ k, ∑ l, v k * A k l * w l| ≤
      ‖(WithLp.toLp 2 (fun kl : Fin d × Fin d => A kl.1 kl.2) :
        EuclideanSpace ℝ (Fin d × Fin d))‖ *
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ *
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ := by
  let a : Fin d × Fin d → ℝ := fun kl => A kl.1 kl.2
  let b : Fin d × Fin d → ℝ := fun kl => v kl.1 * w kl.2
  have heq : (∑ k, ∑ l, v k * A k l * w l) = ∑ kl, a kl * b kl := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by dsimp [a,b]; ring
  rw [heq]
  calc
    _ ≤ ∑ kl, |a kl| * |b kl| := by
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun kl => a kl * b kl) univ
    _ ≤ Real.sqrt (∑ kl, |a kl| ^ 2) * Real.sqrt (∑ kl, |b kl| ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
      simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
      have hb : (∑ kl, b kl ^ 2) = (∑ k, v k ^ 2) * ∑ l, w l ^ 2 := by
        rw [Fintype.sum_prod_type, sum_mul]
        apply sum_congr rfl
        intro k _
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by simp [b, mul_pow]
      rw [hb, Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), mul_assoc]

end

end SigmaModel.EuclidPair
