module

public import SigmaModel.Proofs.Pin.Small.DoubleDifference
public import SigmaModel.Proofs.Lift.Gradient.PathMajorant
public import SigmaModel.Proofs.Lift.Edge.Euclidean

/-! Shortest path majorants for the two differences in PinLocalBounds, L4528–L4549. -/

@[expose] public section

namespace SigmaModel.PinLocalBoundsAux

open scoped Matrix

/-- A polynomial radial profile with bounded mass on every lattice quotient. -/
noncomputable def radial {G : Type} [AddCommGroup G] (T : Periods G)
    (o y : G) (k : ℕ) : ℝ := (1 + T.dist o y)⁻¹ ^ k

theorem radial_nonneg {G : Type} [AddCommGroup G] (T : Periods G)
    (o y : G) (k : ℕ) : 0 ≤ radial T o y k := by
  unfold radial
  have := Tools.dist_nonneg T o y
  positivity

theorem radial_length {G : Type} [AddCommGroup G] (T : Periods G) (o y : G) :
    radial T o y 11 * (T.graphDist o y : ℝ) ≤ 2 * radial T o y 10 := by
  have hd := Tools.dist_nonneg T o y
  have hp : 0 < 1 + T.dist o y := by linarith
  calc
    _ ≤ radial T o y 11 * (2 * (1 + T.dist o y)) :=
      mul_le_mul_of_nonneg_left (by linarith [Tools.graphDist_le_two_dist T o y])
        (radial_nonneg _ _ _ _)
    _ = _ := by
      unfold radial
      rw [pow_succ]
      field_simp

/-- Both the site profile and its first graph-distance moment have uniform mass. -/
theorem exists_radial_mass : ∃ M : ℝ, 0 < M ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (o : G),
      (∑ y, radial T o y 10) ≤ M ∧
      (∑ y, radial T o y 11 * (T.graphDist o y : ℝ)) ≤ 2 * M := by
  obtain ⟨M, hM, hmass⟩ := LiftGradientPaths.exists_poly_edge_mass
  refine ⟨M, hM, ?_⟩
  intro G _ _ T o
  have h := hmass T o
  rw [Fintype.sum_prod_type] at h
  change (∑ y : G, ∑ _ : Fin 2, radial T o y 10) ≤ M at h
  simp only [Finset.sum_const, Fintype.card_fin, Finset.card_univ, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  norm_num at h
  have hpos : 0 ≤ ∑ y, radial T o y 10 :=
    Finset.sum_nonneg fun _ _ => radial_nonneg _ _ _ _
  have hs : (∑ y, radial T o y 10) ≤ M := by linarith
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑ y, 2 * radial T o y 10 :=
      Finset.sum_le_sum fun y _ => radial_length T o y
    _ = 2 * (∑ y, radial T o y 10) := by rw [← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

/-- Telescoping in each argument gives a nonnegative path majorant for a mixed difference. -/
theorem mixed_difference {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (Q : G → G → EdgeOf G → ℝ)
    (hQ : ∀ o y e, 0 ≤ Q o y e)
    (hpath : ∀ (f : G → ℝ) o y, |f y - f o| ≤
      ∑ e, Q o y e * |f (T.tip e) - f e.1|)
    (F : G → G → ℝ) (o y z : G) :
    |F y z - F y o - F o z + F o o| ≤
      ∑ e, ∑ f, Q o y e * Q o z f *
        |F (T.tip e) (T.tip f) - F (T.tip e) f.1 - F e.1 (T.tip f) + F e.1 f.1| := by
  have h := hpath (fun u => F u z - F u o) o y
  rw [show F y z - F y o - F o z + F o o =
    (F y z - F y o) - (F o z - F o o) by ring]
  refine h.trans ?_
  apply Finset.sum_le_sum
  intro e _
  have hp := hpath (fun v => F (T.tip e) v - F e.1 v) o z
  rw [show F (T.tip e) z - F (T.tip e) o - (F e.1 z - F e.1 o) =
    (F (T.tip e) z - F e.1 z) - (F (T.tip e) o - F e.1 o) by ring]
  simp_rw [mul_assoc (Q o y e)]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hQ o y e)
  refine hp.trans_eq ?_
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  congr 1
  ring

/-- A two-zero-marginal scalar kernel bounded by a separable envelope. -/
theorem mixed_contraction {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (Q : G → G → EdgeOf G → ℝ)
    (hQ : ∀ o y e, 0 ≤ Q o y e)
    (hpath : ∀ (f : G → ℝ) o y, |f y - f o| ≤
      ∑ e, Q o y e * |f (T.tip e) - f e.1|)
    (K F : G → G → ℝ) (o : G) (A : ℝ) (hA : 0 ≤ A)
    (hrow : ∀ y, ∑ z, K y z = 0) (hcol : ∀ z, ∑ y, K y z = 0)
    (hK : ∀ y z, |K y z| ≤ A * radial T o y 11 * radial T o z 11) :
    |∑ y, ∑ z, K y z * F y z| ≤ A *
      ∑ e, ∑ f, (∑ y, radial T o y 11 * Q o y e) *
        (∑ z, radial T o z 11 * Q o z f) *
        |F (T.tip e) (T.tip f) - F (T.tip e) f.1 - F e.1 (T.tip f) + F e.1 f.1| := by
  let d (y z : G) := F y z - F y o - F o z + F o o
  let D (e f : EdgeOf G) :=
    |F (T.tip e) (T.tip f) - F (T.tip e) f.1 - F e.1 (T.tip f) + F e.1 f.1|
  rw [PinDoubleDifference.proof G K F o hrow hcol]
  change |∑ y, ∑ z, K y z * d y z| ≤ _
  calc
    _ ≤ ∑ y, ∑ z, |K y z| * |d y z| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      simpa only [abs_mul] using (Finset.abs_sum_le_sum_abs (fun z => K y z * d y z) _)
    _ ≤ ∑ y, ∑ z, (A * radial T o y 11 * radial T o z 11) *
        (∑ e, ∑ f, Q o y e * Q o z f * D e f) := by
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
      apply mul_le_mul (hK y z) (mixed_difference T Q hQ hpath F o y z)
        (abs_nonneg _) (mul_nonneg (mul_nonneg hA (radial_nonneg _ _ _ _))
          (radial_nonneg _ _ _ _))
    _ = _ := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      conv_lhs =>
        enter [2, y]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      conv_lhs =>
        enter [2, y]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro y _
      change _ = A * (radial T o y 11 * Q o y e *
        (radial T o z 11 * Q o z f) * D e f)
      ring

end SigmaModel.PinLocalBoundsAux
