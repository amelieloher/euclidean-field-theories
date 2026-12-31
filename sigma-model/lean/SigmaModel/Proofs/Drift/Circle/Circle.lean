module

public import SigmaModel.Statements.Drift.Microscopic
public import SigmaModel.Proofs.Bg.Lattice.Green.TorusGreen
public import SigmaModel.Proofs.Drift.Circle.Chart

/-!
# u.s67.circle, L2571–L2576
The graph and angle charts give equal Gaussian coefficients by integration by
parts. The angle calculation then uses the diagonal and square trace of the
edge covariance projection.
-/

public section

namespace SigmaModel

open Finset Matrix MeasureTheory MvPolynomial DriftCircleGaussian DriftCircleChart
open scoped Matrix

noncomputable section

private theorem centered_square {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (p : Poly ι) :
    let E := expect S hS
    E ((p - C (E p)) ^ 2) = E (p ^ 2) - (E p) ^ 2 := by
  intro E
  have hs : (p - C (E p)) ^ 2 = p ^ 2 - C (2 * E p) * p + C ((E p) ^ 2) * 1 := by
    simp only [map_mul, map_pow, map_ofNat, mul_one]
    ring
  rw [hs]
  simp only [E, map_sub, map_add, expect_C_mul, expect_one]
  ring

private abbrev CircleSites (s : ℕ) := Site s s × Fin 1

private def circleLeft (s : ℕ) (e : Site s s × Fin 2) : CircleSites s := (e.1, 0)

private def circleRight (s : ℕ) (e : Site s s × Fin 2) : CircleSites s :=
  (e.1 + step s s e.2, 0)

private theorem graph_eval_first (s : ℕ) [NeZero s] (z : CircleSites s → ℝ) :
    (graphFirst (circleLeft s) (circleRight s) (((s : ℝ) ^ 2)⁻¹)).eval z =
      driftMicroL₁ z := by
  simp [graphFirst, DriftCircleChart.powers, driftMicroL₁, driftRadiusSq,
    circleLeft, circleRight, Fintype.sum_prod_type]
  simp_rw [show ∀ x y : ℝ, (x - y) ^ 2 = (y - x) ^ 2 from fun x y => by ring]
  ring

private theorem graph_eval_second (s : ℕ) [NeZero s] (z : CircleSites s → ℝ) :
    (graphSecond (circleLeft s) (circleRight s) (((s : ℝ) ^ 2)⁻¹)).eval z =
      driftMicroL₂ z := by
  simp only [graphSecond, DriftCircleChart.powers, driftMicroL₂, driftRadiusSq,
    map_sub, eval_mul, eval_C, map_sum, eval_pow, eval_X, map_add, Nat.cast_one,
    circleLeft, circleRight, Fintype.sum_prod_type, Fin.sum_univ_one]
  have hb (x : Site s s) (i : Fin 2) :
      (z (x + step s s i, 0) ^ 2 - z (x, 0) ^ 2) ^ 2 *
        (z (x + step s s i, 0) ^ 2 + z (x, 0) ^ 2) =
      (z (x, 0) ^ 2 - z (x + step s s i, 0) ^ 2) ^ 2 *
        (z (x, 0) ^ 2 + z (x + step s s i, 0) ^ 2) := by ring
  simp_rw [hb]
  ring

private theorem micro_coefficient (s : ℕ) [NeZero s]
    (hS : (driftMicroscopicCov 1 s).PosSemidef) :
    let E := expect (driftMicroscopicCov 1 s) hS
    let F := graphFirst (circleLeft s) (circleRight s) (((s : ℝ) ^ 2)⁻¹)
    let L := graphSecond (circleLeft s) (circleRight s) (((s : ℝ) ^ 2)⁻¹)
    driftMicroB 1 s = E L + (E (F ^ 2) - (E F) ^ 2) / 2 := by
  intro E F L
  have hA : E F = driftMicroA 1 s := by
    rw [DriftCircleGaussian.expect_apply, driftMicroA]
    simp only [F, driftMicroscopicGaussian, graph_eval_first]
  rw [← centered_square]
  rw [DriftCircleGaussian.expect_apply _ _ L, DriftCircleGaussian.expect_apply, driftMicroB]
  rw [show expect (driftMicroscopicCov 1 s) hS F = driftMicroA 1 s from hA]
  simp only [L, graph_eval_second, F, eval_pow, map_sub, eval_C, graph_eval_first,
    driftMicroscopicGaussian]

private theorem circle_aux : DriftCircle.Stmt := by
  intro s _ hs
  let v : ℝ := (s : ℝ) ^ 2
  let incl := Equiv.prodUnique (Site s s) (Fin 1)
  let idEdge := Equiv.refl (Site s s × Fin 2)
  let D := Bg.siteGradient s s
  let G : Matrix (Site s s) (Site s s) ℝ := fun x y => Bg.torusGreen (y - x)
  let S := driftMicroscopicCov 1 s
  let U := incidence (circleLeft s) (circleRight s)
  obtain ⟨_, _, _, hG, hAG, _, _, _, _, _, _, _, _, hSq, hDiag⟩ :=
    Bg.TorusGreen.proof s s hs hs
  have hS' : S = G.submatrix incl incl := by
    ext i j
    change S i j = G (incl i) (incl j)
    simp [S, G, incl, driftMicroscopicCov, Subsingleton.elim i.2 j.2]
  have hS : S.PosSemidef := by rw [hS']; exact hG.submatrix _
  have hU : U = D.submatrix idEdge incl := by
    ext e i
    simp [U, D, incl, idEdge, incidence, Bg.siteGradient, circleLeft, circleRight,
      Prod.ext_iff, Subsingleton.elim i.2 (0 : Fin 1)]
  have hUt : Uᵀ = Dᵀ.submatrix incl idEdge := by rw [hU]; rfl
  have hcov : Uᵀ * U * S = 1 - Matrix.of (fun _ _ => v⁻¹) := by
    rw [hUt, hU, hS', Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hAG]
    ext i j
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
    simp only [incl.injective.eq_iff, ← pow_two, v]
  have hEdgeCov : U * S * Uᵀ = D * G * Dᵀ := by
    rw [hUt, hU, hS', Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  have hr (e) : (U * S * Uᵀ) e e = driftEdgeVariance s := by
    rw [hEdgeCov]
    simpa [driftEdgeVariance, pow_two] using (hDiag rfl).1 e
  have hcard : (Fintype.card (Site s s × Fin 2) : ℝ) = 2 * v := by
    simp [Fintype.card_prod, Site, v, pow_two, mul_comm]
  have hc := compare_charts (circleLeft s) (circleRight s) v⁻¹ S hS hcov
  have hm := angle_coefficient S hS U (driftEdgeVariance s) hr
  rw [hEdgeCov, hSq, hcard] at hm
  rw [micro_coefficient s hS]
  change _ = -v * driftEdgeVariance s ^ 3 / 24 + (v - 1) * driftEdgeVariance s ^ 2 / 16 +
    (∑ e, ∑ f, (D * G * Dᵀ) e f ^ 4) / 48
  dsimp only at hc hm
  rw [← hc.1] at hm
  linarith only [hc.2, hm]

theorem DriftCircle.proof : DriftCircle.Stmt := circle_aux

end

end SigmaModel

