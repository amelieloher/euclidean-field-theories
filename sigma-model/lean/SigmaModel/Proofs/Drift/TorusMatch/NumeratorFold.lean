module

public import SigmaModel.Proofs.Drift.TorusMatch.OriginWeights
public import SigmaModel.Proofs.Drift.TorusMatch.Trace
import all SigmaModel.Proofs.Drift.TorusMatch.PeriodicFields

/-!
# Exact folding of the sample Taylor numerator, L2231–L2238

For short-range input, the determinant trace has its original diagonal.
All remaining scalar terms of the sample numerator descend with the
same periodic vector fields and origin weights.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient LowExpansionAux

section Polynomial

variable {Γ X Y : Type} [AddGroup Γ] [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y]
    {P : PeriodQuotient Γ Lattice X} {Q : PeriodQuotient Γ Lattice Y}
    {I : FormalInput Lattice Lattice} {J : FormalInput X Y} (h : InputFoldData P Q I J)
    (hP : P.proj = J.fine.proj) (hf : I.fine = Periods.plane)
    {n : ℕ} (φ : Leg X Y → Amb n) (t : ℝ)

include h hP hf in
theorem relative_fold (o : Lattice) (r : Site 0 0) :
    FormalInput.pathRelative J φ (P.proj o) r t =
      FormalInput.pathRelative I (pullLegs P Q φ) o r t := by
  have he : P.proj (o + I.fine.proj (toLattice r)) =
      P.proj o + J.fine.proj (toLattice r) := by rw [hf,hP,map_add]; rfl
  unfold FormalInput.pathRelative
  rw [← he, fineSpin_fold h φ t, fineSpin_fold h φ t]

include h hP hf in
theorem square_fold (o : Lattice) :
    FormalInput.pathSquare J φ (P.proj o) t =
      FormalInput.pathSquare I (pullLegs P Q φ) o t := by
  unfold FormalInput.pathSquare
  simp only [relative_fold h hP hf φ t o]

include h hP hf in
theorem poly_atom_fold (hsym : J.sym = I.sym) (o : Lattice) {k : ℕ}
    (r : Fin k → Site 0 0 × Site 0 0) :
    FormalInput.pathPoly J φ (P.proj o) r t =
      FormalInput.pathPoly I (pullLegs P Q φ) o r t := by
  unfold FormalInput.pathPoly
  rw [hsym]
  simp only [relative_fold h hP hf φ t o, square_fold h hP hf φ t o]

include h hP hf in
theorem old_fold (hO : OriginFoldData P Q I J) (hsym : J.sym = I.sym)
    (hpoly : J.poly = I.poly) (y : Lattice) :
    FormalInput.pathOld J φ (Q.proj y) t =
      FormalInput.pathOld I (pullLegs P Q φ) y t := by
  unfold FormalInput.pathOld
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  simp only [smul_eq_mul]
  rw [hO.site y]
  apply tsum_congr
  intro o
  congr 1
  rw [hpoly]
  simp only [poly_atom_fold h hP hf φ t hsym o]

end Polynomial

section Numerator

variable {Γ X Y : Type} [AddGroup Γ] [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y]
    {P : PeriodQuotient Γ Lattice X} {Q : PeriodQuotient Γ Lattice Y}
    {I : FormalInput Lattice Lattice} {J : FormalInput X Y} (h : InputFoldData P Q I J)
    (hO : OriginFoldData P Q I J) (hP : P.proj = J.fine.proj)
    (hf : I.fine = Periods.plane) (hsym : J.sym = I.sym) (hpoly : J.poly = I.poly)
    {n : ℕ} (φ : Leg X Y → Amb n) (t : ℝ)

include h hO hP hf hsym hpoly in
theorem numerator_fold (htrace : ∀ x, FormalInput.pathTrace J φ (P.proj x) t =
      FormalInput.pathTrace I (pullLegs P Q φ) x t) (y : Lattice) :
    FormalInput.pathNumerator J φ (Q.proj y) t =
      FormalInput.pathNumerator I (pullLegs P Q φ) y t := by
  have ht₁ := tangent_fold h φ t (chart_fold h φ t)
  have ht₂ := tangent_fold h φ t (mean_fold h φ t)
  unfold FormalInput.pathNumerator
  simp only [smul_eq_mul]
  rw [hO.site y, hO.bond y, hO.normal y, hO.row y, hO.site y, hO.site y,
    old_fold h hP hf φ t hO hsym hpoly y]
  simp only [area_fold h φ t, cross_fold h φ t, defect_fold h φ t, normal_fold h φ t,
    squares_fold h φ t, htrace, ht₁, ht₂]

end Numerator

/-- Equality of the evaluated formal terms follows from the ordinary
Taylor realization whenever the two numerator paths agree. -/
theorem term_eval_of_numerator_eq {Γ X Y : Type} [AddGroup Γ]
    [AddCommGroup X] [AddCommGroup Y]
    {P : PeriodQuotient Γ Lattice X} {Q : PeriodQuotient Γ Lattice Y}
    {I : FormalInput Lattice Lattice} {J : FormalInput X Y}
    {n : ℕ} (φ : Leg X Y → Amb n)
    (hSI : FiniteFieldStencils I) (hMI : FormalInput.FieldMass I) (hOI : OriginStencils I)
    (hSJ : FiniteFieldStencils J) (hMJ : FormalInput.FieldMass J) (hOJ : OriginStencils J)
    (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)
    (y : Lattice) (h : FormalInput.pathNumerator J φ (Q.proj y) =
      FormalInput.pathNumerator I (pullLegs P Q φ) y)
    (j : ℕ) (hj : j ≤ 5) :
    (J.term j (Q.proj y)).eval φ = (I.term j y).eval (pullLegs P Q φ) := by
  have hJ := FormalInput.numerator_taylor J φ hSJ hMJ hOJ he ht (Q.proj y)
  have he' : inner ℝ (pullLegs P Q φ Leg.pole) (pullLegs P Q φ Leg.pole) = 1 := by
    simpa only [pullLegs] using he
  have ht' (z : Lattice) : inner ℝ (pullLegs P Q φ Leg.pole)
      (pullLegs P Q φ (.out z)) = 0 := by simpa only [pullLegs] using ht (Q.proj z)
  have hI := FormalInput.numerator_taylor I (pullLegs P Q φ) hSI hMI hOI he' ht' y
  -- The Taylor coefficients are given by the same iterated derivatives.
  unfold SigmaModel.FormalInput.term
  rw [(hJ.coeff (j+2) (by omega)).2, (hI.coeff (j+2) (by omega)).2, h]

end SigmaModel.DriftTorusMatch
