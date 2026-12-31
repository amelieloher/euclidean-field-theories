module

public import SigmaModel.Proofs.Drift.MapMatching.RawLocal
import all SigmaModel.Proofs.Drift.MapMatching.VertexFamily
import SigmaModel.Proofs.Drift.MapMatching.TensorAlgebra
import SigmaModel.Proofs.Drift.FiniteSide.PolyCoefficients
import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Exact folded energy derivatives, L2182–L2192

The finite chart polynomial coefficient is the sum over projected
patterns. Its derivative is the fold of the plane derivative tensor.
-/

public section

namespace SigmaModel.DriftMapMatching

noncomputable section

variable {X : Type} [AddCommGroup X] [Fintype X]

@[expose] def finiteRawKinetic {d : ℕ} (P : Periods X) (κ : Lattice → ℝ) (u : X → Amb d) :=
  vertexFamilyEnergy P κ kineticLabels kineticVertex u

@[expose] def finiteRawPoly {d : ℕ} (P : Periods X) (a : PolyCoef) (p : ℕ × ℕ)
    (g : Bool × Bool × Bool) (u : X → Amb d) :=
  vertexFamilyEnergy P (a p.1 p.2) (polyLabels g) polyVertex u

@[expose] def finiteRawCompensation {d : ℕ} (P : Periods X) (a : PolyCoef)
    (p : ℕ × ℕ) (u : X → Amb d) :=
  vertexFamilyEnergy P (fun _ : Unit => affineSubtractionCoeff a p)
    (fun _ => compensationLabels) compensatingVertex u

@[expose] def finiteRawPolynomialFamily {d : ℕ} (P : Periods X) (a : PolyCoef)
    (p : ℕ × ℕ) (u : X → Amb d) : ℝ :=
  (1/8 : ℝ) * (∑ g : Bool × Bool × Bool, finiteRawPoly P a p g u) -
    finiteRawCompensation P a p u

@[expose] def finiteRawEnergyCoeff {d : ℕ} (P : Periods X) (κ : Lattice → ℝ)
    (a : PolyCoef) (j : ℕ) (u : X → Amb d) : ℝ :=
  (if j = 0 then finiteRawKinetic P κ u else 0) +
    ∑ p ∈ polyOrders.filter (fun p => 1 + p.1 - p.2 = j), finiteRawPolynomialFamily P a p u

private theorem vertexFamilyEnergy_smooth {d : ℕ} {R J : Type} [Fintype J] [DecidableEq J]
    (P : Periods X) (a : R → ℝ) (η : R → J → Lattice) (f : (J → Amb d) → ℝ)
    {n : ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (vertexFamilyEnergy P a η f) := by
  unfold vertexFamilyEnergy
  apply ContDiff.sum
  intro l _
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro o _
  exact hf.comp (contDiff_pi.mpr fun j =>
    (ContinuousLinearMap.proj (o+l j) : (X → Amb d) →L[ℝ] Amb d).contDiff)

theorem finiteRawKinetic_smooth {d : ℕ} (P : Periods X) (κ : Lattice → ℝ) {n : ℕ∞} :
    ContDiff ℝ n (finiteRawKinetic (d := d) P κ) :=
  vertexFamilyEnergy_smooth _ _ _ _ kineticVertex_smooth

theorem finiteRawPoly_smooth {d : ℕ} (P : Periods X) (a : PolyCoef) (p : ℕ × ℕ)
    (g : Bool × Bool × Bool) {n : ℕ∞} : ContDiff ℝ n (finiteRawPoly (d := d) P a p g) :=
  vertexFamilyEnergy_smooth _ _ _ _ polyVertex_smooth

theorem finiteRawCompensation_smooth {d : ℕ} (P : Periods X) (a : PolyCoef) (p : ℕ × ℕ)
    {n : ℕ∞} : ContDiff ℝ n (finiteRawCompensation (d := d) P a p) :=
  vertexFamilyEnergy_smooth P (fun _ : Unit => affineSubtractionCoeff a p)
    (fun _ => compensationLabels) compensatingVertex compensatingVertex_smooth

theorem finiteRawPolynomialFamily_smooth {d : ℕ} (P : Periods X) (a : PolyCoef) (p : ℕ × ℕ)
    {n : ℕ∞} : ContDiff ℝ n (finiteRawPolynomialFamily (d := d) P a p) :=
  (contDiff_const.mul (ContDiff.sum fun g _ => finiteRawPoly_smooth P a p g)).sub
    (finiteRawCompensation_smooth P a p)

theorem finiteRawEnergyCoeff_smooth {d : ℕ} (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef)
    (j : ℕ) {n : ℕ∞} : ContDiff ℝ n (finiteRawEnergyCoeff (d := d) P κ a j) := by
  unfold finiteRawEnergyCoeff
  apply ContDiff.add
  · split_ifs
    · exact finiteRawKinetic_smooth _ _
    · exact contDiff_const
  · exact ContDiff.sum (fun p _ => finiteRawPolynomialFamily_smooth _ _ _)

variable [DecidableEq X]

theorem finiteRawPolynomialFamily_jet {d m : ℕ} (P : Periods X)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    {p : ℕ × ℕ} (hp : p ∈ polyOrders) {h : ℝ} (hh : 0 < h) (hr : 2*h ≤ σ p.1 p.2)
    (I : Fin (m+1) → X) (w : Fin (m+1) → Amb d) :
    driftDerivative (finiteRawPolynomialFamily P a p) I w =
      driftFoldTensor P (rawPolynomialFamily a p) I w := by
  have hPoly (g : Bool × Bool × Bool) :
      driftDerivative (finiteRawPoly P a p g) I w =
        driftFoldTensor P (rawPoly a p g) I w :=
    vertexFamilyEnergy_jet P _ (DriftFiniteSide.poly_coef_summable ha p hp).1 _ _
      polyVertex_smooth I w
  have hComp : driftDerivative (finiteRawCompensation P a p) I w =
      driftFoldTensor P (rawCompensation a p) I w :=
    vertexFamilyEnergy_jet P _ Summable.of_finite _ _ compensatingVertex_smooth I w
  have hS : ContDiffAt ℝ (m+1 : ℕ) (fun u : X → Amb d => ∑ g, finiteRawPoly P a p g u) 0 :=
    ContDiffAt.sum fun g _ => (finiteRawPoly_smooth P a p g).contDiffAt
  have hC : ContDiffAt ℝ (m+1 : ℕ) (finiteRawCompensation (d := d) P a p) 0 :=
    (finiteRawCompensation_smooth P a p).contDiffAt
  unfold rawPolynomialFamily
  rw [fold_local_add P hh
    (local_smul (local_sum Finset.univ (rawPoly a p) (fun g _ => rawPoly_local ha hp hh.le hr g)) _)
    (local_smul (rawCompensation_local a p hh.le) _),
    fold_local_smul, fold_local_smul,
    fold_local_sum P Finset.univ (rawPoly a p) hh (fun g _ => rawPoly_local ha hp hh.le hr g)]
  unfold finiteRawPolynomialFamily driftDerivative
  change iteratedFDeriv ℝ (m+1) ((fun u => (1/8 : ℝ) * ∑ g, finiteRawPoly P a p g u) -
    finiteRawCompensation P a p) 0 _ = _
  have hS' : ContDiffAt ℝ (m+1 : ℕ) (fun u : X → Amb d =>
      (1/8 : ℝ) * ∑ g, finiteRawPoly P a p g u) 0 := contDiffAt_const.mul hS
  rw [iteratedFDeriv_sub_apply hS' hC, sub_apply]
  change iteratedFDeriv ℝ (m+1) (fun u => (1/8 : ℝ) • ∑ g, finiteRawPoly P a p g u) 0 _ -
    iteratedFDeriv ℝ (m+1) (finiteRawCompensation P a p) 0 _ = _
  rw [iteratedFDeriv_const_smul_apply' hS, smul_apply, smul_eq_mul, iteratedFDeriv_fun_sum_apply
    (fun g _ => (finiteRawPoly_smooth P a p g).contDiffAt), sum_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  change (1/8 : ℝ) * ∑ g, driftDerivative (finiteRawPoly P a p g) I w -
    driftDerivative (finiteRawCompensation P a p) I w = _
  simp only [hPoly, hComp]
  ring

theorem finiteRawEnergyCoeff_jet {d m : ℕ} (P : Periods X)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    {h : ℝ} (hh : 0 < h) (hr : h ≤ F.rate) (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2)
    (j : ℕ) (I : Fin (m+1) → X) (w : Fin (m+1) → Amb d) :
    driftDerivative (finiteRawEnergyCoeff P κ a j) I w =
      driftFoldTensor P (rawEnergyTensor κ a j) I w := by
  have hk : Summable (fun z => |κ z|) :=
    FreeStep.summable_abs_of_decay F.rate_pos.le hκ.decay
  have hK : driftDerivative (finiteRawKinetic P κ) I w =
      driftFoldTensor P (rawKinetic κ) I w :=
    vertexFamilyEnergy_jet P _ hk _ _ kineticVertex_smooth I w
  have hp (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      driftDerivative (finiteRawPolynomialFamily P a p) I w =
        driftFoldTensor P (rawPolynomialFamily a p) I w :=
    finiteRawPolynomialFamily_jet P ha hp hh (hσ p hp) I w
  let s := polyOrders.filter (fun p => 1 + p.1 - p.2 = j)
  have hL (p : ℕ × ℕ) (hp : p ∈ s) : IsDriftTensor h
      (rawPolynomialFamily (d := d) (m := m) a p) :=
    rawPolynomialFamily_local ha (Finset.mem_filter.mp hp).1 hh.le
      (hσ p (Finset.mem_filter.mp hp).1)
  have hSmooth : ContDiffAt ℝ (m+1 : ℕ) (fun u : X → Amb d =>
      ∑ p ∈ s, finiteRawPolynomialFamily P a p u) 0 :=
    ContDiffAt.sum fun p _ => (finiteRawPolynomialFamily_smooth P a p).contDiffAt
  unfold finiteRawEnergyCoeff rawEnergyTensor
  change driftDerivative (fun u =>
    (if j = 0 then finiteRawKinetic P κ u else 0) +
      ∑ p ∈ s, finiteRawPolynomialFamily P a p u) I w =
    driftFoldTensor P ((if j = 0 then rawKinetic κ else 0) + ∑ p ∈ s, rawPolynomialFamily a p) I w
  by_cases hj : j = 0
  · simp only [hj, ite_true]
    rw [fold_local_add P hh (rawKinetic_local hκ hh.le hr) (local_sum s _ hL),
      fold_local_sum P s _ hh hL]
    unfold driftDerivative
    change iteratedFDeriv ℝ (m+1) (finiteRawKinetic P κ +
      fun u => ∑ p ∈ s, finiteRawPolynomialFamily P a p u) 0 _ = _
    rw [iteratedFDeriv_add_apply (finiteRawKinetic_smooth P κ).contDiffAt hSmooth, add_apply,
      iteratedFDeriv_fun_sum_apply (fun p _ => (finiteRawPolynomialFamily_smooth P a p).contDiffAt),
      sum_apply]
    change driftDerivative (finiteRawKinetic P κ) I w +
      ∑ p ∈ s, driftDerivative (finiteRawPolynomialFamily P a p) I w = _
    rw [hK]
    simp only [Pi.add_apply, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun p hp' => hp p (Finset.mem_filter.mp hp').1
  · simp only [hj, ite_false, zero_add]
    rw [fold_local_sum P s _ hh hL]
    unfold driftDerivative
    rw [iteratedFDeriv_fun_sum_apply
      (fun p _ => (finiteRawPolynomialFamily_smooth P a p).contDiffAt), sum_apply]
    change (∑ p ∈ s, driftDerivative (finiteRawPolynomialFamily P a p) I w) = _
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun p hp' => hp p (Finset.mem_filter.mp hp').1

end
end SigmaModel.DriftMapMatching
