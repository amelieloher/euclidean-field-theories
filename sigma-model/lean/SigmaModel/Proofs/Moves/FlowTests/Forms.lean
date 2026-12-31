module

public import SigmaModel.Proofs.Moves.FlowTests.Bond
public import SigmaModel.Proofs.Moves.Caps.DescendingCaps
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Directions of descent for a smooth energy (CompactRegularFlowTests)

P2:L1592. The slope along the projected flow is linear in the direction and the curvature is a
quadratic form, so a negative trace gives a set of directions of positive area.
-/

public section

open SigmaModel.Compact SigmaModel.PairTrace SigmaModel.MoveCaps MeasureTheory
open scoped InnerProductSpace Topology

namespace SigmaModel.CompactRegularFlowTests

variable {X : Type*} [Fintype X] {n : ℕ}

/-- The velocity at time zero is linear in the direction. -/
private noncomputable def velocity (η : X → ℝ) (q : Config X n) :
    Amb n →ₗ[ℝ] (X → Amb n) :=
  LinearMap.pi fun x =>
    { toFun := fun w => η x • (w - ⟪w, (q x : Amb n)⟫_ℝ • (q x : Amb n))
      map_add' := fun a b => by
        rw [inner_add_left]
        module
      map_smul' := fun c a => by
        rw [real_inner_smul_left, RingHom.id_apply]
        module }

/-- The polarization of the acceleration at time zero. -/
private noncomputable def accel (η : X → ℝ) (q : Config X n) (w w' : Amb n) : X → Amb n :=
  fun x => η x ^ 2 • -((1 / 2 : ℝ) • (⟪w, (q x : Amb n)⟫_ℝ • w' + ⟪w', (q x : Amb n)⟫_ℝ • w) +
    (⟪w, w'⟫_ℝ - 2 * ⟪w, (q x : Amb n)⟫_ℝ * ⟪w', (q x : Amb n)⟫_ℝ) • (q x : Amb n))

omit [Fintype X] in
private theorem accel_comm (η : X → ℝ) (q : Config X n) (w w' : Amb n) :
    accel η q w w' = accel η q w' w := by
  funext x
  simp only [accel, real_inner_comm w w']
  module

omit [Fintype X] in
private theorem accel_add (η : X → ℝ) (q : Config X n) (a b w : Amb n) :
    accel η q (a + b) w = accel η q a w + accel η q b w := by
  funext x
  simp only [accel, inner_add_left, Pi.add_apply]
  module

omit [Fintype X] in
private theorem accel_smul (η : X → ℝ) (q : Config X n) (c : ℝ) (a w : Amb n) :
    accel η q (c • a) w = c • accel η q a w := by
  funext x
  simp only [accel, real_inner_smul_left, Pi.smul_apply]
  module

/-- The first two derivatives of an energy along the projected flow. -/
private theorem path_derivs (F : (X → Amb n) → ℝ) (η : X → ℝ) (q : Config X n) (z : Sph n)
    (hF : ContDiffAt ℝ 2 F (fun x => (q x : Amb n))) :
    let f := fun t => F (fun x => projectedFlow (η x) t z (q x))
    deriv f 0 = fderiv ℝ F (fun x => (q x : Amb n)) (velocity η q z) ∧
      deriv (deriv f) 0 =
        fderiv ℝ (fderiv ℝ F) (fun x => (q x : Amb n)) (velocity η q z) (velocity η q z) +
          fderiv ℝ F (fun x => (q x : Amb n)) (accel η q z z) := by
  intro f
  set Φ : ℝ → X → Amb n := fun t x => projectedFlow (η x) t z (q x) with hΦ
  set Φ' : ℝ → X → Amb n := fun t x => η x • field1 (z : Amb n) (Φ t x) with hΦ'
  have h0 : Φ 0 = fun x => (q x : Amb n) := by
    funext x
    exact projectedFlow_zero _ _ _
  have d0 (t : ℝ) : HasDerivAt Φ (Φ' t) t :=
    hasDerivAt_pi.mpr fun x => spin_deriv0 (η x) z (q x) t
  have d1 : HasDerivAt Φ' (accel η q z z) 0 := by
    refine hasDerivAt_pi.mpr fun x => (spin_deriv1 (η x) z (q x) 0).congr_deriv ?_
    have hz : ⟪(z : Amb n), (z : Amb n)⟫_ℝ = 1 := by simp
    simp only [accel, field2, field1, projectedFlow_zero, inner_sub_right, inner_smul_right, hz]
    module
  have hv : Φ' 0 = velocity η q z := by
    funext x
    simp only [hΦ', h0]
    rfl
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 F (Φ t) := by
    have h := hF.eventually (by decide)
    rw [← h0] at h
    exact (d0 0).continuousAt.eventually h
  have hfirst : deriv f =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ F (Φ t) (Φ' t) := by
    filter_upwards [hev] with t ht
    exact (((ht.differentiableAt (by decide)).hasFDerivAt).comp_hasDerivAt t (d0 t)).deriv
  refine ⟨?_, ?_⟩
  · rw [hfirst.self_of_nhds]
    change fderiv ℝ F (Φ 0) (Φ' 0) = _
    rw [hv, h0]
  · rw [hfirst.deriv_eq]
    have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (Φ 0)) (Φ 0) := by
      rw [h0]
      exact ((hF.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
    have h := (h2.comp_hasDerivAt 0 (d0 0)).clm_apply d1
    rw [show deriv (fun t => fderiv ℝ F (Φ t) (Φ' t)) 0 = _ from h.deriv]
    simp only [Function.comp_apply, hv, h0]

/-- The slope is a linear and the curvature a quadratic form of the direction. -/
theorem flow_forms (η : X → ℝ) (B : Config X n → ℝ) (q : Config X n)
    (hB : ContDiffAt ℝ 2 (normalizedExtension B) (fun x => (q x : Amb n))) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (v : Amb n), A.transpose = A ∧
      (∀ z : Sph n, matrixPair A z z = flowSecond η B q z) ∧
      ∀ z : Sph n, ⟪v, (z : Amb n)⟫_ℝ = flowFirst η B q z := by
  set D1 := fderiv ℝ (normalizedExtension B) (fun x => (q x : Amb n)) with hD1
  set D2 := fderiv ℝ (fderiv ℝ (normalizedExtension B)) (fun x => (q x : Amb n)) with hD2
  have hsym : IsSymmSndFDerivAt ℝ (normalizedExtension B) (fun x => (q x : Amb n)) :=
    hB.isSymmSndFDerivAt (by simp)
  set Q : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun w w' => D2 (velocity η q w) (velocity η q w') + D1 (accel η q w w'))
    (fun a b w => by
      simp only [map_add, add_apply, accel_add]
      ring)
    (fun c a w => by
      simp only [map_smul, smul_apply, accel_smul, smul_eq_mul]
      ring)
    (fun w a b => by
      simp only [map_add, accel_comm η q w, accel_add]
      ring)
    (fun c w a => by
      simp only [map_smul, accel_comm η q w, accel_smul, smul_eq_mul]
      ring) with hQ
  have hQs (w w' : Amb n) : Q w w' = Q w' w := by
    simp only [hQ, LinearMap.mk₂_apply]
    rw [accel_comm η q w w', hD2, hsym.eq]
  set e : Fin n → Amb n := fun i => EuclideanSpace.single i 1 with he
  have hsum (z : Amb n) : ∑ i, z i • e i = z := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z
    simpa [he] using h
  refine ⟨fun i j => Q (e i) (e j), WithLp.toLp 2 (fun i => D1 (velocity η q (e i))), ?_, ?_, ?_⟩
  · ext i j
    exact hQs _ _
  · intro z
    have hz : Q z z = flowSecond η B q z := by
      rw [flowSecond, (path_derivs _ η q z hB).2]
      rfl
    rw [← hz]
    conv_rhs => rw [← hsum (z : Amb n)]
    simp only [matrixPair, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  · intro z
    rw [flowFirst, (path_derivs _ η q z hB).1, ← hD1]
    conv_rhs => rw [← hsum (z : Amb n)]
    simp only [map_sum, map_smul, smul_eq_mul, PiLp.inner_apply, Real.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A trace bound and a bound of the directional curvature give measurable downhill caps of
uniformly positive area, at any scale `w` of the energy. -/
theorem flow_caps (n : ℕ) (hn : 3 ≤ n) (M h : ℝ) (hM : 0 < M) (hh : 0 < h) :
    ∃ m : ℝ, 0 < m ∧ ∀ (X : Type) [Fintype X] (B : Config X n → ℝ) (η : X → ℝ)
      (q : Config X n) (w : ℝ), 0 < w →
      ContDiffAt ℝ 2 (normalizedExtension B) (fun x => (q x : Amb n)) →
      (∀ z : Sph n, |flowSecond η B q z| ≤ M * w) →
      flowTrace η B q ≤ -5 * n * (h * w) →
      let good : Set (Sph n) := {z |
        flowFirst η B q z ≤ 0 ∧ flowSecond η B q z ≤ -4 * (h * w)}
      MeasurableSet good ∧ ENNReal.ofReal m ≤ sphUnif n good := by
  obtain ⟨m, hm, hcap⟩ := CompactDescendingCaps.proof n hn M h hh hM
  refine ⟨m, hm, ?_⟩
  intro X _ B η q w hw hB hbound htrace good
  obtain ⟨A, v, hA, hsecond, hfirst⟩ := flow_forms η B q hB
  have hs (z : Sph n) : (∑ i, ∑ j, (z : Amb n) i * (w⁻¹ • A) i j * (z : Amb n) j) =
      w⁻¹ * flowSecond η B q z := by
    rw [← hsecond, matrixPair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    ring
  let e (i : Fin n) : Sph n := ⟨EuclideanSpace.single i 1, by simp⟩
  have hdiag (i : Fin n) : A i i = flowSecond η B q (e i) := by
    rw [← hsecond]
    simp [e, matrixPair, PiLp.single_apply]
  have htr : (∑ i, (w⁻¹ • A) i i) ≤ -5 * n * h := by
    have e : (∑ i, (w⁻¹ • A) i i) = w⁻¹ * flowTrace η B q := by
      have ht : flowTrace η B q = ∑ i, flowSecond η B q (e i) := rfl
      rw [ht, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, hdiag]
    rw [e, inv_mul_le_iff₀ hw]
    exact htrace.trans_eq (by ring)
  have hc := hcap (w⁻¹ • A) v (by rw [Matrix.transpose_smul, hA]) (fun z => by
    rw [hs, abs_mul, abs_inv, abs_of_pos hw, inv_mul_le_iff₀ hw, mul_comm w]
    exact hbound z) htr
  have e : good = {z : Sph n | ⟪v, (z : Amb n)⟫_ℝ ≤ 0 ∧
      (∑ i, ∑ j, (z : Amb n) i * (w⁻¹ • A) i j * (z : Amb n) j) ≤ -4 * h} := by
    ext z
    simp only [good, Set.mem_ofPred_eq, hs, hfirst]
    rw [inv_mul_le_iff₀ hw, show w * (-4 * h) = -4 * (h * w) by ring]
  rw [e]
  exact hc

end SigmaModel.CompactRegularFlowTests
