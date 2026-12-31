module

public import SigmaModel.Defs.Range.Bonds
public import SigmaModel.Proofs.FieldLimit.DriftPatch.Generator
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame
import all SigmaModel.Proofs.Bg.Process.Torus.Existence

/-! Rotation integration by parts for linear and quadratic bond observables,
P2:L6427–6432. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.BondDerivatives

open Bg FieldDriftPatchAux

noncomputable section

variable {R n : ℕ} [NeZero R]

local notation "State" => Config (Site R R) n
local notation "Ambient" => Site R R → Amb n

/-- Linear ambient extension of a spin array. -/
def spinArray (β : ℝ) (f : Site R R → ℝ) : Ambient →L[ℝ] Amb n :=
  √β • ∑ x, f x • ContinuousLinearMap.proj x

theorem spinArray_apply (β : ℝ) (f : Site R R → ℝ) (v : Ambient) :
    spinArray β f v = √β • ∑ x, f x • v x := by simp [spinArray]

theorem spinArray_site (β : ℝ) (f : Site R R → ℝ) (v : Ambient)
    (x : Site R R) (A : Amb n →L[ℝ] Amb n) :
    spinArray β f (siteGenerator x A v) = (√β * f x) • A (v x) := by
  rw [spinArray_apply]
  simp [siteGenerator, Pi.single_apply, smul_smul]

theorem rotation_pair (hn : 0 < n)
    (μ : Measure State) [IsFiniteMeasure μ] (β : ℝ) (hμ : μ = torusLaw β R R n)
    (F H : Ambient → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    (∫ q, (-spinDiffusionGen (torusPotential β R n) F (ambient q)) * H (ambient q) ∂μ) =
      ∫ q, ∑ x, ∑ a : RotPlane n, rotDeriv x (planeGenerator a) F (ambient q) *
        rotDeriv x (planeGenerator a) H (ambient q) ∂μ := by
  have hLaw : μ = spinEnergyLaw (torusPotential β R n) := by
    rw [hμ]
    unfold torusLaw spinEnergyLaw
    congr 2
    funext q
    rw [show ambientConfig q = ambient q from rfl, torusPotential_eq]
  let : IsFiniteMeasure (spinEnergyLaw (torusPotential β R n)) := hLaw ▸ ‹IsFiniteMeasure μ›
  rw [hLaw]
  have hc := TorusProcessExists.generator_pairing hn (torusPotential_smooth β R n)
    hF (Complex.ofRealCLM.contDiff.comp hH)
  have hrot (x : Site R R) (a : RotPlane n) (q : State) :
      rotDeriv x (planeGenerator a) (fun v => (H v : ℂ)) (ambient q) =
        ↑(rotDeriv x (planeGenerator a) H (ambient q)) := by
    unfold rotDeriv
    rw [show (fun v => (H v : ℂ)) = Complex.ofRealCLM ∘ H from rfl,
      fderiv_comp _ (Complex.ofRealCLM.differentiableAt)
        (hH.differentiable (by simp) _)]
    simp
  simp only [show (Complex.ofRealCLM : ℝ → ℂ) ∘ H = (fun v => (H v : ℂ)) from rfl,
    show (ambientConfig : State → Ambient) = ambient from rfl, hrot,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum] at hc
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at hc
  exact hc.symm

theorem rot_linear (L : Ambient →L[ℝ] ℝ)
    (x : Site R R) (A : Amb n →L[ℝ] Amb n) (v : Ambient) :
    rotDeriv x A L v = L (siteGenerator x A v) := by
  simp [rotDeriv]

theorem rot_quad (L : Ambient →L[ℝ] Amb n) (c : ℝ)
    (x : Site R R) (A : Amb n →L[ℝ] Amb n) (v : Ambient) :
    rotDeriv x A (fun w => ‖L w‖ ^ 2 - c) v =
      2 * ⟪L v, L (siteGenerator x A v)⟫_ℝ := by
  unfold rotDeriv
  rw [fderiv_sub_const, L.hasFDerivAt.norm_sq.fderiv]
  simp

theorem plane_inner_sum (q : Sph n) (u v : Amb n) :
    (∑ a : RotPlane n, ⟪u, planeGenerator a q⟫_ℝ * ⟪v, planeGenerator a q⟫_ℝ) =
      ⟪u, spinProj q v⟫_ℝ := by
  rw [← (SphereCalculus.proof.{0} n q).1 v, inner_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [real_inner_smul_right, real_inner_comm (planeGenerator a q) v, mul_comm]

theorem quad_rotation_pair (β : ℝ) (hβ : 0 ≤ β)
    (f g : Site R R → ℝ) (q : State) (c₁ c₂ : ℝ) :
    (∑ x, ∑ a : RotPlane n,
      rotDeriv x (planeGenerator a) (fun w => ‖spinArray β g w‖ ^ 2 - c₁) (ambient q) *
      rotDeriv x (planeGenerator a) (fun w => ‖spinArray β f w‖ ^ 2 - c₂) (ambient q)) =
      4 * β * ∑ x, g x * f x *
        ⟪relaxBondV β g q, spinProj (q x : Amb n) (relaxBondV β f q)⟫_ℝ := by
  simp only [rot_quad, spinArray_site, real_inner_smul_right]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have he (a : RotPlane n) :
      2 * (√β * g x * ⟪spinArray β g (ambient q), planeGenerator a (q x)⟫_ℝ) *
        (2 * (√β * f x * ⟪spinArray β f (ambient q), planeGenerator a (q x)⟫_ℝ)) =
      (4 * β * (g x * f x)) *
        (⟪spinArray β g (ambient q), planeGenerator a (q x)⟫_ℝ *
          ⟪spinArray β f (ambient q), planeGenerator a (q x)⟫_ℝ) := by
    calc
      _ = (√β ^ 2) * 4 * (g x * f x) *
          (⟪spinArray β g (ambient q), planeGenerator a (q x)⟫_ℝ *
            ⟪spinArray β f (ambient q), planeGenerator a (q x)⟫_ℝ) := by ring
      _ = _ := by rw [Real.sq_sqrt hβ]; ring
  simp_rw [ambient, he, ← Finset.mul_sum, plane_inner_sum]
  simp only [spinArray_apply, relaxBondV, ambient]
  ring

/-- Positive nearest-neighbour Laplacian acting on the ambient spin field. -/
def spinDelta (v : Ambient) (x : Site R R) : Amb n :=
  ∑ i : Fin 2, (v x - v (x + step R R i) + (v x - v (x - step R R i)))

/-- Radial part of the drift correction. -/
@[expose] def radialCorrection (β : ℝ) (q : State) (x : Site R R) : Amb n :=
  (((n : ℝ) - 1) / β -
    (∑ i : Fin 2, (‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2 +
      ‖(q x : Amb n) - (q (x - step R R i) : Amb n)‖ ^ 2)) / 2) • (q x : Amb n)

theorem spinDelta_pair (f : Site R R → ℝ) (v : Ambient) :
    (∑ x, f x • spinDelta v x) = ∑ x, (4 * (f x - relaxBondAverage f x)) • v x := by
  have shift (e : Site R R) :
      (∑ x, f x • v (x + e)) = ∑ x, f (x - e) • v x := by
    rw [← Equiv.sum_comp (Equiv.addRight (-e))]
    change ∑ x, f (x + -e) • v (x + -e + e) = _
    simp [sub_eq_add_neg]
  have shift' (e : Site R R) :
      (∑ x, f x • v (x - e)) = ∑ x, f (x + e) • v x := by
    simpa only [← sub_eq_add_neg, sub_neg_eq_add] using shift (-e)
  simp only [spinDelta, relaxBondAverage, Fin.sum_univ_two, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [shift, shift, shift', shift']
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  module

omit [NeZero R] in
theorem spinDelta_projection (β : ℝ) (hβ : β ≠ 0) (q : State) (x : Site R R) :
    ((n : ℝ) - 1) • (q x : Amb n) + β • spinProj (q x : Amb n) (spinDelta (ambient q) x) =
      β • (spinDelta (ambient q) x + radialCorrection β q x) := by
  have hi (y : Site R R) :
      ⟪(q x : Amb n), (q x : Amb n) - (q y : Amb n)⟫_ℝ =
        ‖(q x : Amb n) - (q y : Amb n)‖ ^ 2 / 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    ring
  have he : ⟪(q x : Amb n), spinDelta (ambient q) x⟫_ℝ =
      (∑ i : Fin 2, (‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2 +
        ‖(q x : Amb n) - (q (x - step R R i) : Amb n)‖ ^ 2)) / 2 := by
    simp only [spinDelta, inner_sum, inner_add_right, ambient, hi, add_div, Finset.sum_div]
  rw [spinProj, he, radialCorrection]
  simp only [smul_add, smul_sub, smul_smul]
  have h : β * (((n : ℝ) - 1) / β -
      (∑ i : Fin 2, (‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2 +
        ‖(q x : Amb n) - (q (x - step R R i) : Amb n)‖ ^ 2)) / 2) =
      (n : ℝ) - 1 - β *
      ((∑ i : Fin 2, (‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2 +
        ‖(q x : Amb n) - (q (x - step R R i) : Amb n)‖ ^ 2)) / 2) := by field_simp
  rw [h]
  module

/-- The scaled generator acting on a linear spin observable. -/
@[expose] def linearDrift (β : ℝ) (f : Site R R → ℝ) (q : State) : Amb n :=
  relaxBondV β (fun x => 4 * (f x - relaxBondAverage f x)) q +
    √β • ∑ x, f x • radialCorrection β q x

theorem linear_generator (β : ℝ) (hβ : 0 < β) (f : Site R R → ℝ) (q : State)
    (L : Amb n →L[ℝ] ℝ) :
    -spinDiffusionGen (torusPotential β R n) (L.comp (spinArray β f)) (ambient q) =
      β * L (linearDrift β f q) := by
  let A := L.comp (spinArray β f)
  have hrot (x : Site R R) (a : RotPlane n) :
      rotDeriv x (planeGenerator a) A = A.comp (siteGenerator x (planeGenerator a)) := by
    funext v
    exact rot_linear A x _ v
  have hscore (x : Site R R) (a : RotPlane n) :
      rotDeriv x (planeGenerator a) (torusPotential β R n) (ambient q) =
        β * ⟪spinDelta (ambient q) x, planeGenerator a (q x)⟫_ℝ := by
    rw [torusPotential_score, spinDelta, sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_add_left]; rfl
  change -spinDiffusionGen (torusPotential β R n) A (ambient q) = _
  simp only [spinDiffusionGen, freeSpinGen, hrot, rot_linear, hscore, neg_sub,
    ContinuousLinearMap.comp_apply, A, spinArray_site]
  have hsec (x : Site R R) (a : RotPlane n) :
      (siteGenerator x (planeGenerator a) (ambient q)) x = planeGenerator a (q x) := by
    simp [siteGenerator, ambient]
  simp_rw [hsec, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib]
  have hx (x : Site R R) :
      (∑ a : RotPlane n,
        ((β * ⟪spinDelta (ambient q) x, planeGenerator a (q x)⟫_ℝ) *
          (√β * f x * L (planeGenerator a (q x))) -
        (√β * f x * L (planeGenerator a (planeGenerator a (q x)))))) =
        (√β * f x) * L (((n : ℝ) - 1) • (q x : Amb n) +
          β • spinProj (q x : Amb n) (spinDelta (ambient q) x)) := by
    rw [Finset.sum_sub_distrib]
    have e (a : RotPlane n) :
        β * ⟪spinDelta (ambient q) x, planeGenerator a (q x)⟫_ℝ *
          (√β * f x * L (planeGenerator a (q x))) =
        (√β * f x * β) *
          L (⟪planeGenerator a (q x), spinDelta (ambient q) x⟫_ℝ •
            planeGenerator a (q x)) := by
      rw [map_smul, smul_eq_mul, real_inner_comm (spinDelta (ambient q) x)]
      ring
    simp_rw [e, ← Finset.mul_sum, ← map_sum, Harmonics.sum_plane_squares,
      (SphereCalculus.proof.{0} n (q x)).1, map_add, map_smul, smul_eq_mul]
    ring
  change (∑ x, ∑ a : RotPlane n,
    ((β * ⟪spinDelta (ambient q) x, planeGenerator a (q x)⟫_ℝ) *
      (√β * f x * L (planeGenerator a (q x))) -
      (√β * f x * L (planeGenerator a (planeGenerator a (q x)))))) = _
  simp_rw [hx, spinDelta_projection β hβ.ne', map_smul, smul_eq_mul]
  unfold linearDrift relaxBondV
  simp only [map_add, map_smul, smul_eq_mul, map_sum]
  have hh := congrArg L (spinDelta_pair f (ambient q))
  simp only [map_sum, map_smul, smul_eq_mul, ambient] at hh
  simp only [mul_add, Finset.sum_add_distrib]
  have he (a b : ℝ) : √β * a * (β * b) = (β * √β) * (a * b) := by ring
  simp_rw [he, ← Finset.mul_sum, hh]
  ring

private theorem plane_norm_sum (q : Sph n) :
    (∑ a : RotPlane n, ‖planeGenerator a q‖ ^ 2) = (n : ℝ) - 1 := by
  calc
    _ = -(∑ a : RotPlane n, ⟪(q : Amb n), planeGenerator a (planeGenerator a q)⟫_ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← real_inner_self_eq_norm_sq, Harmonics.plane_skew]
    _ = _ := by
      rw [← inner_sum, Harmonics.sum_plane_squares, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      ring

theorem linear_pairing (hn : 0 < n) (β : ℝ) (hβ : 0 < β)
    (μ : Measure State) [IsProbabilityMeasure μ] (hμ : μ = torusLaw β R R n)
    (f g : Site R R → ℝ) :
    (∫ q, ⟪relaxBondV β g q, linearDrift β f q⟫_ℝ ∂μ) =
      ((n : ℝ) - 1) * ∑ x, g x * f x := by
  let F (i : Fin n) := (EuclideanSpace.proj i).comp (spinArray β f)
  let G (i : Fin n) := (EuclideanSpace.proj i).comp (spinArray β g)
  have hh (i : Fin n) := rotation_pair hn μ β hμ (F i) (G i)
    (F i).contDiff (G i).contDiff
  have hsum (q : State) :
      (∑ i : Fin n, -spinDiffusionGen (torusPotential β R n) (F i) (ambient q) *
        G i (ambient q)) = β * ⟪relaxBondV β g q, linearDrift β f q⟫_ℝ := by
    simp only [F, G, linear_generator β hβ, ContinuousLinearMap.comp_apply,
      spinArray_apply, relaxBondV, ambient, mul_assoc,
      ← Finset.mul_sum, PiLp.inner_apply, Real.inner_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change linearDrift β f q i * (√β • ∑ x, g x • (q x : Amb n)) i =
      _
    exact mul_comm _ _
  have hsumR (q : State) :
      (∑ i : Fin n, ∑ x, ∑ a : RotPlane n,
        rotDeriv x (planeGenerator a) (F i) (ambient q) *
          rotDeriv x (planeGenerator a) (G i) (ambient q)) =
      β * ((n : ℝ) - 1) * ∑ x, g x * f x := by
    rw [Finset.sum_comm]
    have he (x : Site R R) :
        (∑ i : Fin n, ∑ a : RotPlane n,
          rotDeriv x (planeGenerator a) (F i) (ambient q) *
            rotDeriv x (planeGenerator a) (G i) (ambient q)) =
          β * ((n : ℝ) - 1) * (g x * f x) := by
      rw [Finset.sum_comm]
      have ha (a : RotPlane n) :
          (∑ i : Fin n, rotDeriv x (planeGenerator a) (F i) (ambient q) *
            rotDeriv x (planeGenerator a) (G i) (ambient q)) =
            β * (g x * f x) * ‖planeGenerator a (q x)‖ ^ 2 := by
        simp only [F, G, rot_linear, ContinuousLinearMap.comp_apply, spinArray_site,
          map_smul, smul_eq_mul, ambient]
        change (∑ i : Fin n, (√β * f x * planeGenerator a (q x) i) *
          (√β * g x * planeGenerator a (q x) i)) = _
        have he (i : Fin n) :
            (√β * f x * planeGenerator a (q x) i) *
              (√β * g x * planeGenerator a (q x) i) =
            (√β ^ 2 * (g x * f x)) *
              (planeGenerator a (q x) i * planeGenerator a (q x) i) := by ring
        simp_rw [he, ← Finset.mul_sum, Real.sq_sqrt hβ.le]
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        congr 1
      simp_rw [ha, ← Finset.mul_sum, plane_norm_sum]
      ring
    simp_rw [he, ← Finset.mul_sum]
  have hL (i : Fin n) : Continuous (fun q : State =>
      -spinDiffusionGen (torusPotential β R n) (F i) (ambient q) * G i (ambient q)) :=
    ((FieldReverse.generator_smooth (torusPotential_smooth β R n) (F i).contDiff
      ).continuous.neg.comp TorusProcessExists.continuous_ambientConfig).mul
        ((G i).continuous.comp TorusProcessExists.continuous_ambientConfig)
  have hR (i : Fin n) : Continuous (fun q : State => ∑ x, ∑ a : RotPlane n,
      rotDeriv x (planeGenerator a) (F i) (ambient q) *
        rotDeriv x (planeGenerator a) (G i) (ambient q)) := by
    apply continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun a _ => ?_
    exact ((TorusProcessExists.rotation_smooth (F i).contDiff x _).continuous.comp
      TorusProcessExists.continuous_ambientConfig).mul
      ((TorusProcessExists.rotation_smooth (G i).contDiff x _).continuous.comp
        TorusProcessExists.continuous_ambientConfig)
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hh i)
  rw [← integral_finsetSum _ (fun i _ => (hL i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),
    ← integral_finsetSum _ (fun i _ => (hR i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))] at h
  simp_rw [hsum, hsumR] at h
  rw [integral_const_mul, integral_const, probReal_univ, one_smul] at h
  exact mul_left_cancel₀ hβ.ne' (by linarith only [h])


theorem bondW_ae_real (μ : Measure State) [IsProbabilityMeasure μ] (β : ℝ)
    (f : Site R R → ℝ) :
    relaxBondW μ β f =ᵐ[μ] fun q =>
      ((‖relaxBondV β f q‖ ^ 2 - ∫ η, ‖relaxBondV β f η‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  unfold relaxBondW
  filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℂ (relaxBondEnergy β f))
    (Lp.const 2 μ (∫ q, relaxBondEnergy β f q ∂μ)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (relaxBondEnergy (n := n) β f),
    Lp.coeFn_const 2 μ (∫ q, relaxBondEnergy β f q ∂μ)] with q hq h₁ h₂
  rw [hq, Pi.sub_apply, h₁, h₂]
  simp only [relaxBondEnergy, ContinuousMap.coe_mk, Function.const_apply,
    integral_complex_ofReal, Complex.ofReal_sub]

theorem quadratic_pairing (hn : 0 < n) (β : ℝ) (hβ : 0 < β)
    (μ : Measure State) [IsProbabilityMeasure μ] (hμ : μ = torusLaw β R R n)
    (hG : Spectrum.IsClosedGraph (gradGraph μ))
    (f g : Site R R → ℝ) (h : FunL2 μ)
    (hh : Spectrum.IsGenerator (gradGraph μ) (relaxBondW μ β g) h) :
    (⟪h, relaxBondW μ β f⟫_ℂ).re =
      4 * β * (∫ q, ∑ x, g x * f x *
        ⟪relaxBondV β g q, spinProj (q x : Amb n) (relaxBondV β f q)⟫_ℝ ∂μ) := by
  have hLaw : μ = spinEnergyLaw (torusPotential β R n) := by
    rw [hμ]
    unfold torusLaw spinEnergyLaw
    congr 2
    funext q
    rw [show ambientConfig q = ambient q from rfl, torusPotential_eq]
  let c (f : Site R R → ℝ) := ∫ q, ‖relaxBondV β f q‖ ^ 2 ∂μ
  let F (f : Site R R → ℝ) := fun v : Ambient => ‖spinArray β f v‖ ^ 2 - c f
  have hF (f : Site R R → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (F f) :=
    ((spinArray β f).contDiff.norm_sq ℝ).sub contDiff_const
  obtain ⟨u, v, hvgen, hu, hv⟩ := FieldCouplingProof.real_test_generator hn
    (torusPotential β R n) (torusPotential_smooth β R n) μ hLaw (F g) (hF g)
  have hu' : u = relaxBondW μ β g := by
    apply Lp.ext
    refine hu.trans ?_
    apply Filter.EventuallyEq.symm
    filter_upwards [bondW_ae_real μ β g] with q hq
    rw [hq]
    simp [F, c, spinArray_apply, relaxBondV, ambient]
  rw [hu'] at hvgen
  have hv' := FieldCouplingProof.generator_value_unique hG hh hvgen
  rw [hv', L2.inner_def]
  have he : (fun q => ⟪v q, (relaxBondW μ β f) q⟫_ℂ) =ᵐ[μ] fun q =>
      ((-spinDiffusionGen (torusPotential β R n) (F g) (ambient q) * F f (ambient q) : ℝ) :
        ℂ) := by
    filter_upwards [hv, bondW_ae_real μ β f] with q hq hq'
    rw [hq, hq']
    have hval : F f (ambient q) =
        ‖relaxBondV β f q‖ ^ 2 - ∫ η, ‖relaxBondV β f η‖ ^ 2 ∂μ := by
      simp only [F, c, spinArray_apply, relaxBondV, ambient]
    rw [← hval]
    simp only [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    ring
  rw [integral_congr_ae he, integral_complex_ofReal, Complex.ofReal_re,
    rotation_pair hn μ β hμ _ _ (hF g) (hF f)]
  simp only [F, quad_rotation_pair β hβ.le, integral_const_mul]


end

end SigmaModel.BondDerivatives

