module

public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Orbit
public import SigmaModel.Proofs.Bg.Sphere.Group.Haar
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Identities
public import SigmaModel.Proofs.Mass.CylinderTop.Top
public import SigmaModel.Proofs.Mass.Cylinder.Spectral
public import SigmaModel.Proofs.Point.Axial.HarmonicIntegral
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The ground-state harmonic diagonal vanishes in PointTailShorten (L7820).
Average the one-spin test over the compact rotation group. -/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix

namespace SigmaModel.PointTailShorten

open Bg Bg.HaarAverage ExcessHilbertSchmidt

private theorem rotation_norm {n : ℕ} (g : Rotation n) (v : Amb n) :
    ‖Matrix.toEuclideanLin g.1 v‖ = ‖v‖ := by
  apply (LinearMap.norm_map_iff_inner_map_map _).2 _ v
  intro x y
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hg := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).1
  change inner ℝ x ((Matrix.toEuclideanLin g.1ᵀ ∘ₗ Matrix.toEuclideanLin g.1) y) = _
  rw [← Matrix.toLpLin_mul_same, hg, Matrix.toLpLin_one, LinearMap.id_apply]

-- The matrix realization of rotations, as in Bg/Forms/HaarAverage/Orbit.lean.
private noncomputable def rotationIsometry {n : ℕ} (g : Rotation n) : Amb n ≃ₗᵢ[ℝ] Amb n where
  toLinearEquiv := LinearEquiv.ofLinearMap (Matrix.toEuclideanLin g.1)
    (Matrix.toEuclideanLin g⁻¹.1)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← rotation_mul_apply, mul_inv_cancel]
      simp [Matrix.toLpLin_one])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← rotation_mul_apply, inv_mul_cancel]
      simp [Matrix.toLpLin_one])
  norm_map' := rotation_norm g

private theorem continuous_rotate {n : ℕ} :
    Continuous (fun z : Rotation n × Sph n => rotate z.1 z.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : Rotation n × Sph n => Matrix.toEuclideanLin z.1.1 (z.2 : Amb n))
  let L₀ : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Amb n →L[ℝ] Amb n) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  let L := L₀.toLinearMap.toContinuousLinearMap
  exact (L.continuous.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
    (continuous_subtype_val.comp continuous_snd)

/-- A continuous weight on a finite spin product, invariant almost everywhere
under every simultaneous orthogonal rotation, pairs to zero with a centered
continuous one-spin test. -/
theorem rotation_weighted_mean_zero {n : ℕ} (hn : 2 ≤ n) {ι : Type*} [Fintype ι]
    (x : ι) (F : Sph n → ℝ) (hF : Continuous F) (hmean : ∫ q, F q ∂sphUnif n = 0)
    (W : C(Config ι n, ℝ))
    (hW : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, (fun q => W (rotConfig g q)) =ᵐ[productUnif ι n] W) :
    ∫ q, F (q x) * W q ∂productUnif ι n = 0 := by
  let G := Rotation n
  let : CompactSpace G := RotationGroupCompact.proof n
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  let : SecondCountableTopology G :=
    TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin n) (Fin n) ℝ) Subtype.val
  obtain ⟨μ, hμ, _, hright, _⟩ := RotationGroup.proof n
  let : IsProbabilityMeasure μ := hμ
  let : μ.IsMulRightInvariant := hright
  let ν := productUnif ι n
  have := isProbabilityMeasure_sphUnif (n := n) (by omega)
  let : IsProbabilityMeasure ν := by unfold ν productUnif; infer_instance
  let f (p : G × Config ι n) := F (rotate p.1 (p.2 x)) * W p.2
  have hf : Continuous f := (hF.comp (continuous_rotate.comp
    (continuous_fst.prodMk ((continuous_apply x).comp continuous_snd)))).mul
      (W.continuous.comp continuous_snd)
  have hfi := hf.integrable_of_hasCompactSupport (μ := μ.prod ν)
    (HasCompactSupport.of_compactSpace _)
  let I := ∫ q, F (q x) * W q ∂ν
  have hI (g : G) : (∫ q, f (g, q) ∂ν) = I := by
    let r := rotationIsometry g
    let T := rotConfig (ι := ι) r
    have hT : MeasurePreserving T ν ν := ProductRotation.proof n (fun _ : ι => r)
    have hcont : Continuous (fun q : Config ι n => F (q x) * W q) :=
      (hF.comp (continuous_apply x)).mul W.continuous
    calc
      _ = ∫ q, F (T q x) * W (T q) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hW r] with q hq
        change W (T q) = W q at hq
        rw [hq]
        rfl
      _ = I := by
        rw [← integral_map hT.measurable.aemeasurable hcont.aestronglyMeasurable, hT.map_eq]
  have hzero (q : Config ι n) : (∫ g, f (g, q) ∂μ) = 0 := by
    have hm := orbit_measurePreserving hn μ (q x)
    change (∫ g, F (rotate g (q x)) * W q ∂μ) = 0
    rw [integral_mul_const, ← integral_map hm.measurable.aemeasurable
      hF.aestronglyMeasurable, hm.map_eq, hmean, zero_mul]
  have hswap := integral_integral_swap (f := fun g q => f (g, q)) hfi
  change (∫ g : G, ∫ q, f (g, q) ∂ν ∂μ) =
    (∫ q, ∫ g : G, f (g, q) ∂μ ∂ν) at hswap
  rw [show (fun g : G => ∫ q, f (g, q) ∂ν) = fun _ => I from funext hI,
    show (fun q : Config ι n => ∫ g : G, f (g, q) ∂μ) = fun _ => 0 from funext hzero] at hswap
  rw [integral_const, show μ.real Set.univ = 1 by
    simp [Measure.real, hμ.measure_univ], one_smul, integral_zero] at hswap
  exact hswap

/-- The scalar harmonic components have zero spherical mean for positive degree. -/
theorem harmonic_component_mean_zero {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l)
    (i : Fin l → Fin n) : ∫ q : Sph n, harmonic l (q : Amb n) i ∂sphUnif n = 0 := by
  obtain ⟨P, c, hp⟩ := Harmonics.proof n l hn
  have heq := (HarmonicDefs.proof n l P c hp).2
  have hmean := (HarmonicIdentities.proof n l hn P c hp).2.2.2.2 (by omega)
  have hcont : Continuous (fun q : Sph n => spinHarmonic P c q) :=
    (HarmonicIdentities.proof n l hn P c hp).1.continuous.comp continuous_subtype_val
  let := isProbabilityMeasure_sphUnif (n := n) (by omega : 0 < n)
  have hi := hcont.integrable_of_hasCompactSupport (μ := sphUnif n)
    (HasCompactSupport.of_compactSpace _)
  simp_rw [← heq]
  rw [← eval_integral_piLp (fun j => hi.eval_piLp j), hmean]
  rfl

/-- The top eigenvector is proportional to any nonzero top eigenvector. -/
theorem top_basis_proportional {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    (v : OperatorL2 (productUnif (Fin w) n)) (hv : ‖v‖ = 1)
    (hev : D.operator v = (‖D.operator‖ : ℂ) • v) :
    ∃ c : ℂ, D.basis D.top = c • v := by
  classical
  let e := D.basis
  let c := e.repr v D.top
  have hcoord (i : D.Index) (hi : i ≠ D.top) : e.repr v i = 0 := by
    have h := MassCylinderProof.diagonal_repr e D.operator D.eigenvalue
      (fun j => (D.isEigenbasis j).2) v i
    rw [hev, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h
    have hmul : ((‖D.operator‖ : ℂ) - (D.eigenvalue i : ℂ)) * e.repr v i = 0 := by
      rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (by
      intro hz
      have heq := Complex.ofReal_inj.mp (sub_eq_zero.mp hz)
      exact hi (D.top_simple i heq.symm))
  have hv' : v = c • e D.top := by
    apply e.repr.injective
    apply lp.ext
    funext i
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = D.top
    · subst i
      simp [c, HilbertBasis.repr_apply_apply, e.orthonormal.norm_eq_one]
    · rw [hcoord i hi, HilbertBasis.repr_apply_apply,
        e.orthonormal.inner_eq_zero hi, mul_zero]
  have hc : c ≠ 0 := by
    intro hz
    simp [hv', hz] at hv
  refine ⟨c⁻¹, ?_⟩
  rw [hv', smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- A positive-degree harmonic insertion has zero top-top matrix element. -/
theorem harmonic_top_zero {n w : ℕ} {β : ℝ} (hn : 3 ≤ n) (hβ : 0 < β)
    (hw : 3 ≤ w) (D : CountSpectrum n β w) (l : ℕ) (hl : 1 ≤ l)
    (i : Fin l → Fin n) (j : Fin w)
    (M : OperatorL2 (productUnif (Fin w) n) →L[ℂ] OperatorL2 (productUnif (Fin w) n))
    (hM : ∀ v, M v =ᵐ[productUnif (Fin w) n] fun q =>
      (harmonic l (q j : Amb n) i : ℂ) * v q) :
    ⟪D.basis D.top, M (D.basis D.top)⟫_ℂ = 0 := by
  obtain ⟨ψ, ⟨_, v, hv, hvn, hev⟩, hψ⟩ :=
    (MassCylinderTop.proof n hn β hβ w hw D).1
  obtain ⟨c, hc⟩ := top_basis_proportional D v hvn hev
  have hmean := rotation_weighted_mean_zero (by omega : 2 ≤ n) j
    (fun q => harmonic l (q : Amb n) i)
    ((PiLp.continuous_apply 2 _ i).comp (PointAxial.harmonic_sphere (by omega : 2 ≤ n)).1)
    (harmonic_component_mean_zero (by omega : 2 ≤ n) hl i) (ψ ^ 2)
    (fun g => (hψ g).mono fun q hq => by simp only [ContinuousMap.pow_apply, hq])
  have hz : ⟪v, M v⟫_ℂ = 0 := by
    rw [L2.inner_def]
    have he : (fun q => inner ℂ (v q) (M v q)) =ᵐ[productUnif (Fin w) n]
        fun q => ((harmonic l (q j : Amb n) i * ψ q ^ 2 : ℝ) : ℂ) := by
      filter_upwards [hv, hM v] with q hq hm
      change M v q = _ at hm
      rw [hm, hq, RCLike.inner_apply, Complex.conj_ofReal]
      push_cast
      ring
    rw [integral_congr_ae he, integral_complex_ofReal]
    change (↑(∫ q, harmonic l (q j : Amb n) i * ψ q ^ 2 ∂productUnif (Fin w) n) :
      ℂ) = 0
    rw [show (∫ q, harmonic l (q j : Amb n) i * ψ q ^ 2 ∂productUnif (Fin w) n) = 0
      from hmean, Complex.ofReal_zero]
  rw [hc, map_smul, inner_smul_left, inner_smul_right, hz, mul_zero, mul_zero]

end SigmaModel.PointTailShorten
