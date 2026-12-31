module

public import Phi44.Proofs.P1.MobLim.Fourier
public import Phi44.Proofs.P1.MobLim.ShiftGraph

/-!
# Complexification of lattice operators

The slow form is real. Its bounded compression acts on complex Fourier
coordinates by complexification with the same operator norm.
-/

open scoped ENNReal

namespace Phi44.Proofs.MobLim

public noncomputable abbrev ComplexEll2 := lp (fun _ : Site => ℂ) 2

/-- Embedding as real-valued sequences in complex ℓ². -/
public noncomputable def complexSequence (u : Ell2) : ComplexEll2 :=
  ⟨fun x => (u x : ℂ), u.property.mono' fun _ => (Complex.norm_real _).le⟩

/-- Coordinate formula for the real embedding. -/
public theorem complexSequence_apply (u : Ell2) (x : Site) :
    complexSequence u x = (u x : ℂ) := by rfl

private noncomputable def reSeq (u : ComplexEll2) : Ell2 :=
  ⟨fun x => (u x).re, u.property.mono' fun _ => Complex.abs_re_le_norm _⟩

private noncomputable def imSeq (u : ComplexEll2) : Ell2 :=
  ⟨fun x => (u x).im, u.property.mono' fun _ => Complex.abs_im_le_norm _⟩

private theorem reSeq_apply (u : ComplexEll2) (x : Site) : reSeq u x = (u x).re := by rfl
private theorem imSeq_apply (u : ComplexEll2) (x : Site) : imSeq u x = (u x).im := by rfl

private theorem reSeq_add (u v : ComplexEll2) : reSeq (u + v) = reSeq u + reSeq v := by
  ext x
  exact Complex.add_re _ _

private theorem imSeq_add (u v : ComplexEll2) : imSeq (u + v) = imSeq u + imSeq v := by
  ext x
  exact Complex.add_im _ _

private theorem reSeq_smul (c : ℂ) (u : ComplexEll2) :
    reSeq (c • u) = c.re • reSeq u - c.im • imSeq u := by
  ext x
  exact Complex.mul_re _ _

private theorem imSeq_smul (c : ℂ) (u : ComplexEll2) :
    imSeq (c • u) = c.re • imSeq u + c.im • reSeq u := by
  ext x
  simpa only [add_comm, mul_comm, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, reSeq_apply, imSeq_apply] using (Complex.mul_im c (u x))

private theorem norm_complexSequence (u : Ell2) : ‖complexSequence u‖ = ‖u‖ :=
  le_antisymm (lp.norm_mono (by norm_num) fun x => (Complex.norm_real (u x)).le)
    (lp.norm_mono (by norm_num) fun x => (Complex.norm_real (u x)).ge)

/-- The embedding as a bounded real-linear map. -/
public noncomputable def complexSequenceMap : Ell2 →L[ℝ] ComplexEll2 :=
  LinearMap.mkContinuous
    { toFun := complexSequence
      map_add' := fun u v => by ext x; exact Complex.ofReal_add _ _
      map_smul' := fun c u => by ext x; exact Complex.ofReal_mul _ _ }
    1 fun u => by
      change ‖complexSequence u‖ ≤ 1 * ‖u‖
      rw [norm_complexSequence, one_mul]

/-- Action of the real-linear embedding. -/
public theorem complexSequenceMap_apply (u : Ell2) :
    complexSequenceMap u = complexSequence u := by rfl

private theorem norm_sq {E : Type*} [NormedAddCommGroup E] (u : lp (fun _ : Site => E) 2) :
    ‖u‖ ^ 2 = ∑' x : Site, ‖u x‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) u

private theorem norm_sq_split (u : ComplexEll2) :
    ‖u‖ ^ 2 = ‖reSeq u‖ ^ 2 + ‖imSeq u‖ ^ 2 := by
  rw [norm_sq, norm_sq (reSeq u), norm_sq (imSeq u)]
  have hs (v : Ell2) : Summable (fun x : Site => ‖v x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      v.property.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  rw [← (hs _).tsum_add (hs _)]
  congr 1
  funext x
  rw [Complex.sq_norm, Complex.normSq_apply, reSeq_apply, imSeq_apply,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq, sq]

private noncomputable def complexifyLinear (A : Ell2 →L[ℝ] Ell2) :
    ComplexEll2 →ₗ[ℂ] ComplexEll2 where
  toFun u := complexSequence (A (reSeq u)) + Complex.I • complexSequence (A (imSeq u))
  map_add' u v := by
    ext x
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      complexSequence_apply, reSeq_add, imSeq_add, map_add, Complex.ofReal_add]
    ring
  map_smul' c u := by
    ext x
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      complexSequence_apply, reSeq_smul, imSeq_smul, map_add, map_sub, map_smul,
      lp.coeFn_sub, Pi.sub_apply, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      RingHom.id_apply]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]
    · simp [Complex.mul_re, Complex.mul_im]

private theorem complexifyLinear_re (A : Ell2 →L[ℝ] Ell2) (u : ComplexEll2) :
    reSeq (complexifyLinear A u) = A (reSeq u) := by
  ext x
  change (((A (reSeq u) x : ℝ) : ℂ) + Complex.I * ((A (imSeq u) x : ℝ) : ℂ)).re = _
  simp [Complex.mul_re]

private theorem complexifyLinear_im (A : Ell2 →L[ℝ] Ell2) (u : ComplexEll2) :
    imSeq (complexifyLinear A u) = A (imSeq u) := by
  ext x
  change (((A (reSeq u) x : ℝ) : ℂ) + Complex.I * ((A (imSeq u) x : ℝ) : ℂ)).im = _
  simp [Complex.mul_im]

private theorem complexifyLinear_bound (A : Ell2 →L[ℝ] Ell2) (u : ComplexEll2) :
    ‖complexifyLinear A u‖ ≤ ‖A‖ * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [norm_sq_split, complexifyLinear_re, complexifyLinear_im, mul_pow, norm_sq_split u, mul_add]
  exact add_le_add
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _)
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _)

/-- Complex-linear extension of a bounded real operator on lattice ℓ². -/
public noncomputable def complexify (A : Ell2 →L[ℝ] Ell2) : ComplexEll2 →L[ℂ] ComplexEll2 :=
  (complexifyLinear A).mkContinuous ‖A‖ (complexifyLinear_bound A)

/-- Complexification agrees with the original operator on real sequences. -/
public theorem complexify_real (A : Ell2 →L[ℝ] Ell2) (u : Ell2) :
    complexify A (complexSequence u) = complexSequence (A u) := by
  have hr : reSeq (complexSequence u) = u := by ext x; exact Complex.ofReal_re _
  have hi : imSeq (complexSequence u) = 0 := by ext x; exact Complex.ofReal_im (u x)
  change complexSequence (A (reSeq (complexSequence u))) + Complex.I •
    complexSequence (A (imSeq (complexSequence u))) = _
  rw [hr, hi, map_zero]
  have hz : complexSequence 0 = 0 := by ext x; exact Complex.ofReal_zero
  rw [hz, smul_zero, add_zero]

/-- The extension preserves the operator norm. -/
public theorem norm_complexify (A : Ell2 →L[ℝ] Ell2) : ‖complexify A‖ = ‖A‖ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (complexifyLinear_bound A)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    have hu := (complexify A).le_opNorm (complexSequence u)
    rwa [complexify_real, norm_complexSequence, norm_complexSequence] at hu

/-- The extension of the identity plus a real operator is the identity
plus the extension of that operator. -/
public theorem complexify_id_add (A : Ell2 →L[ℝ] Ell2) (u : ComplexEll2) :
    complexify (ContinuousLinearMap.id ℝ Ell2 + A) u = u + complexify A u := by
  ext x
  change ((complexSequence (((ContinuousLinearMap.id ℝ Ell2 + A) (reSeq u))) +
    Complex.I • complexSequence ((ContinuousLinearMap.id ℝ Ell2 + A) (imSeq u))) : ComplexEll2) x =
    (u + (complexSequence (A (reSeq u)) + Complex.I • complexSequence (A (imSeq u)))) x
  simp only [add_apply, ContinuousLinearMap.id_apply, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, complexSequence_apply,
    Complex.ofReal_add, reSeq_apply, imSeq_apply]
  conv_rhs => lhs; rw [← Complex.re_add_im (u x)]
  ring

private theorem complexify_comp (A B : Ell2 →L[ℝ] Ell2) :
    complexify (A.comp B) = (complexify A).comp (complexify B) := by
  ext u x
  change (complexSequence (A (B (reSeq u))) + Complex.I • complexSequence (A (B (imSeq u)))) x =
    (complexSequence (A (reSeq (complexifyLinear B u))) +
      Complex.I • complexSequence (A (imSeq (complexifyLinear B u)))) x
  rw [complexifyLinear_re, complexifyLinear_im]

public theorem complexSequence_single (x : Site) :
    complexSequence (lp.single 2 x 1) = lp.single 2 x 1 := by
  classical
  ext y
  rw [complexSequence_apply]
  by_cases h : y = x
  · subst y
    simp
  · simp [Pi.single_eq_of_ne h]

private theorem complexify_shift (a : Site) :
    complexify (realShift a).toContinuousLinearMap = latticeShift a := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro x
  apply ContinuousLinearMap.ext
  intro z
  have hz : lp.single 2 x z = z • (lp.single 2 x 1 : ComplexEll2) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  change complexify (realShift a).toContinuousLinearMap (lp.single 2 x z) = latticeShift a (lp.single 2 x z)
  rw [hz, map_smul, map_smul]
  congr 1
  rw [← complexSequence_single, complexify_real, LinearIsometry.coe_toContinuousLinearMap,
    realShift_single]
  simp only [complexSequence_single, latticeShift_single]

/-- A real operator commuting with the coordinate shifts extends to a
complex operator commuting with the Fourier shifts. -/
public theorem complexify_commutes_shift (A : Ell2 →L[ℝ] Ell2)
    (hA : ∀ a u, A (realShift a u) = realShift a (A u)) (a : Site) (u : ComplexEll2) :
    complexify A (latticeShift a u) = latticeShift a (complexify A u) := by
  have he : A.comp (realShift a).toContinuousLinearMap =
      (realShift a).toContinuousLinearMap.comp A := ContinuousLinearMap.ext (hA a)
  have hc := congrArg complexify he
  rw [complexify_comp, complexify_comp, complexify_shift] at hc
  exact DFunLike.congr_fun hc u

end Phi44.Proofs.MobLim
