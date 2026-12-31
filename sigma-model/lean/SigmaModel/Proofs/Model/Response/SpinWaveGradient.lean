module

public import SigmaModel.Statements.Model.ResponseDual
public import SigmaModel.Proofs.Model.Closable.Core
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation
public import SigmaModel.Proofs.Bg.Sphere.Group.Isotropy
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# SpinWaveGradient

The spin wave of L410–L415 is a smooth cylinder function. Its complex phase
has unit modulus, and orthogonal invariance of the torus law gives the
second moment used to normalize its squared gradient.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

private noncomputable def waveScale (R n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) / R

private noncomputable def waveCoeff {R : ℕ} [NeZero R] (n : ℕ) (k x : Site R R) : ℂ :=
  (waveScale R n : ℂ) * ZMod.stdAddChar (k.1 * x.1 + k.2 * x.2)

private abbrev TorusSites (R : ℕ) [NeZero R] := (Finset.univ : Finset (Site R R))

private noncomputable def waveLinear {R n : ℕ} [NeZero R] (i₀ : Fin n) (k : Site R R) :
    (TorusSites R → Amb n) →L[ℝ] ℂ :=
  ∑ x : TorusSites R, waveCoeff n k x • (Complex.ofRealCLM.comp
    ((EuclideanSpace.proj i₀).comp (ContinuousLinearMap.proj x)))

private theorem waveLinear_apply {R n : ℕ} [NeZero R] (i₀ : Fin n) (k : Site R R)
    (q : TorusSites R → Amb n) :
    waveLinear i₀ k q = ∑ x : TorusSites R, waveCoeff n k x * ((q x i₀ : ℝ) : ℂ) := by
  simp only [waveLinear, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rfl

private noncomputable def waveLocal {R n : ℕ} [NeZero R] (i₀ : Fin n) (k : Site R R) :
    LocalFun (Site R R) n where
  sites := TorusSites R
  toFun := waveLinear i₀ k
  smooth := (waveLinear i₀ k).contDiff

private theorem waveLocal_val {R n : ℕ} [NeZero R] (hn : 0 < n) (k : Site R R) :
    (waveLocal ⟨0, hn⟩ k).val = spinWave k := by
  funext q
  change waveLinear ⟨0, hn⟩ k (fun x => (q x : Amb n)) = spinWave k q
  rw [waveLinear_apply, spinWave, Finset.mul_sum]
  simp only [firstCoord, hn, dite_true]
  let e : TorusSites R ≃ Site R R :=
    ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
  apply Fintype.sum_equiv e
  intro x
  change waveCoeff n k x * ((q x : Amb n) ⟨0, hn⟩ : ℝ) = _
  simp only [waveCoeff, waveScale, mul_assoc]
  rfl

private theorem waveLocal_ambGrad {R n : ℕ} [NeZero R] (i₀ : Fin n) (k : Site R R)
    (q : Config (Site R R) n) (x : Site R R) (i : Fin n) :
    (waveLocal i₀ k).ambGrad q x i = if i = i₀ then waveCoeff n k x else 0 := by
  classical
  let : DecidableEq (Site R R) := fun a b => Classical.propDecidable (a = b)
  let y : TorusSites R := ⟨x, Finset.mem_univ x⟩
  unfold LocalFun.ambGrad
  have hx : x ∈ (waveLocal i₀ k).sites := Finset.mem_univ x
  simp only [hx, dite_true]
  change (fderiv ℝ (waveLinear i₀ k) (fun t => (q t : Amb n)))
    (Pi.single y (EuclideanSpace.single i (1 : ℝ))) = _
  rw [ContinuousLinearMap.fderiv, waveLinear_apply]
  simp only [Pi.single_apply]
  have h (t : TorusSites R) :
      waveCoeff n k t * (((if t = y then EuclideanSpace.single i (1 : ℝ) else 0)
        i₀ : ℝ) : ℂ) =
        if t = y then waveCoeff n k y *
          (((EuclideanSpace.single i (1 : ℝ)) i₀ : ℝ) : ℂ) else 0 := by
    split_ifs with ht
    · subst t
      rfl
    · simp
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, PiLp.single_apply]
  by_cases hEq : i = i₀
  · subst i
    simp [y]
  · simp [hEq, Ne.symm hEq]

private theorem torus_coord_sq {R n : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (x : Site R R) (i : Fin n) :
    (∫ q, ((q x : Amb n) i) ^ 2 ∂torusLaw β R R n) = 1 / (n : ℝ) := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  let spin : Config (Site R R) n → Amb n := fun q => q x
  have hs : Continuous spin := continuous_subtype_val.comp (continuous_apply x)
  let ν := μ.map spin
  have hrot (g : Amb n ≃ₗᵢ[ℝ] Amb n) : MeasurePreserving g ν ν := by
    have hc : Continuous (rotConfig g : Config (Site R R) n → Config (Site R R) n) := by
      refine continuous_pi fun y => Continuous.subtype_mk ?_ _
      exact g.continuous.comp (continuous_subtype_val.comp (continuous_apply y))
    have hm := hc.measurable
    let η : Config (Site R R) n := fun _ => ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
    have hmap : μ.map (rotConfig g) = μ :=
      (Bg.CondLawRotation.proof n R R β ∅ η g).2.2
    refine ⟨g.continuous.measurable, ?_⟩
    change (μ.map spin).map g = μ.map spin
    calc
      _ = μ.map (g ∘ spin) := Measure.map_map g.continuous.measurable hs.measurable
      _ = μ.map (spin ∘ rotConfig g) := rfl
      _ = (μ.map (rotConfig g)).map spin := (Measure.map_map hs.measurable hm).symm
      _ = _ := congrArg (fun m => m.map spin) hmap
  have hnrm : Continuous (fun a : Amb n => ‖a‖ ^ 2) := continuous_norm.pow 2
  have hspin (q : Config (Site R R) n) : ‖spin q‖ ^ 2 = 1 := by simp [spin]
  have hint : Integrable (fun a : Amb n => ‖a‖ ^ 2) ν := by
    apply (integrable_map_measure hnrm.aestronglyMeasurable hs.measurable.aemeasurable).2
    exact (integrable_const (1 : ℝ)).congr
      (Filter.Eventually.of_forall fun q => (hspin q).symm)
  have hmass : (∫ a, ‖a‖ ^ 2 ∂ν) = 1 := by
    change (∫ a, ‖a‖ ^ 2 ∂μ.map spin) = 1
    rw [integral_map hs.measurable.aemeasurable hnrm.aestronglyMeasurable]
    simp only [hspin, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hii := (Bg.SphereIsotropyTrace.proof n ν hint hrot i i).2
  simp only [hmass, ite_true] at hii
  have hi : Continuous (fun a : Amb n => a i * a i) :=
    (EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj i).continuous
  change (∫ a, a i * a i ∂μ.map spin) = _ at hii
  rw [integral_map hs.measurable.aemeasurable hi.aestronglyMeasurable] at hii
  simpa only [spin, pow_two] using hii

private noncomputable def complexCoords {n : ℕ} (a : Amb n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => (a i : ℂ)

private theorem complexCoords_norm_sq {n : ℕ} (a : Amb n) :
    ‖complexCoords a‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [complexCoords, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem projected_coord_norm_sq {n : ℕ} (u : Sph n) (i₀ : Fin n) :
    ‖EuclideanSpace.single i₀ (1 : ℝ) - (u.val i₀) • u.val‖ ^ 2 = 1 - (u.val i₀) ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_left,
    norm_smul, PiLp.norm_single, norm_one, Real.norm_eq_abs, mul_pow, sq_abs]
  have h : ‖u.val‖ = 1 := by simp
  rw [h, map_one]
  ring

private theorem waveLocal_grad {R n : ℕ} [NeZero R] (i₀ : Fin n) (k : Site R R)
    (q : Config (Site R R) n) (x : Site R R) :
    (waveLocal i₀ k).grad q x = waveCoeff n k x •
      complexCoords (EuclideanSpace.single i₀ 1 - ((q x : Amb n) i₀) • (q x : Amb n)) := by
  classical
  have hsum :
      (∑ j, ((q x : Amb n) j : ℂ) * (waveLocal i₀ k).ambGrad q x j) =
        ((q x : Amb n) i₀ : ℂ) * waveCoeff n k x := by
    simp only [waveLocal_ambGrad, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  apply WithLp.ofLp_injective
  funext i
  change (waveLocal i₀ k).ambGrad q x i - ((q x : Amb n) i : ℂ) *
    (∑ j, ((q x : Amb n) j : ℂ) * (waveLocal i₀ k).ambGrad q x j) = _
  rw [hsum, waveLocal_ambGrad]
  simp only [PiLp.smul_apply, complexCoords, PiLp.sub_apply,
    PiLp.single_apply, smul_eq_mul]
  by_cases hi : i = i₀
  · simp [hi]
    ring
  · simp [hi]
    ring

private theorem waveLocal_grad_norm_sq {R n : ℕ} [NeZero R] (i₀ : Fin n)
    (k : Site R R) (q : Config (Site R R) n) (x : Site R R) :
    ‖(waveLocal i₀ k).grad q x‖ ^ 2 =
      waveScale R n ^ 2 * (1 - ((q x : Amb n) i₀) ^ 2) := by
  rw [waveLocal_grad, norm_smul, mul_pow, complexCoords_norm_sq, projected_coord_norm_sq,
    waveCoeff, norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem waveLocal_grad_memLp {R n : ℕ} [NeZero R] (i₀ : Fin n) (k : Site R R) (β : ℝ) :
    MemLp (fun p : Config (Site R R) n × Site R R => (waveLocal i₀ k).grad p.1 p.2) 2
      ((torusLaw β R R n).prod Measure.count) := by
  have hm : Measurable (fun p : Config (Site R R) n × Site R R =>
      (waveLocal i₀ k).grad p.1 p.2) :=
    measurable_from_prod_countable_left fun x =>
      (ModelClosable.continuous_grad (waveLocal i₀ k) x).measurable
  apply MemLp.of_bound hm.aestronglyMeasurable |waveScale R n|
  refine Filter.Eventually.of_forall fun p => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [waveLocal_grad_norm_sq, sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

private theorem waveLocal_site_energy {R n : ℕ} [NeZero R] (hn : 0 < n)
    (i₀ : Fin n) (k x : Site R R) (β : ℝ) :
    (∫ q, ‖(waveLocal i₀ k).grad q x‖ ^ 2 ∂torusLaw β R R n) =
      waveScale R n ^ 2 * (1 - 1 / (n : ℝ)) := by
  let : IsProbabilityMeasure (torusLaw β R R n) := isProbabilityMeasure_torusLaw hn β R R
  have hc : Continuous (fun q : Config (Site R R) n => ((q x : Amb n) i₀) ^ 2) :=
    ((EuclideanSpace.proj i₀).continuous.comp
      (continuous_subtype_val.comp (continuous_apply x))).pow 2
  have hint := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := torusLaw β R R n)
  simp only [waveLocal_grad_norm_sq]
  rw [integral_const_mul, integral_sub (integrable_const _) hint, torus_coord_sq hn]
  simp

private theorem waveLocal_total_energy {R n : ℕ} [NeZero R] (hn : 1 < n)
    (i₀ : Fin n) (k : Site R R) (β : ℝ) :
    (∫ p : Config (Site R R) n × Site R R, ‖(waveLocal i₀ k).grad p.1 p.2‖ ^ 2
      ∂((torusLaw β R R n).prod Measure.count)) = 1 := by
  have h := waveLocal_grad_memLp i₀ k β
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  rw [integral_prod_symm _ hi, integral_count]
  simp only [waveLocal_site_energy (Nat.zero_lt_of_lt hn), Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul, waveScale]
  have hN : (1 : ℝ) < n := by exact_mod_cast hn
  have hR : (R : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne R
  rw [div_pow, Real.sq_sqrt (div_nonneg (by positivity) (by linarith))]
  have hden : (n : ℝ) - 1 ≠ 0 := (sub_pos.mpr hN).ne'
  field_simp [hR, hden]

theorem SpinWaveGradient.proof : SpinWaveGradient.Stmt := by
  intro n hn β _ R _ _ k
  let μ := torusLaw β R R n
  let i₀ : Fin n := ⟨0, by omega⟩
  let F := waveLocal i₀ k
  let d : Config (Site R R) n × Site R R → EuclideanSpace ℂ (Fin n) :=
    fun p => F.grad p.1 p.2
  have hF : MemLp F.val 2 μ :=
    (ModelClosable.continuous_val F).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd : MemLp d 2 (μ.prod Measure.count) := waveLocal_grad_memLp i₀ k β
  let p : WithLp 2 (FunL2 μ × FormL2 μ) := WithLp.toLp 2 (hF.toLp _, hd.toLp _)
  have hp : p ∈ gradGraph μ :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨F, hF.coeFn_toLp, hd.coeFn_toLp⟩)
  refine ⟨p, hp, ?_, ?_⟩
  · have hv : F.val = spinWave k := waveLocal_val (Nat.zero_lt_of_lt i₀.isLt) k
    exact hF.coeFn_toLp.trans (Filter.Eventually.of_forall (congrFun hv))
  · change ‖hd.toLp d‖ = 1
    rw [Lp.norm_toLp, hd.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    have h₂ : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simp only [h₂, Real.rpow_two]
    rw [waveLocal_total_energy (show 1 < n by omega) i₀ k β, Real.one_rpow,
      ENNReal.ofReal_one, ENNReal.toReal_one]

end SigmaModel
