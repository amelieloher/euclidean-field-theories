module

public import SigmaModel.Statements.Bg.Lattice.Poisson
public import SigmaModel.Proofs.Bg.Kernels.Fourier.TorusFourier
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Fourier sampling for the Green difference bounds

At L2578 each smooth annulus is sampled by summing Fourier coefficients in
one residue class. The passage to the continuous torus follows the formalization of the four-dimensional model,
`lean/Phi44/Proofs/Foundations/Fnd/Fourier/Poisson.lean`.

-/

public section

open Complex MeasureTheory Set
open scoped Pointwise

namespace SigmaModel.Bg.GreenBounds

private noncomputable def circleProjection (t : Fin 2 → ℝ) : UnitAddTorus (Fin 2) :=
  fun i => (t i : UnitAddCircle)

private theorem circleProjection_quotient : Topology.IsQuotientMap circleProjection := by
  let f : Fin 2 → ℝ → UnitAddCircle := fun _ t => (t : UnitAddCircle)
  have hf (i : Fin 2) : IsOpenQuotientMap (f i) :=
    ⟨Quotient.mk_surjective, AddCircle.continuous_mk' 1, QuotientAddGroup.isOpenMap_coe⟩
  exact (IsOpenQuotientMap.piMap hf).isQuotientMap

private theorem periodic_translate (h : (Fin 2 → ℝ) → ℂ)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q)
    (t : Fin 2 → ℝ) (v : Lattice) :
    h (fun i => 2 * Real.pi * (t i + v i)) = h (fun i => 2 * Real.pi * t i) := by
  classical
  have hp' (q : Fin 2 → ℝ) (i : Fin 2) (m : ℤ) :
      h (Function.update q i (q i + (m : ℝ) * (2 * Real.pi))) = h q := by
    have H : Function.Periodic (fun u => h (Function.update q i u)) (2 * Real.pi) := by
      intro u
      simpa only [Function.update_self, Function.update_idem] using hp (Function.update q i u) i
    simpa only [Function.update_eq_self] using (H.int_mul m) (q i)
  have H (s : Finset (Fin 2)) :
      h (fun i => if i ∈ s then 2 * Real.pi * (t i + v i) else 2 * Real.pi * t i) =
        h (fun i => 2 * Real.pi * t i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]
    | insert i s hi ih =>
      rw [← ih]
      let p (k : Fin 2) := if k ∈ s then 2 * Real.pi * (t k + v k) else 2 * Real.pi * t k
      convert hp' p i (v i) using 2
      ext k
      by_cases hk : k = i
      · subst k
        simp only [p, Finset.mem_insert, true_or, ite_true, Function.update_self, hi, ite_false]
        ring
      · simp only [p, Finset.mem_insert, hk, false_or, Function.update_of_ne hk]
  simpa only [Finset.mem_univ, ite_true] using H Finset.univ

private noncomputable def periodicOnCircle (h : (Fin 2 → ℝ) → ℂ) : UnitAddTorus (Fin 2) → ℂ :=
  fun x => h ((2 * Real.pi) • (circleProjection_quotient.surjective.hasRightInverse.choose x))

private theorem periodicOnCircle_apply (h : (Fin 2 → ℝ) → ℂ)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q) (t : Fin 2 → ℝ) :
    periodicOnCircle h (circleProjection t) = h ((2 * Real.pi) • t) := by
  let u := circleProjection_quotient.surjective.hasRightInverse.choose (circleProjection t)
  have hu : circleProjection u = circleProjection t :=
    circleProjection_quotient.surjective.hasRightInverse.choose_spec _
  have hx (i : Fin 2) : ∃ n : ℤ, (n : ℝ) = u i - t i := by
    have hi : ((u i - t i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub,
        show (u i : UnitAddCircle) = (t i : UnitAddCircle) from congrFun hu i, sub_self]
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hi
  choose v hv using hx
  have hu' : u = fun i => t i + v i := by ext i; rw [hv]; ring
  change h ((2 * Real.pi) • u) = _
  rw [hu']
  exact periodic_translate h hp t v

private theorem continuous_periodicOnCircle (h : (Fin 2 → ℝ) → ℂ) (hc : Continuous h)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q) :
    Continuous (periodicOnCircle h) := by
  apply circleProjection_quotient.continuous_iff.mpr
  simpa only [Function.comp_def, periodicOnCircle_apply h hp, Pi.smul_apply, id_eq] using hc.comp
    (continuous_id.const_smul (2 * Real.pi) : Continuous (fun t : Fin 2 → ℝ => (2 * Real.pi) • t))

private theorem wave_at_projection (z : Lattice) (t : Fin 2 → ℝ) :
    UnitAddTorus.mFourier z (circleProjection t) =
      latticeWave (fun i => ((2 * Real.pi * t i : ℝ) : ℂ)) z := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, circleProjection, fourier_coe_apply,
    ← Complex.exp_sum, latticeWave, Finset.mul_sum, Complex.ofReal_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

private theorem periodicCoeff (f : (Fin 2 → ℝ) → ℂ)
    (hf : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p) (z : Lattice) :
    UnitAddTorus.mFourierCoeff (periodicOnCircle f) z = planeCoeff f z := by
  let a : Fin 2 → ℝ := fun _ => -1 / 2
  have hbox : {u : Fin 2 → ℝ | ∀ i, u i ∈ Ioc (a i) (a i + 1)} =
      Set.univ.pi (fun i => Ioc (a i) (-a i)) := by
    ext u
    have ha (i : Fin 2) : a i + 1 = -a i := by norm_num [a]
    simp only [ha, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
  have hbox' : Set.univ.pi (fun i => Ioc (a i) (-a i)) =ᵐ[volume] Icc a (-a) :=
    Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ => volume)
  have hcube : Icc a (-a) = unitMomentumCube := by
    norm_num [unitMomentumCube, a, Pi.neg_def]
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ a, hbox, setIntegral_congr_set hbox', hcube]
  change (∫ u in unitMomentumCube, UnitAddTorus.mFourier (-z) (circleProjection u) •
    periodicOnCircle f (circleProjection u)) = _
  simp_rw [wave_at_projection, periodicOnCircle_apply f (fun p i => hf i p), smul_eq_mul]
  unfold planeCoeff
  refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
  rw [mul_comm]
  congr 1
  unfold latticeWave
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, mul_neg]

private theorem fourierSeries (f : (Fin 2 → ℝ) → ℂ) (hc : Continuous f)
    (hp : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p)
    (hs : Summable (fun z => ‖planeCoeff f z‖)) (p : Fin 2 → ℝ) :
    HasSum (fun z => planeCoeff f z * latticeWave (fun i => (p i : ℂ)) z) (f p) := by
  let F : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨periodicOnCircle f, continuous_periodicOnCircle f hc fun p i => hp i p⟩
  have hs' : Summable (UnitAddTorus.mFourierCoeff F) := by
    exact hs.of_norm.congr fun z => (periodicCoeff f hp z).symm
  let t (i : Fin 2) := p i / (2 * Real.pi)
  have ht (i : Fin 2) : 2 * Real.pi * t i = p i :=
    mul_div_cancel₀ _ (by positivity)
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (circleProjection t)
  change HasSum (fun z => UnitAddTorus.mFourierCoeff (periodicOnCircle f) z •
    UnitAddTorus.mFourier z (circleProjection t)) (periodicOnCircle f (circleProjection t)) at h
  have ht' : (2 * Real.pi) • t = p := funext ht
  simpa only [periodicCoeff f hp, wave_at_projection, smul_eq_mul,
    periodicOnCircle_apply f (fun p i => hp i p), Pi.smul_apply, ht, ht'] using h

private theorem rectWave_swap {t w : ℕ} [NeZero t] [NeZero w] (a b : Site t w) :
    rectWave a b = rectWave b a := by
  simp only [rectWave, mul_comm b.1 a.1, mul_comm b.2 a.2]

private theorem sampling_orthogonal {t w : ℕ} [NeZero t] [NeZero w]
    (x y : Site t w) :
    ((t : ℂ) * (w : ℂ))⁻¹ * (∑ k : Site t w, star (rectWave k x) * rectWave k y) =
      if x = y then 1 else 0 := by
  simp_rw [rectWave_swap _ x, rectWave_swap _ y]
  rw [(TorusFourier.proof t w).2.1 x y]
  have h : (t : ℂ) * (w : ℂ) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast NeZero.ne t) (by exact_mod_cast NeZero.ne w)
  split_ifs
  · rw [Nat.cast_mul, inv_mul_cancel₀ h]
  · exact mul_zero _

/-- The residue-class formula for a periodic symbol with summable Fourier coefficients. -/
theorem sample_eq_sum_coefficients : Poisson.Stmt := by
  intro f hc hp hs t w _ _ x
  classical
  refine ⟨hs.subtype _, ?_⟩
  have h (k : Site t w) : HasSum
      (fun z => planeCoeff f z * rectWave k (reduceSite t w z)) (f (torusMomentum k)) := by
    simpa only [reduceSite, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      (TorusFourier.proof t w).1] using fourierSeries f hc hp hs (torusMomentum k)
  let c : ℂ := ((t : ℂ) * (w : ℂ))⁻¹
  have hsum := (hasSum_sum (s := Finset.univ) fun k _ =>
    (h k).mul_right (star (rectWave k x))).mul_left c
  have hterm (z : Lattice) :
      c * (∑ k : Site t w, (planeCoeff f z * rectWave k (reduceSite t w z)) *
        star (rectWave k x)) =
      {z | reduceSite t w z = x}.indicator (planeCoeff f) z := by
    simp only [mul_assoc, ← Finset.mul_sum, mul_left_comm c]
    simp_rw [mul_comm (rectWave _ (reduceSite t w z))]
    change planeCoeff f z * (((t : ℂ) * (w : ℂ))⁻¹ *
      (∑ k : Site t w, star (rectWave k x) * rectWave k (reduceSite t w z))) = _
    rw [sampling_orthogonal]
    by_cases hz : reduceSite t w z = x
    · simp [hz]
    · simp [hz, Ne.symm hz]
  change c * (∑ k : Site t w, f (torusMomentum k) * star (rectWave k x)) = _
  rw [← hsum.tsum_eq]
  simp only [hterm]
  exact (tsum_subtype (s := {z | reduceSite t w z = x}) (planeCoeff f)).symm

end SigmaModel.Bg.GreenBounds
