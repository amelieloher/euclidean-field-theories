module

public import SigmaModel.Statements.Bg.Kernels.PlaneFourier
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Plane Fourier inversion

`PlaneFourier` supplies the inversion used at L861, L970–L973, L3136, and L6697.
The comparison with Mathlib's unit-torus Fourier normalization is also made in the formalization of the four-dimensional model,
`lean/Phi44/Proofs/Foundations/Fnd/Fourier/Poisson.lean` (no licence found in the checkout).
-/

public section

open MeasureTheory Set

namespace SigmaModel.Bg

private noncomputable def unitTorusProjection : C((Fin 2 → ℝ), UnitAddTorus (Fin 2)) :=
  ⟨fun u i => (u i : UnitAddCircle),
    continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)⟩

private theorem unitTorusProjection_quotient :
    Topology.IsQuotientMap unitTorusProjection := by
  let q : Fin 2 → ℝ → UnitAddCircle := fun _ r => (r : UnitAddCircle)
  have hq (i : Fin 2) : IsOpenQuotientMap (q i) :=
    ⟨Quotient.mk_surjective, AddCircle.continuous_mk' 1, QuotientAddGroup.isOpenMap_coe⟩
  exact (IsOpenQuotientMap.piMap hq).isQuotientMap

private theorem unitPeriodic_integer_translate {g : (Fin 2 → ℝ) → ℂ}
    (hg : ∀ i u, g (Function.update u i (u i + 1)) = g u)
    (u : Fin 2 → ℝ) (n : Lattice) :
    g (fun i => u i + (n i : ℝ)) = g u := by
  classical
  have hstep (i : Fin 2) (w : Fin 2 → ℝ) :
      g (Function.update w i (w i + (n i : ℝ))) = g w := by
    have hp : Function.Periodic (fun t => g (Function.update w i t)) (1 : ℝ) := by
      intro t
      simpa only [Function.update_self, Function.update_idem] using hg i (Function.update w i t)
    simpa only [mul_one, Function.update_eq_self] using (hp.int_mul (n i)) (w i)
  let w (s : Finset (Fin 2)) (i : Fin 2) := if i ∈ s then u i + (n i : ℝ) else u i
  suffices h : ∀ s, g (w s) = g u by simpa [w] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [w]
  | insert i s hi ih =>
    have heq : Function.update (w s) i (w s i + (n i : ℝ)) = w (insert i s) := by
      funext j
      by_cases hj : j = i
      · simp [hj, w, hi]
      · simp [w, hj]
    exact (heq ▸ hstep i (w s)).trans ih

private noncomputable def rescaleMomentum (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => 2 * Real.pi * u i

private theorem rescaleMomentum_continuous : Continuous rescaleMomentum := by
  unfold rescaleMomentum
  fun_prop

private theorem rescaled_factorsThrough {f : (Fin 2 → ℝ) → ℂ}
    (hp : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p) :
    Function.FactorsThrough (fun u => f (rescaleMomentum u)) unitTorusProjection := by
  intro u v huv
  have hunit (i : Fin 2) (w : Fin 2 → ℝ) :
      f (rescaleMomentum (Function.update w i (w i + 1))) = f (rescaleMomentum w) := by
    have hrescale : rescaleMomentum (Function.update w i (w i + 1)) =
        Function.update (rescaleMomentum w) i (rescaleMomentum w i + 2 * Real.pi) := by
      funext j
      by_cases hj : j = i
      · simp [hj, rescaleMomentum, mul_add]
      · simp [rescaleMomentum, Function.update_of_ne hj]
    rw [hrescale, hp]
  have hdiff (i : Fin 2) : ∃ n : ℤ, (n : ℝ) = u i - v i := by
    have hzero : ((u i - v i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, show (u i : UnitAddCircle) = (v i : UnitAddCircle) from
        congrFun huv i, sub_self]
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hzero
  choose n hn using hdiff
  have hu : u = fun i => v i + (n i : ℝ) := by
    funext i
    rw [hn]
    ring
  calc
    f (rescaleMomentum u) = f (rescaleMomentum (fun i => v i + (n i : ℝ))) :=
      congrArg (fun w => f (rescaleMomentum w)) hu
    _ = f (rescaleMomentum v) :=
      unitPeriodic_integer_translate (g := fun w => f (rescaleMomentum w)) hunit v n

private noncomputable def torusSymbol (f : (Fin 2 → ℝ) → ℂ) (hf : Continuous f)
    (hp : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p) :
    C(UnitAddTorus (Fin 2), ℂ) :=
  unitTorusProjection_quotient.lift ⟨fun u => f (rescaleMomentum u),
    hf.comp rescaleMomentum_continuous⟩ (rescaled_factorsThrough hp)

private theorem torusSymbol_projection {f : (Fin 2 → ℝ) → ℂ} (hf : Continuous f)
    (hp : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p) (u : Fin 2 → ℝ) :
    torusSymbol f hf hp (unitTorusProjection u) = f (rescaleMomentum u) :=
  DFunLike.congr_fun (unitTorusProjection_quotient.lift_comp
    ⟨fun w => f (rescaleMomentum w), hf.comp rescaleMomentum_continuous⟩
    (rescaled_factorsThrough hp)) u

private theorem mFourier_projection (x : Lattice) (u : Fin 2 → ℝ) :
    UnitAddTorus.mFourier x (unitTorusProjection u) =
      latticeWave (fun i => (rescaleMomentum u i : ℂ)) x := by
  simp only [UnitAddTorus.mFourier, unitTorusProjection, ContinuousMap.coe_mk, fourier_coe_apply,
    latticeWave, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  simp [rescaleMomentum]
  ring

private theorem cube_halfOpen_ae :
    {u : Fin 2 → ℝ | ∀ i, u i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =ᵐ[volume]
      unitMomentumCube := by
  have h : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have hbox : {u : Fin 2 → ℝ | ∀ i, u i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =
      Set.univ.pi (fun _ : Fin 2 => Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    ext u
    simp [h]
  rw [hbox, volume_pi]
  exact Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 2 => (volume : Measure ℝ))

private theorem mFourierCoeff_torusSymbol {f : (Fin 2 → ℝ) → ℂ} (hf : Continuous f)
    (hp : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p) (x : Lattice) :
    UnitAddTorus.mFourierCoeff (torusSymbol f hf hp) x = planeCoeff f x := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => -1 / 2),
    setIntegral_congr_set cube_halfOpen_ae]
  apply integral_congr_ae
  filter_upwards with u
  change UnitAddTorus.mFourier (-x) (unitTorusProjection u) •
    torusSymbol f hf hp (unitTorusProjection u) =
    f (rescaleMomentum u) * latticeWave (fun i => -((rescaleMomentum u i : ℝ) : ℂ)) x
  rw [mFourier_projection, torusSymbol_projection, smul_eq_mul, mul_comm]
  simp only [latticeWave, Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul]

theorem PlaneFourier.proof : PlaneFourier.Stmt := by
  intro f hf hp
  refine ⟨fun x => ?_, fun hs p => ?_⟩
  · have hc : Continuous (fun u : Fin 2 → ℝ =>
        f (rescaleMomentum u) * latticeWave (fun i => -((rescaleMomentum u i : ℝ) : ℂ)) x) := by
      unfold latticeWave rescaleMomentum
      fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  · have hcoeff : UnitAddTorus.mFourierCoeff (torusSymbol f hf hp) = planeCoeff f :=
      funext (mFourierCoeff_torusSymbol hf hp)
    have hs' : Summable (UnitAddTorus.mFourierCoeff (torusSymbol f hf hp)) :=
      hcoeff ▸ hs.of_norm
    let u : Fin 2 → ℝ := fun i => p i / (2 * Real.pi)
    have hc : 2 * Real.pi ≠ 0 := by positivity
    have hu : rescaleMomentum u = p := by
      funext i
      dsimp [rescaleMomentum, u]
      field_simp
    have hinv := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (unitTorusProjection u)
    simpa only [mFourierCoeff_torusSymbol, mFourier_projection, torusSymbol_projection, hu,
      smul_eq_mul] using hinv

end SigmaModel.Bg
