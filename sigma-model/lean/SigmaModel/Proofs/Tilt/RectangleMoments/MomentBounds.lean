module

public import SigmaModel.Statements.Tilt.RectangleMoments
public import SigmaModel.Proofs.Cal.TiltProjection.Markov
public import SigmaModel.Proofs.Cal.ScalarLong.Tools
import SigmaModel.Proofs.Cal.RelativeTail.Lp
import SigmaModel.Proofs.Cal.TestsLocal.Basic
import SigmaModel.Proofs.Cal.RestrictedCoupling.AppendLaw

/-! Moment bounds at fixed test depth for TiltRectangleMoments, P2:L5338 and L5342–5344. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.TiltRectangleMoments

open Compact Stiff Cal Tilt

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}
  {r : Cal.Rules} {E : Reference D true} {j : ℕ} (hj : j ≤ s.J)
  {A : Finset (Site 0 0)} (u : A × Fin s.n → ℝ)

/-- A common sup norm for the linear test from a componentwise bound. -/
theorem abs_test_le {Ω : Type*} {R R' n L j : ℕ} {A : Finset (Site 0 0)}
    (u : A × Fin n → ℝ) (X : Ω → Site R' R' → Amb n)
    (x : Site R R) (z : Ω) {B : ℝ} (hB : ∀ y, ‖X z y‖ ≤ B) :
    |Tilt.test L j A X u x z| ≤ (∑ a, |u a|) * B := by
  unfold Tilt.test
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((PiLp.norm_apply_le (X z (placed L j x a.1)) a.2).trans (hB _)) (abs_nonneg _)

theorem runTest_abs_le (x : s.LevelSite true (Fin.last s.J)) (z : Run s true) :
    |runTest hs j hj A u x z| ≤ (∑ a, |u a|) * s.β ^ spinNu s.n 1 :=
  abs_test_le u _ _ _ (fun y => CalTestsLocal.norm_X_le hs _ y z)

theorem runTest_integrable_pow (μ : Measure (Run s true)) [IsFiniteMeasure μ]
    (x : s.LevelSite true (Fin.last s.J)) (a : ℕ) :
    Integrable (fun z => runTest hs j hj A u x z ^ a) μ :=
  Integrable.of_bound ((Tilt.measurable_runTest hs j hj A u x).pow_const _).aestronglyMeasurable
    (((∑ q, |u q|) * s.β ^ spinNu s.n 1) ^ a) (.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (runTest_abs_le (hs := hs) hj u x z) _)

private theorem euclidLp_pow {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f : Ω → F} {p : ℕ} (hp : p ≠ 0) (hf : MemLp f (p : ℝ≥0∞) μ) :
    (∫ z, ‖f z‖ ^ p ∂μ) = euclidLp μ (p : ℝ≥0) f ^ p := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (p : ℝ≥0)) (by exact_mod_cast hp)
    hf.aestronglyMeasurable
  simp only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] at h
  have hi : AEMeasurable (fun z => ‖f z‖ₑ ^ p) μ :=
    hf.aestronglyMeasurable.enorm.pow_const _
  have hfin : ∀ᵐ z ∂μ, ‖f z‖ₑ ^ p < ∞ := .of_forall fun z => ENNReal.pow_lt_top enorm_lt_top
  have e := integral_toReal hi hfin
  rw [← h, ENNReal.toReal_pow] at e
  simpa [euclidLp, ENNReal.toReal_pow] using e

private theorem given_moment_bound
    (p : ℕ) (hp : 0 < p) (heven : Even p)
    (F : ℝ)
    (V : Cal.Level s true (Fin.last s.J))
    (hfield : fieldLpLe (E.givenV (Fin.last s.J) V) (p : ℝ≥0)
      (fun z y => z.X hs (Cal.levelAt s j hj) y) F)
    (x : s.LevelSite true (Fin.last s.J)) :
    ∫ z, runTest hs j hj A u x z ^ p ∂E.givenV (Fin.last s.J) V ≤
      ((∑ a, |u a|) * F) ^ p := by
  let μ := E.givenV (Fin.last s.J) V
  let f (a : A × Fin s.n) (z : Run s true) :=
    z.X hs (Cal.levelAt s j hj) (placed s.L j x a.1) a.2
  have hLp (a : A × Fin s.n) : MemLp (f a) (p : ℝ≥0∞) μ := by
    have hmeas : Measurable (f a) := by
      dsimp [f]
      unfold Run.X Cal.average Run.q
      fun_prop
    have h := (hfield (placed s.L j x a.1)).1
    rw [ENNReal.coe_natCast] at h
    exact h.mono hmeas.aestronglyMeasurable
      (.of_forall fun z => PiLp.norm_apply_le (z.X hs (Cal.levelAt s j hj) _) a.2)
  have hnorm (a : A × Fin s.n) : euclidLp μ (p : ℝ≥0) (f a) ≤ F := by
    have h := (hfield (placed s.L j x a.1)).2
    refine (le_trans ?_ h)
    unfold euclidLp
    exact ENNReal.toReal_mono (hfield _).1.eLpNorm_ne_top
      (eLpNorm_mono (by simpa using (hLp a).aestronglyMeasurable)
        (fun z => PiLp.norm_apply_le (z.X hs (Cal.levelAt s j hj) _) a.2))
  have hp' : (1 : ℝ≥0) ≤ p := by exact_mod_cast hp
  have h := CalScalarRelativeTail.euclidLp_sum_smul_le (μ := μ) hp' Finset.univ u (fun _ => F)
    f (fun a _ => by simpa using hLp a) (fun a _ => hnorm a)
  rw [← Finset.sum_mul] at h
  have htest : runTest hs j hj A u x = fun z => ∑ a, u a • f a z := by
    funext z
    simp [runTest, runProfile, profile, f, smul_eq_mul]
  have ht : MemLp (runTest hs j hj A u x) (p : ℝ≥0∞) μ := by
    simpa only [htest, ENNReal.coe_natCast] using h.1
  rw [show (fun z => runTest hs j hj A u x z ^ p) =
      (fun z => ‖runTest hs j hj A u x z‖ ^ p) from
    funext fun z => by rw [Real.norm_eq_abs, heven.pow_abs], euclidLp_pow hp.ne' ht]
  rw [htest]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h.2 _

theorem restart_moment_bound (hE : E.Valid r)
    (p : ℕ) (hp : 0 < p) (heven : Even p) (F : ℝ)
    (hfield : ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) (p : ℝ≥0)
        (fun z y => z.X hs (Cal.levelAt s j hj) y) F)
    (T : Measure (Run s true)) [IsProbabilityMeasure T] (hT : T ≪ E.P)
    (x : s.LevelSite true (Fin.last s.J)) :
    ∫ z, runTest hs j hj A u x z ^ p ∂E.T0 T ≤ ((∑ a, |u a|) * F) ^ p := by
  let w := Fin.last s.J
  let ν := T.map (Run.v w)
  have hv := CalTiltProjection.measurable_level (s := s) w
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr
    inferInstance
  have := CalTiltProjection.isMarkov_givenV hE w
  have hν : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true w :=
    (hT.map hv).ae_le (show ∀ᵐ V ∂E.P.map (Run.v w), V ∈ levelSupport D r.t true w from
      hE.2.2.2.2.2.2.2.2.1 w)
  let f := fun z => runTest hs j hj A u x z ^ p
  have hf := (Tilt.measurable_runTest hs j hj A u x).pow_const p
  have hfi :
      Integrable (fun z : Cal.Level s true w × Run s true => f z.2) (ν ⊗ₘ E.givenV w) := by
    have hb : ∀ z, |f z| ≤ (((∑ q, |u q|) * s.β ^ spinNu s.n 1) ^ p) := fun z => by
      rw [show |f z| = |runTest hs j hj A u x z| ^ p from abs_pow _ _]
      exact pow_le_pow_left₀ (abs_nonneg _) (runTest_abs_le (hs := hs) hj u x z) _
    exact Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable _
      (.of_forall fun z => by simpa [Real.norm_eq_abs] using hb z.2)
  have hproj : E.T0 T = (ν ⊗ₘ E.givenV w).map Prod.snd :=
    (Measure.snd_compProd ν (E.givenV w)).symm
  change (∫ z, f z ∂E.T0 T) ≤ _
  rw [hproj, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    Measure.integral_compProd hfi]
  have ht := integral_mono_ae hfi.integral_compProd (integrable_const _)
    (hν.mono fun V hV => given_moment_bound hj u p hp heven F V (hfield V hV) x)
  simpa using ht

end SigmaModel.TiltRectangleMoments
