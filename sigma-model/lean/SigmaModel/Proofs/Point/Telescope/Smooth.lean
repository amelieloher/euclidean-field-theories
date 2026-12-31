module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Spin.Divergence.SphereWeak
public import SigmaModel.Proofs.Lift.Twisted.Smooth
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! C¹ lift coefficients and smooth reverse tests for PointAdjointTelescope (L7543–L7556). -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PointTelescope

open Bg Tools
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

theorem kernel_extension {U : LiftKernel G H n}
    (hU : ∀ a d, ∃ V : ((G ⊕ H) → Amb n) → ℝ,
      SpinCOne V ∧ ∀ q p, U q p a d =
        V (Sum.elim (fun x => (q x : Amb n)) fun x => (p x : Amb n)))
    (a : LiftLabel G n) (d : LiftLabel H n) :
    ∃ V : ((G → Amb n) × (H → Amb n)) → ℝ, ContDiff ℝ 1 V ∧
      ∀ q p, V (ambientConfig q, ambientConfig p) = U q p a d := by
  obtain ⟨F, hF, eF⟩ := hU a d
  obtain ⟨F', hF', eF'⟩ := SpinDivergence.spinCOne_extension F hF
  let r (z : (G → Amb n) × (H → Amb n)) : (G ⊕ H) → Amb n :=
    Sum.elim z.1 z.2
  have hr : ContDiff ℝ 1 r := by
    apply contDiff_pi.mpr
    rintro (x | x)
    · exact (contDiff_apply ℝ (Amb n) x).comp contDiff_fst
    · exact (contDiff_apply ℝ (Amb n) x).comp contDiff_snd
  refine ⟨F' ∘ r, hF'.comp hr, fun q p => ?_⟩
  have h := (eF' (Sum.elim q p)).eq_of_nhds
  rw [eF]
  have he : ambientConfig (Sum.elim q p) = r (ambientConfig q, ambientConfig p) := by
    funext x
    cases x <;> rfl
  rw [he] at h
  exact h

theorem trace_continuous_left_deriv {F : Config G n → Config H n → ℝ}
    {f : ((G → Amb n) × (H → Amb n)) → ℝ} (hf : ContDiff ℝ 1 f)
    (he : ∀ q p, f (ambientConfig q, ambientConfig p) = F q p) (a : LiftLabel G n) :
    Continuous (fun z : Config G n × Config H n =>
      liftBasisDeriv a (fun q => F q z.2) z.1) := by
  classical
  let P := fun z : (G → Amb n) × (H → Amb n) =>
    (fderiv ℝ (fun u => f (u, z.2)) z.1)
      (siteGenerator a.1 (planeGenerator a.2) z.1)
  have hp : Continuous P := by
    have hs : ContDiff ℝ 1
        (Function.uncurry (fun (z : (G → Amb n) × (H → Amb n)) (u : G → Amb n) =>
          f (u, z.2))) :=
      hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hd := hs.fderiv contDiff_fst (show (0 : WithTop ENat) + 1 ≤ 1 by simp)
    exact hd.continuous.clm_apply
      ((siteGenerator a.1 (planeGenerator a.2)).continuous.comp continuous_fst)
  have h := hp.comp ((LocDerivative.ambientConfig_continuous.comp continuous_fst).prodMk
    (LocDerivative.ambientConfig_continuous.comp continuous_snd))
  convert h using 1
  funext z
  rw [show (fun q => F q z.2) = fun q => f (ambientConfig q, ambientConfig z.2) from
    funext fun q => (he q z.2).symm]
  exact liftBasisDeriv_eq_rotDeriv a
    (F := fun u => f (u, ambientConfig z.2))
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) z.1

theorem trace_continuous_right_deriv {F : Config G n → Config H n → ℝ}
    {f : ((G → Amb n) × (H → Amb n)) → ℝ} (hf : ContDiff ℝ 1 f)
    (he : ∀ q p, f (ambientConfig q, ambientConfig p) = F q p) (a : LiftLabel H n) :
    Continuous (fun z : Config G n × Config H n =>
      liftBasisDeriv a (F z.1) z.2) :=
  (trace_continuous_left_deriv (F := fun p q => F q p)
    (hf.comp (contDiff_snd.prodMk contDiff_fst)) (fun p q => he q p) a).comp continuous_swap

/-- Differentiation of a compactly supported parameter integral in one direction. -/
theorem compact_integral_direction {E D Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {K : E × D → ℝ}
    (hK : ContDiff ℝ (⊤ : ENat) K) {g : Ω → D} (hg : Continuous g) (v w : E) :
    fderiv ℝ (fun v => ∫ q, K (v, g q) ∂μ) v w =
      ∫ q, fderiv ℝ (fun u => K (u, g q)) v w ∂μ := by
  have he := (LocDerivative.compact_integral μ hK hg).2 1 v
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ (fun _ => w)
  have hc : Continuous (fun q : Ω => iteratedFDeriv ℝ 1 (fun u => K (u, g q)) v) :=
    (LocDerivative.continuous_section_jet hK hg 1).comp
      (continuous_const.prodMk continuous_id)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hh := congrArg ev he
  rw [← ev.integral_comp_comm hi] at hh
  simpa only [ev, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply] using hh

/-- Integration of a smooth test against a smooth positive reverse density preserves
smoothness and differentiates by the output score. -/
theorem reverse_test {X : TorusChain} (g : ℕ → StepGrid) (C : ℕ → ℝ)
    (b : ℕ → ℝ) (β : ℝ) (k : ℕ) (hn : 2 ≤ n)
    (hr : ∀ j < k + 1, (g j).IsRegular C ∧ 0 < b j)
    (F : (X.Grp k → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F) :
    ∃ E : (X.Grp (k+1) → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) E ∧
      (∀ V, E (ambientConfig V) =
        ∫ q, F (ambientConfig q) ∂X.locBelow g b β k V) ∧
      ∀ a V, liftBasisDeriv a (fun v => E (ambientConfig v)) V =
        ∫ q, -liftBasisDeriv a (X.liftReverseAction g b β k q) V *
          F (ambientConfig q) ∂X.locBelow g b β k V := by
  classical
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let μ := productUnif (X.Grp k) n
  let : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨d, hd, ed⟩ := LiftTwisted.reverse_smooth (n := n) hn X g C b β k hr
  let K (p : (X.Grp (k+1) → Amb n) × (X.Grp k → Amb n)) :=
    Real.exp (-d (p.2, p.1)) * F p.2
  have hK : ContDiff ℝ (⊤ : ENat) K :=
    ((hd.comp (contDiff_snd.prodMk contDiff_fst)).neg.exp).mul (hF.comp contDiff_snd)
  let E (v : X.Grp (k+1) → Amb n) := ∫ q, K (v, ambientConfig q) ∂μ
  obtain ⟨hE, _⟩ := LocDerivative.compact_integral μ hK
    (LocDerivative.ambientConfig_continuous (G := X.Grp k) (n := n))
  have hw (v : Config (X.Grp (k+1)) n) :=
    reverseAction_withDensity hn X g C b β k hr v
  have hm (v : Config (X.Grp (k+1)) n) :
      Measurable (fun q => ENNReal.ofReal (Real.exp (-X.liftReverseAction g b β k q v))) :=
    (Real.continuous_exp.comp
      (((show LiftTwisted.Smooth (X.liftReverseAction (n := n) g b β k) from
        ⟨d, hd, ed⟩).continuous.comp (continuous_id.prodMk continuous_const)).neg)
      ).measurable.ennreal_ofReal
  refine ⟨E, hE, fun v => ?_, fun a v => ?_⟩
  · rw [hw v, integral_withDensity_eq_integral_toReal_smul (hm v)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [E, K, ed, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, μ]
  · rw [liftBasisDeriv_eq_rotDeriv a (hE.differentiable (by simp)), hw v,
      integral_withDensity_eq_integral_toReal_smul (hm v)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    let w := siteGenerator a.1 (planeGenerator a.2) (ambientConfig v)
    change fderiv ℝ E (ambientConfig v) w = _
    have hh : fderiv ℝ E (ambientConfig v) w =
        ∫ q, fderiv ℝ (fun u => K (u, ambientConfig q)) (ambientConfig v) w ∂μ :=
      compact_integral_direction μ hK LocDerivative.ambientConfig_continuous _ _
    rw [hh]
    change (∫ q, _ ∂productUnif (X.Grp k) n) = _
    apply integral_congr_ae
    filter_upwards [] with q
    let D (u : X.Grp (k+1) → Amb n) := d (ambientConfig q, u)
    have hD : Differentiable ℝ D :=
      (hd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have eD : X.liftReverseAction g b β k q = fun u => D (ambientConfig u) :=
      funext fun u => (ed q u).symm
    rw [eD, liftBasisDeriv_eq_rotDeriv a hD]
    change fderiv ℝ (fun u => Real.exp (-D u) * F (ambientConfig q)) (ambientConfig v) w = _
    have hd' := ((hD (ambientConfig v)).hasFDerivAt.neg.exp.mul_const
      (F (ambientConfig q))).fderiv
    change fderiv ℝ (fun u => Real.exp (-D u) * F (ambientConfig q))
      (ambientConfig v) = _ at hd'
    rw [hd']
    simp only [smul_apply, neg_apply, Pi.neg_apply,
      smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, rotDeriv]
    change _ = Real.exp (-D (ambientConfig v)) * (-fderiv ℝ D (ambientConfig v) w *
      F (ambientConfig q))
    ring

end
end SigmaModel.PointTelescope
