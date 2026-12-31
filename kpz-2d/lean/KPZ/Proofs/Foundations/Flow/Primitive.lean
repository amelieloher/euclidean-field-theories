module

public import KPZ.Statements.Foundations.NoiseCalculus
public import KPZ.Proofs.Foundations.Flow.Primitive.SupMoment
import KPZ.Proofs.Foundations.Flow.Primitive.JetVersion
import KPZ.Proofs.Foundations.Flow.RegularDeriv
import KPZ.Proofs.Foundations.Flow.SmoothVersion.Derivatives
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import KPZ.Proofs.Common.Noise

/-!
# The spatially smooth noise primitive

Build continuous versions of the coordinate derivatives jointly in time
and space. The spatial integral identities pass from rational times to
every time and identify these versions with the derivatives of the primitive.
The primitive has the increments in Section 8.2 and is
normalised at zero as in Step 1 of the proof of Proposition 5.1.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Interval

namespace KPZ.Foundations

open Primitive

private theorem ae_eq_everywhere {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Coord → Ω → ℝ} (h : ∀ x, f x =ᵐ[P] g x)
    (hf : ∀ᵐ ω ∂P, Continuous (fun x => f x ω))
    (hg : ∀ᵐ ω ∂P, Continuous (fun x => g x ω)) :
    ∀ᵐ ω ∂P, ∀ x, f x ω = g x ω := by
  filter_upwards [ae_all_iff.2 (fun n => h (denseSeq Coord n)), hf, hg] with ω he hf hg
  intro x
  exact (denseRange_denseSeq Coord).induction_on x (isClosed_eq hf hg) he

private theorem coordinate_increment {f : Coord → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (α : List (Fin 2)) (i : Fin 2) (x : Coord) (r : ℝ) :
    coordDeriv α f (x + r • Pi.single i 1) - coordDeriv α f x =
      ∫ θ in (0 : ℝ)..r, coordDeriv (i :: α) f (x + θ • Pi.single i 1) := by
  let e : Coord := Pi.single i 1
  let g := coordDeriv α f
  have hd (θ : ℝ) : HasDerivAt (fun a : ℝ => g (x + a • e))
      (coordDeriv (i :: α) f (x + θ • e)) θ := by
    have ha : HasDerivAt (fun a : ℝ => x + a • e) e θ := by
      simpa only [one_smul] using ((hasDerivAt_id' θ).smul_const e).const_add x
    exact ((smooth_coordDeriv α hf).differentiable (by simp)).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt θ ha
  have hc : Continuous fun θ : ℝ => coordDeriv (i :: α) f (x + θ • e) :=
    (smooth_coordDeriv (i :: α) hf).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  simpa only [zero_smul, add_zero, g, e] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (hc.intervalIntegrable 0 r)).symm

private theorem joint_continuous_iterated {f : ℝ → Coord → ℝ}
    (hf : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (f t))
    (hC : ∀ α, Continuous (fun z : ℝ × Coord => coordDeriv α (f z.1) z.2)) (j : ℕ) :
    Continuous (fun z : ℝ × Coord => iteratedFDeriv ℝ j (f z.1) z.2) := by
  classical
  let E := Coord [×j]→L[ℝ] ℝ
  let D (z : ℝ × Coord) : E := iteratedFDeriv ℝ j (f z.1) z.2
  have hword (α : List (Fin 2)) (hα : α.length = j) :
      Continuous (fun z => D z (fun i => Pi.single (α.get (Fin.cast hα.symm i)) 1)) := by
    subst j
    simpa only [D, Fin.cast_refl, id_eq, coordDeriv_eq _ (hf _)] using hC α
  have hentry (u : Fin j → Fin 2) :
      Continuous (fun z => D z (fun i => Pi.single (u i) 1)) := by
    simpa only [List.get_ofFn, Fin.cast_cast, Fin.cast_refl, id_eq] using
      hword (List.ofFn u) List.length_ofFn
  have hop (A : E) : ‖A‖ ≤ ∑ u : Fin j → Fin 2, ‖A (fun i => Pi.single (u i) 1)‖ := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro x
    have hsum (i : Fin j) : (∑ a : Fin 2, x i a • Pi.single a (1 : ℝ)) = x i := by
      ext a
      simp [Finset.sum_apply, Pi.single_apply]
    have hexpand := A.map_sum (fun i (a : Fin 2) => x i a • Pi.single a (1 : ℝ))
    simp_rw [hsum] at hexpand
    rw [hexpand, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [A.map_smul_univ, norm_smul, mul_comm, norm_prod]
    gcongr with i
    exact norm_le_pi_norm (x i) (u i)
  apply continuous_iff_continuousAt.2
  intro z
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have htop : Tendsto (fun w : ℝ × Coord =>
      ∑ u : Fin j → Fin 2, ‖D w (fun i => Pi.single (u i) 1) - D z (fun i => Pi.single (u i) 1)‖)
      (nhds z) (nhds 0) := by
    have hc : Continuous (fun w : ℝ × Coord =>
        ∑ u : Fin j → Fin 2, ‖D w (fun i => Pi.single (u i) 1) - D z (fun i => Pi.single (u i) 1)‖) :=
      continuous_finsetSum _ fun u _ => ((hentry u).sub continuous_const).norm
    simpa only [sub_self, norm_zero, Finset.sum_const_zero] using hc.tendsto z
  exact squeeze_zero (fun _ => norm_nonneg _) (fun w => hop (D w - D z)) htop

private theorem smooth_from_jets {Y : List (Fin 2) → ℝ → Coord → ℝ}
    (hC : ∀ α, Continuous (fun z : ℝ × Coord => Y α z.1 z.2))
    (hQ : ∀ t : ℚ, ∃ f : Coord → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∀ α x, Y α (t : ℝ) x = coordDeriv α f x) :
    (∀ t, ContDiff ℝ (⊤ : ℕ∞) (Y [] t)) ∧
      ∀ j, Continuous (fun z : ℝ × Coord => iteratedFDeriv ℝ j (Y [] z.1) z.2) := by
  have hslice (α : List (Fin 2)) (t : ℝ) : Continuous (Y α t) :=
    (hC α).comp (continuous_const.prodMk continuous_id)
  have hI (t : ℝ) (α : List (Fin 2)) (i : Fin 2) (x : Coord) (r : ℝ) :
      Y α t (x + r • Pi.single i 1) - Y α t x =
        ∫ θ in (0 : ℝ)..r, Y (i :: α) t (x + θ • Pi.single i 1) := by
    have hc : Continuous (fun t : ℝ =>
        ∫ θ in (0 : ℝ)..r, Y (i :: α) t (x + θ • Pi.single i 1)) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      exact (hC (i :: α)).comp (continuous_fst.prodMk
        (continuous_const.add (continuous_snd.smul continuous_const)))
    refine Rat.denseRange_cast.induction_on t
      (isClosed_eq (((hC α).comp (continuous_id.prodMk continuous_const)).sub
        ((hC α).comp (continuous_id.prodMk continuous_const))) hc) ?_
    intro q
    obtain ⟨f, hf, he⟩ := hQ q
    simp_rw [he]
    exact coordinate_increment hf α i x r
  have hs (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Y [] t) :=
    contDiff_iff_forall_nat_le.2 fun _ _ =>
      (SmoothVersion.derivatives_of_increments (fun α => Y α t)
        (fun α _ => hslice α t) (fun α _ => hI t α)).1
  refine ⟨hs, joint_continuous_iterated hs (fun α => ?_)⟩
  have he (t : ℝ) (β : List (Fin 2)) : coordDeriv β (Y [] t) = Y β t := by
    induction β with
    | nil => rfl
    | cons i β ih =>
      funext x
      let e : Coord := Pi.single i 1
      have ha : HasDerivAt (fun a : ℝ => x + a • e) e 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
      have hd := ((smooth_coordDeriv β (hs t)).differentiable (by simp)).differentiableAt
        (x := x + (0 : ℝ) • e) |>.hasFDerivAt.comp_hasDerivAt 0 ha
      rw [ih, zero_smul, add_zero] at hd
      have hc : Continuous (fun a : ℝ => Y (i :: β) t (x + a • e)) :=
        (hslice _ _).comp (continuous_const.add (continuous_id.smul continuous_const))
      have h := (hc.integral_hasStrictDerivAt 0 0).hasDerivAt.add_const (Y β t x)
      have heq : (fun a : ℝ => (∫ θ in (0 : ℝ)..a, Y (i :: β) t (x + θ • e)) + Y β t x) =
          fun a => Y β t (x + a • e) := by
        funext a
        rw [← hI t β i x a, sub_add_cancel]
      rw [heq, zero_smul, add_zero] at h
      simpa only [coordDeriv, ih, e] using hd.unique h
  simpa only [he] using hC α

/-- A periodic primitive of the noise with jointly continuous spatial derivatives. -/
public theorem noisePrimitive : NoisePrimitive.Stmt := by
  classical
  intro η d v l hd hv hdl _ Ω _ P _ ξ hξ
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let g := signedProfile η d v l
  have hg (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (g t) := smooth_signedProfile hd hv hl t
  choose Y hYm hYe hYc using fun α =>
    jet_version (η := η) hd hv hl hξ.toIsWhiteNoise α
  have hYmAll (t : ℝ) : ∀ᵐ ω ∂P, ∀ α x, Y α t x ω = ξ (coordDeriv α (g t) x) ω := by
    apply ae_all_iff.2
    intro α
    apply ae_eq_everywhere (hYe α t)
    · exact Eventually.of_forall fun ω => (hYc α ω).comp (continuous_const.prodMk continuous_id)
    · exact hξ.continuous_smooth 2 _ (smooth_coordDeriv α (hg t))
  have hQ : ∀ᵐ ω ∂P, ∀ t : ℚ, ∃ f : Coord → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∀ α x, Y α (t : ℝ) x ω = coordDeriv α f x := by
    apply ae_all_iff.2
    intro q
    filter_upwards [hYmAll q, regularDeriv l Ω P ξ hξ 2 _ (hg q),
      ae_noise_coordinate hξ (hg q)] with ω he hs hj
    exact ⟨fun x => ξ (g q x) ω, hs.1, fun α x => (he α x).trans (hj α x).symm⟩
  let W₁ (t : ℝ) (ω : Ω) : Height :=
    ⟨fun x => Y [] t (plane.symm x) ω,
      (hYc [] ω).comp (continuous_const.prodMk plane.symm.continuous)⟩
  let W (t : ℝ) (ω : Ω) : Height := W₁ t ω - W₁ 0 ω
  have hWm (t : ℝ) : Measurable (W t) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro x
    exact (hYm [] t (plane.symm x)).sub (hYm [] 0 (plane.symm x))
  have hzero : ∀ᵐ ω ∂P, W₁ 0 ω = 0 := by
    filter_upwards [hYmAll 0, hξ.toIsWhiteNoise.ae_eval_smul_add 1 0 0] with ω he hz
    ext x
    have hz' : ξ 0 ω = 0 := by simpa only [one_smul, zero_add, one_mul, left_eq_add] using hz
    change Y [] 0 (plane.symm x) ω = 0
    rw [he, coordDeriv, show g 0 (plane.symm x) = 0 by
      simp only [g, signedProfile, ite_eq_left (show (0 : ℝ) ≤ 0 from le_rfl)]
      exact profile_self hd hv hl 0 _, hz']
  have hperiod : ∀ᵐ ω ∂P, ∀ t, IsPeriodic l (W₁ t ω) := by
    have hraw (q : ℚ) : ∀ᵐ ω ∂P, ∀ x, Y [] (q : ℝ) x ω = ξ (g q x) ω :=
      (hYmAll q).mono fun _ he x => he [] x
    filter_upwards [ae_all_iff.2 hraw] with ω he t a ha x
    change Y [] t (plane.symm (x + a)) ω = Y [] t (plane.symm x) ω
    refine Rat.denseRange_cast.induction_on t (isClosed_eq
      ((hYc [] ω).comp (continuous_id.prodMk continuous_const))
      ((hYc [] ω).comp (continuous_id.prodMk continuous_const))) ?_
    intro q
    rw [he q, he q, map_add]
    have hp (s t : ℝ) := profile_periodic (η := η) (d := d) (v := v) s t ha (plane.symm x)
    dsimp only [g, signedProfile]
    split_ifs <;> rw [hp]
  refine ⟨W, hWm, fun ω => sub_self (W₁ 0 ω), ?_, ?_⟩
  · intro s t hst
    have hnoise : ∀ᵐ ω ∂P, Continuous (fun x => ξ (profile η d v l s t x) ω) :=
      hξ.continuous_smooth 2 _ (smooth_profile hd hv hl s t)
    have hinc (x : Coord) : (fun ω => Y [] t x ω - Y [] s x ω) =ᵐ[P]
        ξ (profile η d v l s t x) := by
      filter_upwards [hYe [] t x, hYe [] s x, IsWhiteNoise.ae_eval_sub hξ.toIsWhiteNoise (g t x)
        (g s x)]
        with
        ω ht hs hh
      rw [ht, hs, coordDeriv, coordDeriv, hh]
      exact congrArg (fun u => ξ u ω) (congrFun (signedProfile_sub hd hv hl hst) x)
    have hY (ω : Ω) (r : ℝ) : Continuous (fun x => Y [] r x ω) :=
      (hYc [] ω).comp (continuous_const.prodMk continuous_id)
    filter_upwards [ae_eq_everywhere hinc (Eventually.of_forall fun ω => (hY ω t).sub (hY ω s))
      hnoise] with ω he x
    change (Y [] t (plane.symm x) ω - Y [] 0 (plane.symm x) ω) -
      (Y [] s (plane.symm x) ω - Y [] 0 (plane.symm x) ω) = _
    rw [sub_sub_sub_cancel_right, he]
    simp only [noiseField, profile, ContinuousLinearEquiv.apply_symm_apply]
  · filter_upwards [hzero, hperiod, hQ] with ω hz hp hq
    have hW (t : ℝ) : W t ω = W₁ t ω := by change W₁ t ω - W₁ 0 ω = _; rw [hz, sub_zero]
    obtain ⟨hs, hj⟩ := smooth_from_jets (Y := fun α t x => Y α t x ω) (fun α => hYc α ω) hq
    refine ⟨fun t => hW t ▸ hp t, fun t => ?_, fun j => ?_⟩
    · rw [hW]
      exact (hs t).comp plane.symm.contDiff
    · simp_rw [hW]
      have hcomp (z : ℝ × Plane) :
          iteratedFDeriv ℝ j (W₁ z.1 ω) z.2 =
            (iteratedFDeriv ℝ j (fun x => Y [] z.1 x ω) (plane.symm z.2)).compContinuousLinearMap
              (fun _ => plane.symm.toContinuousLinearMap) :=
        plane.symm.toContinuousLinearMap.iteratedFDeriv_comp_right (hs z.1) z.2
          (by exact_mod_cast le_top)
      simp_rw [hcomp]
      exact (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin j => plane.symm.toContinuousLinearMap)).continuous.comp
          ((hj j).comp (continuous_fst.prodMk (plane.symm.continuous.comp continuous_snd)))

end KPZ.Foundations
