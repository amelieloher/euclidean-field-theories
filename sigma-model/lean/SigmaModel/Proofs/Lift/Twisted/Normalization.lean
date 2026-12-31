module

public import SigmaModel.Proofs.Lift.Twisted.Smooth
public import SigmaModel.Proofs.Loc.History.Bayes
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Differentiated conditional normalization (L4111–L4117). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix
namespace SigmaModel.LiftTwisted

open Bg Tools
open Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

private theorem compact_integral_direction {E D Ω : Type*}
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

private theorem output_product_derivative
    (D F : Config G n → Config H n → ℝ)
    {d f : ((G → Amb n) × (H → Amb n)) → ℝ}
    (hd : ContDiff ℝ (⊤ : ENat) d) (hf : ContDiff ℝ (⊤ : ENat) f)
    (ed : ∀ q V, d (ambientConfig q, ambientConfig V) = D q V)
    (ef : ∀ q V, f (ambientConfig q, ambientConfig V) = F q V)
    (α : LiftLabel H n) (q : Config G n) (V : Config H n) :
    rotDeriv α.1 (planeGenerator α.2)
      (fun v => Real.exp (-d (ambientConfig q, v)) * f (ambientConfig q, v))
      (ambientConfig V) =
      Real.exp (-D q V) *
        (liftBasisDeriv α (F q) V - liftBasisDeriv α (D q) V * F q V) := by
  let df := fun v : H → Amb n => d (ambientConfig q, v)
  let ff := fun v : H → Amb n => f (ambientConfig q, v)
  have hdf : Differentiable ℝ df :=
    (hd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hff : Differentiable ℝ ff :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have dtrace : D q = fun v => df (ambientConfig v) := funext fun v => (ed q v).symm
  have ftrace : F q = fun v => ff (ambientConfig v) := funext fun v => (ef q v).symm
  rw [dtrace, ftrace, liftBasisDeriv_eq_rotDeriv α hdf, liftBasisDeriv_eq_rotDeriv α hff]
  let w := siteGenerator α.1 (planeGenerator α.2) (ambientConfig V)
  change fderiv ℝ (fun v => Real.exp (-df v) * ff v) (ambientConfig V) w = _
  have hp := ((hdf (ambientConfig V)).hasFDerivAt.neg.exp.mul
    (hff (ambientConfig V)).hasFDerivAt).fderiv
  change fderiv ℝ (fun v => Real.exp (-df v) * ff v) (ambientConfig V) = _ at hp
  rw [hp]
  simp [rotDeriv, w]
  ring

private theorem output_derivative (D F : Config G n → Config H n → ℝ)
    (hD : Smooth D) (hF : Smooth F)
    (μ : Measure (Config G n)) [IsFiniteMeasure μ]
    (α : LiftLabel H n) (V : Config H n) :
    liftBasisDeriv α (fun v => ∫ q, Real.exp (-D q v) * F q v ∂μ) V =
      ∫ q, Real.exp (-D q V) *
        (liftBasisDeriv α (F q) V - liftBasisDeriv α (D q) V * F q V) ∂μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨d, hd, ed⟩ := hD
  obtain ⟨f, hf, ef⟩ := hF
  let K : ((H → Amb n) × (G → Amb n)) → ℝ :=
    fun p => Real.exp (-d (p.2, p.1)) * f (p.2, p.1)
  have hK : ContDiff ℝ (⊤ : ENat) K :=
    ((hd.comp (contDiff_snd.prodMk contDiff_fst)).neg.exp).mul
      (hf.comp (contDiff_snd.prodMk contDiff_fst))
  let E := fun v : H → Amb n => ∫ q, K (v, ambientConfig q) ∂μ
  obtain ⟨hE, he⟩ := LocDerivative.compact_integral μ hK
    (LocDerivative.ambientConfig_continuous (G := G) (n := n))
  have htrace : (fun v => ∫ q, Real.exp (-D q v) * F q v ∂μ) =
      fun v => E (ambientConfig v) := by
    funext v
    simp only [E, K, ed, ef]
  rw [htrace, liftBasisDeriv_eq_rotDeriv α (hE.differentiable (by simp))]
  unfold rotDeriv
  change fderiv ℝ (fun v => ∫ q, K (v, ambientConfig q) ∂μ) (ambientConfig V) _ = _
  rw [compact_integral_direction μ hK LocDerivative.ambientConfig_continuous]
  apply integral_congr_ae
  filter_upwards [] with q
  exact output_product_derivative D F hd hf ed ef α q V

private theorem integral_twist (hn : 2 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (hr : ∀ k < i + 1, (g k).IsRegular A ∧ 0 < b k)
    (U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n) (hU : LiftSmoothKernel U)
    (a : LiftLabel (X.Grp (i + 1)) n → ℝ)
    (F : Config (X.Grp i) n → Config (X.Grp (i + 1)) n → ℝ) (hF : Smooth F)
    (V : Config (X.Grp (i + 1)) n) :
    let π := X.locBelow g b β i
    (∫ q, (liftAlong U a F q V - X.liftError g b β i U a q V * F q V) ∂π V) =
      ∑ α, a α * liftBasisDeriv α (fun v => ∫ q, F q v ∂π v) V := by
  intro π
  let D := X.liftReverseAction (n := n) g b β i
  have hD : Smooth D := reverse_smooth hn X g A b β i hr
  let B := LocHistoryProof.bayesKernel (n := n) X g b β i
  let : IsMarkovKernel B :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof A hn hr i (by omega)
  have hprob (v : Config (X.Grp (i + 1)) n) : IsProbabilityMeasure (π v) := by
    rw [show π v = B v from
      (LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof A hn hr i (by omega) v).symm]
    infer_instance
  let μ := productUnif (X.Grp i) n
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  have hw (v : Config (X.Grp (i + 1)) n) :
      π v = μ.withDensity (fun q => ENNReal.ofReal (Real.exp (-D q v))) :=
    reverseAction_withDensity hn X g A b β i hr v
  have hweight (v : Config (X.Grp (i + 1)) n) :
      Measurable (fun q => ENNReal.ofReal (Real.exp (-D q v))) := by
    have hdv : Continuous (fun q => D q v) :=
      hD.continuous.comp (continuous_id.prodMk continuous_const)
    exact (Real.continuous_exp.comp hdv.neg).measurable.ennreal_ofReal
  have hmean (v : Config (X.Grp (i + 1)) n) :
      (∫ q, F q v ∂π v) = ∫ q, Real.exp (-D q v) * F q v ∂μ := by
    rw [hw, integral_withDensity_eq_integral_toReal_smul
      (hweight v) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  let L (α : LiftLabel (X.Grp i) n) q v :=
    (U q v *ᵥ a) α * liftBasisDeriv α (fun p => F p v) q
  let K (α : LiftLabel (X.Grp i) n) q v :=
    ((U q v *ᵥ a) α * liftBasisDeriv α (fun p => D p v) q -
      liftBasisDeriv α (fun p => (U p v *ᵥ a) α) q) * F q v
  let R (α : LiftLabel (X.Grp (i + 1)) n) q v :=
    a α * (liftBasisDeriv α (F q) v - liftBasisDeriv α (D q) v * F q v)
  have hL (α) : Smooth (L α) :=
    (coeff_smooth hU a α).mul (basisDeriv_smooth_left α hF)
  have hK (α) : Smooth (K α) :=
    (((coeff_smooth hU a α).mul (basisDeriv_smooth_left α hD)).sub
      (basisDeriv_smooth_left α (coeff_smooth hU a α))).mul hF
  have hR (α) : Smooth (R α) := (Smooth.const _).mul
    (Smooth.sub (basisDeriv_smooth_right α hF)
      (Smooth.mul (basisDeriv_smooth_right α hD) hF))
  have hIBP (α) : (∫ q, L α q V ∂π V) = ∫ q, K α q V ∂π V := by
    obtain ⟨f, hf, ef⟩ := hF
    obtain ⟨c, hc, ec⟩ := coeff_smooth hU a α
    have he := reverse_integral_by_parts hn X g A b β i hr V α.1
      (planeGenerator α.2) (LocFreeMoment.spinGenerator_skew _ _)
      (fun q => F q V) (fun q => (U q V *ᵥ a) α)
      ⟨fun p => f (p, ambientConfig V),
        (hf.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp), fun q => ef q V⟩
      ⟨fun p => c (p, ambientConfig V),
        (hc.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp), fun q => ec q V⟩ 1
    simpa only [L, K, π, D, liftBasisDeriv, one_mul] using he.2.2
  have houtput (α) : (∫ q, R α q V ∂π V) =
      a α * liftBasisDeriv α (fun v => ∫ q, F q v ∂π v) V := by
    simp_rw [hmean]
    rw [output_derivative D F hD hF μ α V, hw]
    rw [integral_withDensity_eq_integral_toReal_smul
      (hweight V) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with q
    simp only [R, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    ring
  have he (q) : liftAlong U a F q V - X.liftError g b β i U a q V * F q V =
      (∑ α, L α q V) - (∑ α, K α q V) + ∑ α, R α q V := by
    unfold liftAlong TorusChain.liftError liftJointDiv liftDiv
    simp only [L, K, R, D, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp only [← mul_assoc, ← Finset.sum_mul]
    ring
  simp_rw [he]
  let : IsProbabilityMeasure (π V) := hprob V
  have hli := (Smooth.sum hL).integrable V (π V)
  have hki := (Smooth.sum hK).integrable V (π V)
  have hri := (Smooth.sum hR).integrable V (π V)
  rw [integral_add (f := fun q => (∑ α, L α q V) - ∑ α, K α q V)
    (g := fun q => ∑ α, R α q V) (hli.sub hki) hri,
    integral_sub hli hki]
  rw [integral_finsetSum _ (fun α _ => (hL α).integrable V (π V)),
    integral_finsetSum _ (fun α _ => (hK α).integrable V (π V)),
    integral_finsetSum _ (fun α _ => (hR α).integrable V (π V))]
  simp only [hIBP, sub_self, zero_add, houtput]

private theorem iterate_smooth {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (a : LiftLabel H n → ℝ) {Z : Config G n → Config H n → ℝ} (hZ : Smooth Z)
    (p : ℕ) :
    Smooth ((fun F q v => liftAlong U a F q v - Z q v * F q v)^[p] (fun _ _ => 1)) := by
  induction p with
  | zero => simpa only [Function.iterate_zero_apply] using (Smooth.const (G := G)
      (H := H) (n := n) 1)
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    exact Smooth.sub (liftAlong_smooth hU a ih) (hZ.mul ih)

private theorem basisDeriv_const (α : LiftLabel H n) (c : ℝ) (V : Config H n) :
    liftBasisDeriv α (fun _ => c) V = 0 := by
  rw [show (fun _ : Config H n => c) = fun v => (fun _ : H → Amb n => c) (ambientConfig v)
    from rfl, liftBasisDeriv_eq_rotDeriv α (differentiable_const c)]
  simp [rotDeriv]

end
end SigmaModel.LiftTwisted

namespace SigmaModel

open LiftTwisted in
theorem LiftTwistedNormalization.proof : LiftTwistedNormalization.Stmt := by
  intro n hn g A b β J X hc hr i hi U hU a V p
  let D := X.liftReverseAction (n := n) g b β i
  let Z := X.liftError g b β i U a
  let twist := fun F q v => liftAlong U a F q v - Z q v * F q v
  let π := X.locBelow (n := n) g b β i
  have hr' : ∀ k < i + 1, (g k).IsRegular A ∧ 0 < b k :=
    fun k hk => hr k (by omega)
  have hZ : Smooth Z := jointDiv_smooth hU a (reverse_smooth (by omega) X g A b β i hr')
  let B := LocHistoryProof.bayesKernel (n := n) X g b β i
  let : IsMarkovKernel B :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof A (by omega) hr i hi
  have hprob (v : Config (X.Grp (i+1)) n) : IsProbabilityMeasure (π v) := by
    rw [show π v = B v from
      (LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof A (by omega) hr i hi v).symm]
    infer_instance
  have hs (k : ℕ) : Smooth (twist^[k] (fun _ _ => 1)) := iterate_smooth hU a hZ k
  let : IsProbabilityMeasure (π V) := hprob V
  refine ⟨(hs (p+1)).integrable V (π V), ?_⟩
  have hzero (k : ℕ) (v : Config (X.Grp (i+1)) n) :
      (∫ q, (twist^[k+1] (fun _ _ => 1)) q v ∂π v) = 0 := by
    induction k generalizing v with
    | zero =>
      rw [Function.iterate_succ_apply']
      have h := integral_twist (by omega) X g A b β i hr' U hU a (fun _ _ => 1)
        (Smooth.const 1) v
      rw [Function.iterate_zero_apply]
      change (∫ q, twist (fun _ _ => 1) q v ∂π v) = 0
      rw [h]
      have he : (fun v => ∫ q, (1 : ℝ) ∂π v) = fun _ => 1 := by
        funext v
        let : IsProbabilityMeasure (π v) := hprob v
        simp
      rw [he]
      simp only [basisDeriv_const, mul_zero, Finset.sum_const_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := integral_twist (by omega) X g A b β i hr' U hU a
        (twist^[k+1] (fun _ _ => 1)) (hs (k+1)) v
      rw [h]
      have he : (fun v => ∫ q, (twist^[k+1] (fun _ _ => 1)) q v ∂π v) = fun _ => 0 :=
        funext ih
      rw [he]
      simp only [basisDeriv_const, mul_zero, Finset.sum_const_zero]
  exact hzero p V

end SigmaModel



