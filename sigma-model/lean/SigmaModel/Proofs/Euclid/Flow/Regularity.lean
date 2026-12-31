module

public import SigmaModel.Proofs.Euclid.Flow.FlowPath
public import SigmaModel.Proofs.Euclid.Noise.Moments
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! EuclidFlowRegularity, P2:L2635. Smooth dependence on the initial point
and polynomial moment bounds on a fixed time interval. -/

public section

namespace SigmaModel
open MeasureTheory Set
open EuclidFlowTools
open scoped ENNReal

noncomputable section

private theorem memLp_one_add_pow {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : Ω → ℝ}
    (hm : ∀ p : NNReal, MemLp m p μ) (hpos : ∀ ξ, 0 ≤ m ξ) (p : NNReal) (k : ℕ) :
    MemLp (fun ξ => (1+m ξ)^k) p μ := by
  cases k with
  | zero => simpa using (memLp_const (μ := μ) (p := (p : ℝ≥0∞)) (1 : ℝ))
  | succ k =>
    let q : NNReal := (k+1 : ℕ)
    have h : MemLp (fun ξ => 1+m ξ) ((p*q : NNReal) : ℝ≥0∞) μ :=
      (memLp_const (1 : ℝ)).add (hm (p*q))
    have hr := h.norm_rpow_div (q : ℝ≥0∞)
    have hq : (q : ℝ≥0∞) ≠ 0 := by simp [q]
    have he : ((p*q : NNReal) : ℝ≥0∞) / (q : ℝ≥0∞) = p := by
      rw [ENNReal.coe_mul, ENNReal.mul_div_cancel_right hq ENNReal.coe_ne_top]
    rw [he] at hr
    convert hr using 1
    ext ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hpos ξ])]
    have hq' : ((q : ℝ≥0∞).toReal) = ((k+1 : ℕ) : ℝ) := by
      simp only [q, ENNReal.coe_natCast, ENNReal.toReal_natCast]
    rw [hq', Real.rpow_natCast]

private theorem lp_scaled_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : NNReal} {f g : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hg : MemLp g p μ) (hf : AEStronglyMeasurable f μ)
    (hb : ∀ ξ, ‖f ξ‖ ≤ a * g ξ) :
    MemLp f p μ ∧ euclidLp μ p f ≤ a * euclidLp μ p g := by
  have hh : MemLp (fun ξ => a * g ξ) p μ := hg.const_mul a
  have hff := hh.mono' hf (Filter.Eventually.of_forall hb)
  refine ⟨hff, ?_⟩
  unfold euclidLp
  have he : eLpNorm f p μ ≤ eLpNorm (fun ξ => a * g ξ) p μ :=
    eLpNorm_mono_real hf hb
  have he' : eLpNorm (fun ξ => a * g ξ) p μ ≤ ‖a‖ₑ * eLpNorm g p μ :=
    eLpNorm_const_smul_le (c := a)
  have hn : ‖a‖ₑ * eLpNorm g p μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hg.eLpNorm_ne_top
  exact (ENNReal.toReal_mono hn (he.trans he')).trans_eq (by
    rw [ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs, abs_of_nonneg ha])

theorem EuclidFlowRegularity.proof : EuclidFlowRegularity.Stmt := by
  intro ι _ _ d γ b W N X hb hN hW hX
  let := N.space
  have : IsProbabilityMeasure N.law := hN.1
  refine ⟨?_, ?_⟩
  · intro ξ t ht
    obtain ⟨S,hrep,hSs,_⟩ := flowPath_representation hN hW hX ht
    let r : Set.Icc (0 : ℝ) t := ⟨t,ht,le_rfl⟩
    have he : (fun z => X ξ z t) = fun z => S (constPathCLM z + noisePath hN ξ) r := by
      funext z
      rw [← hrep ξ z, flowPath_apply]
    rw [he]
    exact (ContinuousMap.evalCLM ℝ r).contDiff.comp (contDiff_path_initial hSs _)
  · intro r p T hp hT
    obtain ⟨S,hrep,hSs,hSj⟩ := flowPath_representation hN hW hX hT
    obtain ⟨C,k,hC,hCb⟩ := hSj r
    obtain ⟨m,hm,hmp,hmb⟩ := EuclidNoiseMoments.proof d b N hb hN T hT
    have hmpos (ξ : N.Ω) : 0 ≤ m ξ :=
      (norm_nonneg (N.path ξ 0)).trans (hmb ξ 0 ⟨le_rfl,hT⟩)
    let g : N.Ω → ℝ := fun ξ => (1+m ξ)^k
    have hg : MemLp g p N.law := memLp_one_add_pow hmp hmpos p k
    have hnoise : Measurable (noisePath (T := T) hN) :=
      ContinuousMap.measurable_iff_eval.mpr fun t => by
        simp only [noisePath_apply]
        exact hN.2.1.comp (measurable_id.prodMk (measurable_const (a := (t : ℝ))))
    refine ⟨C*euclidLp N.law p g,k,mul_nonneg hC ENNReal.toReal_nonneg,fun z t ht => ?_⟩
    let s : Set.Icc (0 : ℝ) T := ⟨t,ht⟩
    have he (ξ : N.Ω) : (fun u => X ξ u t) =
        fun u => S (constPathCLM u + noisePath hN ξ) s := by
      funext u
      rw [← hrep ξ u, flowPath_apply]
    let f : N.Ω → ℝ := fun ξ => ‖iteratedFDeriv ℝ r (fun u => X ξ u t) z‖
    have hfm : Measurable f := by
      have h1 : Continuous (fun a => iteratedFDeriv ℝ r S (constPathCLM z + a)) :=
        (hSs.continuous_iteratedFDeriv (by simp : (r : WithTop ℕ∞) ≤
          (↑(⊤ : ℕ∞) : WithTop ℕ∞))).comp (continuous_const.add continuous_id)
      have h2 := (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin r => (constPathCLM : EuclidCoords ι d →L[ℝ]
          C(Set.Icc (0 : ℝ) T,EuclidCoords ι d)))).continuous.comp h1
      have h3 := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin r => EuclidCoords ι d) _ _ (ContinuousMap.evalCLM ℝ s)).continuous.comp h2
      have h4 := h3.norm.measurable.comp hnoise
      convert h4 using 1
      funext ξ
      dsimp only [f]
      rw [he ξ, iteratedFDeriv_path_initial hSs]
      rfl
    have hbound (ξ : N.Ω) : ‖f ξ‖ ≤ (C*(1+‖z‖)^k)*g ξ := by
      change ‖‖iteratedFDeriv ℝ r (fun u => X ξ u t) z‖‖ ≤ _
      rw [norm_norm, he ξ]
      refine (norm_iteratedFDeriv_path_initial_le hSs ..).trans ((hCb _).trans ?_)
      have hn : ‖noisePath (T := T) hN ξ‖ ≤ m ξ :=
        (ContinuousMap.norm_le _ (hmpos ξ)).mpr fun q => by
          rw [noisePath_apply]
          exact hmb ξ q q.2
      have hc : ‖(constPathCLM z : C(Set.Icc (0 : ℝ) T,EuclidCoords ι d))‖ ≤ ‖z‖ := by
        exact (ContinuousMap.norm_le _ (norm_nonneg z)).mpr fun q => by
          rw [constPathCLM_apply]
      have hf : 1+‖constPathCLM z + noisePath (T := T) hN ξ‖ ≤ (1+‖z‖)*(1+m ξ) := by
        nlinarith [norm_add_le (constPathCLM z) (noisePath (T := T) hN ξ),
          hn, hc, norm_nonneg z, hmpos ξ]
      dsimp [g]
      rw [mul_assoc, ← mul_pow]
      gcongr
    obtain ⟨hfl,hfn⟩ := lp_scaled_bound (by positivity : 0 ≤ C*(1+‖z‖)^k)
      hg hfm.aestronglyMeasurable hbound
    exact ⟨hfl,hfn.trans_eq (by ring)⟩

end
end SigmaModel
