module

public import SigmaModel.Proofs.Euclid.ParamFlow.Picard
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth dependence in the Banach space of continuous paths on compact
intervals, for the finite-time parameter response of P2:L2625–2635. -/

public section

namespace SigmaModel.EuclidParamFlowTools

open Set Filter
open scoped Topology NNReal

noncomputable section

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function smooth on an open parameter chart admits a globally smooth
extension agreeing on a neighborhood of a given parameter, for all spatial arguments. -/
theorem exists_smooth_chart_extension {U : Set P} (hU : IsOpen U) {p : P} (hp : p ∈ U)
    {f : P → E → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (U ×ˢ univ)) :
    ∃ g : P → E → E, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) ∧
      ∀ᶠ q in 𝓝 p, ∀ x, g q x = f q x := by
  obtain ⟨r,hr,hsub⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  let b : ContDiffBump (toEuclidean p) :=
    ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g : P → E → E := fun q x => b (toEuclidean q) • f q x
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y.1 ∈ U
    · have hh := hf.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)
      exact ((b.contDiff.comp (toEuclidean.contDiff.comp contDiff_fst)).contDiffAt.smul hh)
    · have hy' : toEuclidean y.1 ∉ Metric.closedBall (toEuclidean p) r :=
        fun hm => hy (hsub hm)
      have hloc := (Metric.isClosed_closedBall.isOpen_compl.preimage
        (toEuclidean.continuous.comp continuous_fst)).mem_nhds hy'
      apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [hloc] with q hq
      have hq' : r ≤ dist (toEuclidean q.1) (toEuclidean p) :=
        le_of_lt (lt_of_not_ge (show ¬ dist (toEuclidean q.1) (toEuclidean p) ≤ r from hq))
      change b (toEuclidean q.1) • f q.1 q.2 = 0
      rw [b.zero_of_le_dist hq',zero_smul]
  · have he := toEuclidean.continuous.continuousAt (x := p)
    filter_upwards [he.eventually b.eventuallyEq_one] with q hq
    intro x
    change b (toEuclidean q) • f q x = f q x
    rw [show b (toEuclidean q) = 1 from hq,one_smul]

variable [FiniteDimensional ℝ E] [CompleteSpace E] {T : ℝ}

/-- A continuous path family solving the integral equation is smooth as a map
into continuous paths, under locally uniform Lipschitz and smoothness hypotheses. -/
theorem contDiffAt_path_solution {U : Set P} (hU : IsOpen U) {p : P} (hp : p ∈ U)
    {f : P → E → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (U ×ˢ univ))
    {K : ℝ≥0} (hK : ∀ᶠ q in 𝓝 p, LipschitzWith K (f q))
    (hT : 0 ≤ T) (w : C(Icc 0 T,E)) (u : P → C(Icc 0 T,E))
    (hu : ∀ᶠ q in 𝓝 p, ∀ t : Icc 0 T, u q t = w t +
      ∫ s in 0..(t : ℝ), f q (u q (projIcc 0 T hT s))) :
    ContDiffAt ℝ (⊤ : ℕ∞) u p := by
  obtain ⟨g,hg,hgf⟩ := exists_smooth_chart_extension hU hp hf
  let a := 2 * ((K : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hKa : (K : ℝ) ≤ a / 2 := by dsimp [a]; linarith
  let v := fun q => weightPath (-a) (u q)
  let F := weightedPicard hT a w g hg.continuous
  have hFc : ∀ᶠ q in 𝓝 p, LipschitzWith (1/2) (fun x => F (q,x)) := by
    filter_upwards [hK,hgf] with q hq hgq
    have hgq' : g q = f q := funext hgq
    exact (weightedPicard_contract hT a ha w g hg.continuous q
      (hgq' ▸ hq) hKa).toLipschitzWith
  have hFu : ∀ᶠ q in 𝓝 p, F (q,v q) = v q := by
    filter_upwards [hu,hgf] with q hq hgq
    ext t
    change weightedPicard hT a w g hg.continuous (q,v q) t = weightPath (-a) (u q) t
    rw [weightedPicard_apply, weightPath_apply,hq]
    congr 1
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.2.1]
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans t.2.2⟩
    change g q (Real.exp (a*s) • weightPath (-a) (u q) (projIcc 0 T hT s)) = _
    simp only [projIcc_of_mem hT hsT, weightPath_apply, hgq,smul_smul, ← Real.exp_add]
    rw [show a*s + -a*s = 0 by ring,Real.exp_zero,one_smul]
  have hv := contDiffAt_fixedPoint (u := v)
    (weightedPicard_smooth hT a w g hg).contDiffAt (by norm_num) hFc hFu
  apply ((weightPath a (E := E) (T := T)).contDiff.contDiffAt.comp p hv).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro q
  ext t
  change u q t = weightPath a (weightPath (-a) (u q)) t
  simp only [weightPath_apply,smul_smul,← Real.exp_add]
  rw [show a*(t : ℝ) + -a*(t : ℝ) = 0 by ring,Real.exp_zero,one_smul]

end

end SigmaModel.EuclidParamFlowTools
