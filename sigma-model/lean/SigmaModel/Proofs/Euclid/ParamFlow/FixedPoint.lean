module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Contracting

/-! Smooth parameter dependence of a locally uniformly contracting fixed point,
for the ordinary integral equation of P2:L2625–2635. -/

public section

namespace SigmaModel.EuclidParamFlowTools

open Filter
open scoped Topology NNReal

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Smoothness of fixed points of a smooth family of contractions near a parameter. -/
theorem contDiffAt_fixedPoint {f : P × E → E} {u : P → E} {p : P}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (p,u p)) {K : ℝ≥0} (hK : K < 1)
    (hc : ∀ᶠ q in 𝓝 p, LipschitzWith K (fun x => f (q,x)))
    (hu : ∀ᶠ q in 𝓝 p, f (q,u q) = u q) :
    ContDiffAt ℝ (⊤ : ℕ∞) u p := by
  let g : P × E → E := fun a => a.2 - f a
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) g (p,u p) := contDiffAt_snd.sub hf
  let A := fderiv ℝ f (p,u p) ∘L ContinuousLinearMap.inr ℝ P E
  have hA : ‖A‖ < 1 := by
    have hh : HasFDerivAt (fun x => f (p,x)) A (u p) :=
      (hf.differentiableAt (by simp)).hasFDerivAt.comp (u p)
        ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    rw [← hh.fderiv]
    exact (norm_fderiv_le_of_lipschitz ℝ (hc.self_of_nhds)).trans_lt
      (by exact_mod_cast hK)
  have hinv : (fderiv ℝ g (p,u p) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible := by
    have hd := (hasFDerivAt_snd (p := (p,u p)) (𝕜 := ℝ)).sub
      ((hf.differentiableAt (by simp)).hasFDerivAt)
    have hdf : HasFDerivAt g _ (p,u p) := hd
    rw [hdf.fderiv]
    have heq : (ContinuousLinearMap.snd ℝ P E - fderiv ℝ f (p,u p)) ∘L
        ContinuousLinearMap.inr ℝ P E = 1 - A := by
      ext x
      rfl
    rw [heq]
    obtain ⟨a, ha⟩ := IsUnit.one_sub_of_norm_lt_one hA
    exact ⟨ContinuousLinearEquiv.ofUnit a, ha⟩
  have hne : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hg.contDiffAt_implicitFunction hne hinv
  apply hs.congr_of_eventuallyEq
  filter_upwards [hg.eventually_apply_implicitFunction hne hinv, hu, hc] with q hq hqu hqc
  have hzero : g (p,u p) = 0 := sub_eq_zero.mpr hu.self_of_nhds.symm
  have hfix : g (q,hg.implicitFunction hne hinv q) = 0 := hq.trans hzero
  have hfix' : f (q,hg.implicitFunction hne hinv q) = hg.implicitFunction hne hinv q :=
    (sub_eq_zero.mp hfix).symm
  let hcon : ContractingWith K (fun x => f (q,x)) := ⟨hK,hqc⟩
  exact (hcon.fixedPoint_unique hqu).trans (hcon.fixedPoint_unique hfix').symm

end SigmaModel.EuclidParamFlowTools
