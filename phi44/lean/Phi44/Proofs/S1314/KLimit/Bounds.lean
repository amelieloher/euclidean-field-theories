module

public import Phi44.Statements.S1314.Kernel
import Phi44.Proofs.P1.Walk.Geometry
import Phi44.Proofs.P1.Walk.Kernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Bounds for the infinite-volume kernel

The bound on the total mass passes to every finite set at paper line
4539. Together with positivity it bounds the Fourier sum in (e.AR).
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs.KLimit

public theorem walkKernel_le_poissonTail {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    walkKernel t x ≤ poissonTail (8 * t) (siteNormInf x) := by
  have hx : siteNormInf x ≤ siteDistOne x 0 := by
    refine Finset.sup_le_iff.2 fun i hi => ?_
    unfold siteDistOne
    simp only [Pi.zero_apply, sub_zero]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le ((x j).natAbs)) hi
  have htail : expTail t (siteDistOne x 0) ≤ expTail t (siteNormInf x) := by
    unfold expTail
    refine (Walk.expTail_summable ht _).tsum_le_tsum (fun n => ?_) (Walk.expTail_summable ht _)
    by_cases hn : siteDistOne x 0 ≤ n
    · simp only [hn, hx.trans hn, ite_true, le_refl]
    · simp only [hn, ite_false]
      split_ifs <;> positivity
  have hpois : poissonTail (8 * t) (siteNormInf x) =
      Real.exp (-(8 * t)) * expTail t (siteNormInf x) := by
    rw [poissonTail, expTail, ← tsum_mul_left]
    apply tsum_congr
    intro n
    split_ifs <;> ring
  rw [Walk.walkKernel_eq_raw, hpois]
  exact mul_le_mul_of_nonneg_left ((Walk.rawKernel_le_tail ht x).trans htail) (Real.exp_pos _).le

/-- A fixed finite set of lattice sites injects into a torus for all large
enough sides, so the mass bound passes by finite sums. -/
public theorem summable_and_tsum_le_of_torus_limit {L : ℕ → ℕ} [∀ M, NeZero (L M)]
    {k : ∀ M, TorusSite (L M) → ℝ} {K : Site → ℝ} (hL : Tendsto L atTop atTop)
    (hk : ∀ M, (∀ z, 0 ≤ k M z) ∧ ∑ z, k M z ≤ 1) (hK : ∀ x, 0 ≤ K x)
    (hlim : ∀ x, Tendsto (fun M => k M (toTorusSite (L M) x)) atTop (𝓝 (K x))) :
    Summable K ∧ ∑' x, K x ≤ 1 := by
  classical
  have hsum (S : Finset Site) : ∑ x ∈ S, K x ≤ 1 := by
    let ρ := S.sup fun x => siteDistOne x 0
    have hS : (↑S : Set Site) ⊆ box ρ := fun x hx =>
      Walk.mem_box_of_dist_le (Finset.le_sup (f := fun x => siteDistOne x 0) hx) le_rfl
    apply le_of_tendsto (tendsto_finsetSum S fun x _ => hlim x)
    filter_upwards [hL.eventually_ge_atTop (2 * ρ + 1)] with M hM
    have hinj : Set.InjOn (toTorusSite (L M)) S :=
      (Walk.toTorusSite_injOn_box (show 2 * ρ < L M by omega)).mono hS
    rw [← Finset.sum_image (fun _ hx _ hy he => hinj hx hy he)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => (hk M).1 z)).trans (hk M).2
  have hS := summable_of_sum_le hK hsum
  exact ⟨hS, hS.tsum_le_of_sum_le hsum⟩

public theorem integrableOn_dynLaplaceIntegrand {Ω : Type} [MeasurableSpace Ω]
    {φ : ℝ → Ω → Field} {P : Measure Ω}
    (hd : ∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun s => dynCorrelation φ P s x)
      (-dynKernel φ P t x) (Ici 0) t)
    (hc : ∀ x, ContinuousOn (fun t => dynKernel φ P t x) (Ici 0))
    (h : ∀ t, 0 ≤ t → (∀ x, 0 ≤ dynKernel φ P t x) ∧ Summable (dynKernel φ P t) ∧
      ∑' x, dynKernel φ P t x ≤ 1) {R : ℝ} (hR : 0 < R) (p : Fin 4 → ℝ) :
    IntegrableOn (dynLaplaceIntegrand φ P R p) (Ioi 0) := by
  classical
  let f (x : Site) (t : ℝ) := Complex.exp (-(Complex.I * (momentumDot p x : ℂ))) *
    (derivWithin (fun s => dynCorrelation φ P s x) (Ici 0) t : ℂ)
  have he (x : Site) : ‖Complex.exp (-(Complex.I * (momentumDot p x : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hfval (x : Site) (t : ℝ) (ht : 0 ≤ t) :
      f x t = Complex.exp (-(Complex.I * (momentumDot p x : ℂ))) * ((-dynKernel φ P t x : ℝ) : ℂ) := by
    unfold f
    rw [(hd t ht x).ofReal_comp.derivWithin (uniqueDiffOn_Ici _ _ ht)]
  have hf (x : Site) : ContinuousOn (f x) (Ici 0) := by
    have hconst : ContinuousOn (fun _ : ℝ => Complex.exp (-(Complex.I * (momentumDot p x : ℂ)))) (Ici 0) :=
      continuousOn_const
    have hh := hconst.mul (Complex.continuous_ofReal.comp_continuousOn (hc x).neg)
    exact hh.congr fun t ht => hfval x t ht
  have hn {t : ℝ} (ht : 0 ≤ t) (x : Site) : ‖f x t‖ = dynKernel φ P t x := by
    rw [hfval x t ht, norm_mul, he, one_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg ((h t ht).1 x)]
  have hs : AEMeasurable (fun t => ∑' x, f x t) (volume.restrict (Ioi 0)) := by
    refine aemeasurable_of_tendsto_metrizable_ae (atTop : Filter (Finset Site))
      (fun S => ((continuousOn_finsetSum S fun x _ => (hf x).mono Ioi_subset_Ici_self).aemeasurable
        measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := ht.le
    have hh : Summable (fun x => ‖f x t‖) := by simp only [hn ht']; exact (h t ht').2.1
    exact hh.of_norm.hasSum
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t / R ^ 2)) (Ioi 0) := by
    simpa only [div_eq_mul_inv, neg_mul, mul_comm, mul_neg] using
      (integrableOn_exp_mul_Ioi (a := -(R ^ 2)⁻¹) (neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_pos hR))) 0)
  refine hi.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_id.neg.div_const _))).aemeasurable.mul hs).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := ht.le
    have hh : Summable (fun x => ‖f x t‖) := by simp only [hn ht']; exact (h t ht').2.1
    change ‖(Real.exp (-t / R ^ 2) : ℂ) * ∑' x, f x t‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_of_le_one_right (Real.exp_pos _).le
    exact (norm_tsum_le_tsum_norm hh).trans (by simpa only [hn ht'] using (h t ht').2.2)

end Phi44.Proofs.KLimit
