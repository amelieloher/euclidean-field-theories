module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.GrowingSource.BoxLaws
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Local
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The influence of the source on the free state, and continuity in the source

Paper `paper/phi44eps.tex`, line 1060. The influence of the source on means of Lipschitz functions and on the logarithm of the Laplace transform passes from boxes to `ℤ³`. If the sources
converge at every site and have a common bound `B` with `∑_x G(x,z) B(x) < ∞`, then the Laplace transforms of finitely many spins converge by dominated convergence, and with them the laws.

* `ofReal_abs_integral_sub_le`: the influence on the mean of a Lipschitz function, in `[0,∞]`.
* `abs_log_laplace_sub_le`: the influence on the Laplace transform.
* `convergesLocally_of_dominated`: continuity in the source.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GrowingSource

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} {h h' : Field}

/-- **The influence of the source** on the mean of a Lipschitz function under the free state. -/
theorem ofReal_abs_integral_sub_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (H : FreeStateExists g b J h) (H' : FreeStateExists g b J h')
    {s : Finset Site} {F : Field → ℝ} {l : Field} (hF : ∀ φ φ', |F φ - F φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x|) :
    ENNReal.ofReal |∫ φ, F φ ∂freeState g b J h - ∫ φ, F φ ∂freeState g b J h'| ≤
      ∑ x ∈ s, ∑' z : Site, ENNReal.ofReal (l x) * ENNReal.ofReal (pairMoment (freeState g b J 0) x z) * ENNReal.ofReal |h z - h' z| := by
  classical
  have hl : ∀ x ∈ s, 0 ≤ l x := fun x hx => by
    have h1 := (abs_nonneg _).trans (hF (Pi.single x 1) 0)
    rwa [sum_eq_single_of_mem x hx (fun y _ hy => by simp [Pi.single_eq_of_ne hy]), Pi.single_eq_same, Pi.zero_apply, sub_zero, abs_one, mul_one] at h1
  have hloc := isLocal_of_lipschitz hF
  have hlim := (hloc.tendsto_integral H.2).sub (hloc.tendsto_integral H'.2)
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hlim.abs) ?_
  filter_upwards [FreeState.tendsto_box.eventually_ge_atTop s] with n hn
  have hG := Sources.pairMoment_boxLaw_nonneg hgb hJ (box n)
  have h0 : ∀ x ∈ s, ∀ z ∈ box n, 0 ≤ l x * pairMoment (boxLaw g b J (box n) 0) x z * |h z - h' z| := fun x hx z _ =>
    mul_nonneg (mul_nonneg (hl x hx) (hG x z)) (abs_nonneg _)
  refine (ENNReal.ofReal_le_ofReal (abs_integral_boxLaw_sub_le hgb hJ hn h h' hF)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun x hx => sum_nonneg (h0 x hx)]
  refine sum_le_sum fun x hx => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (h0 x hx)]
  refine (sum_le_sum fun z _ => ?_).trans (ENNReal.sum_le_tsum (box n))
  rw [ENNReal.ofReal_mul (mul_nonneg (hl x hx) (hG x z)), ENNReal.ofReal_mul (hl x hx)]
  have h1 := ENNReal.ofReal_le_ofReal (Sources.pairMoment_boxLaw_le hgb hJ (box n) x z)
  gcongr

/-- **The influence of the source** on the logarithm of the Laplace transform under the free state. -/
theorem abs_log_laplace_sub_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (H : FreeStateExists g b J h) (H' : FreeStateExists g b J h')
    (hsum : ∀ z, Summable fun x => pairMoment (freeState g b J 0) x z * |h x - h' x|) (s : Finset Site) (t : Field) :
    |Real.log (∫ φ, Real.exp (linearSum s t φ) ∂freeState g b J h) - Real.log (∫ φ, Real.exp (linearSum s t φ) ∂freeState g b J h')| ≤
      ∑ z ∈ s, |t z| * ∑' x, pairMoment (freeState g b J 0) x z * |h x - h' x| := by
  have hloc := isLocal_exp_linearSum s t
  have hpos {k : Field} (K : FreeStateExists g b J k) : 0 < ∫ φ, Real.exp (linearSum s t φ) ∂freeState g b J k := by
    have := K.1
    exact integral_exp_pos (hloc.integrable (Sources.hasExpMoments_freeState K))
  refine le_of_tendsto (((hloc.tendsto_integral H.2).log (hpos H).ne').sub ((hloc.tendsto_integral H'.2).log (hpos H').ne')).abs ?_
  filter_upwards [FreeState.tendsto_box.eventually_ge_atTop s] with n hn
  refine (abs_log_laplace_boxLaw_sub_le hgb hJ hn h h' t).trans ?_
  calc ∑ x ∈ box n, |h x - h' x| * ∑ z ∈ s, pairMoment (boxLaw g b J (box n) 0) x z * |t z|
      = ∑ z ∈ s, |t z| * ∑ x ∈ box n, pairMoment (boxLaw g b J (box n) 0) x z * |h x - h' x| := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
    _ ≤ _ := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (Sources.pairMoment_boxLaw_le hgb hJ (box n) x z) (abs_nonneg _)).trans ?_
        exact (hsum z).sum_le_tsum _ fun x _ => mul_nonneg (Sources.pairMoment_freeState_nonneg hgb hJ x z) (abs_nonneg _)

/-- If the Laplace transforms of finitely many spins converge to those of `ν`, then the laws converge to `ν` locally. -/
private theorem convergesLocally_of_laplace {ι : Type} {l : Filter ι} [l.NeBot] {μ : ι → Measure Field} {ν : Measure Field} (hμ : ∀ᶠ i in l, HasExpMoments (μ i))
    (hν : HasExpMoments ν)
    (hL : ∀ (s : Finset Site) (t : Field), Tendsto (fun i => ∫ φ, Real.exp (linearSum s t φ) ∂μ i) l (𝓝 (∫ φ, Real.exp (linearSum s t φ) ∂ν))) :
    ConvergesLocally μ l ν := by
  intro s F hF hb
  have hm := (Sources.continuous_restrictTo s).measurable
  have hI (ρ : Measure Field) {G : (s → ℝ) → ℝ} (hG : Continuous G) : ∫ z, G z ∂ρ.map (restrictTo s) = ∫ φ, G (restrictTo s φ) ∂ρ :=
    integral_map hm.aemeasurable hG.aestronglyMeasurable
  have hexp {ρ : Measure Field} (hρ : HasExpMoments ρ) : HasExpMoments (ρ.map (restrictTo s)) := by
    have hP := hρ.1
    refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hP, fun u C => ?_⟩
    have hc : Continuous fun z : s → ℝ => Real.exp (C * ∑ x ∈ u, |z x|) := by fun_prop
    rw [integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable]
    refine (hρ.2 (u.map (Function.Embedding.subtype _)) C).congr (ae_of_all _ fun φ => ?_)
    simp only [sum_map, Function.comp_apply, restrictTo]
    rfl
  have hE (t : s → ℝ) (ρ : Measure Field) :
      ∫ z, Real.exp (∑ x, t x * z x) ∂ρ.map (restrictTo s) = ∫ φ, Real.exp (linearSum s (extendZero s t) φ) ∂ρ := by
    rw [hI ρ (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun φ => congrArg Real.exp ?_)
    rw [linearSum, ← sum_coe_sort s]
    exact sum_congr rfl fun x _ => by simp [extendZero, restrictTo]
  have hlap (t : s → ℝ) : Tendsto (fun i => ∫ z, Real.exp (∑ x, t x * z x) ∂(μ i).map (restrictTo s)) l
      (𝓝 (∫ z, Real.exp (∑ x, t x * z x) ∂ν.map (restrictTo s))) := by
    simp only [hE]
    exact hL s _
  obtain ⟨ρ, -, hρ, huniq⟩ := convergenceFromLaplace s ι l (fun i => (μ i).map (restrictTo s)) (hμ.mono fun _ => hexp) fun t => ⟨_, hlap t⟩
  rw [← huniq _ (hexp hν) hlap] at hρ
  obtain ⟨h1, h2, h3⟩ := hρ F hF hb
  simp only [hI _ hF] at h3
  exact ⟨(integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).1 h1,
    h2.mono fun i hi => (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).1 hi, h3⟩

/-- **Continuity in the source**: sources with a common bound `B`, `∑_x G(x,z) B(x) < ∞`, that converge at every site. -/
theorem convergesLocally_of_dominated (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {ι : Type} {l : Filter ι} {hs : ι → Field} {B : Field}
    (hB : ∀ z, Summable fun x => pairMoment (freeState g b J 0) x z * B x) (H : FreeStateExists g b J h) (hh : ∀ x, |h x| ≤ B x)
    (Hs : ∀ᶠ i in l, FreeStateExists g b J (hs i) ∧ ∀ x, |hs i x| ≤ B x) (hlim : ∀ x, Tendsto (fun i => hs i x) l (𝓝 (h x))) :
    ConvergesLocally (fun i => freeState g b J (hs i)) l (freeState g b J h) := by
  have hG0 := Sources.pairMoment_freeState_nonneg hgb hJ
  rcases l.eq_or_neBot with rfl | hl
  · exact fun s F hF hb => ⟨(H.2 s F hF hb).1, eventually_bot, tendsto_bot⟩
  refine convergesLocally_of_laplace (Hs.mono fun i hi => Sources.hasExpMoments_freeState hi.1) (Sources.hasExpMoments_freeState H) fun s t => ?_
  have hterm {i : ι} (hi : ∀ x, |hs i x| ≤ B x) (z x : Site) :
      pairMoment (freeState g b J 0) x z * |hs i x - h x| ≤ 2 * (pairMoment (freeState g b J 0) x z * B x) := by
    have h1 := mul_le_mul_of_nonneg_left ((abs_sub (hs i x) (h x)).trans (add_le_add (hi x) (hh x))) (hG0 x z)
    linarith
  have hsum (z : Site) := (hB z).mul_left 2
  have hδ : Tendsto (fun i => ∑ z ∈ s, |t z| * ∑' x, pairMoment (freeState g b J 0) x z * |hs i x - h x|) l (𝓝 0) := by
    have h1 (z : Site) : Tendsto (fun i => |t z| * ∑' x, pairMoment (freeState g b J 0) x z * |hs i x - h x|) l (𝓝 0) := by
      suffices K : Tendsto (fun i => ∑' x, pairMoment (freeState g b J 0) x z * |hs i x - h x|) l (𝓝 (∑' _ : Site, (0 : ℝ))) by
        rw [tsum_zero] at K
        simpa only [mul_zero] using K.const_mul |t z|
      refine tendsto_tsum_of_dominated_convergence (hsum z) (fun x => ?_) (Hs.mono fun i hi x => ?_)
      · simpa only [sub_self, abs_zero, mul_zero] using ((hlim x).sub_const (h x)).abs.const_mul (pairMoment (freeState g b J 0) x z)
      · rw [Real.norm_of_nonneg (mul_nonneg (hG0 x z) (abs_nonneg _))]
        exact hterm hi.2 z x
    simpa only [sum_const_zero] using tendsto_finsetSum s fun z _ => h1 z
  have hpos {k : Field} (K : FreeStateExists g b J k) : 0 < ∫ φ, Real.exp (linearSum s t φ) ∂freeState g b J k := by
    have := K.1
    exact integral_exp_pos ((isLocal_exp_linearSum s t).integrable (Sources.hasExpMoments_freeState K))
  have hlog : Tendsto (fun i => Real.log (∫ φ, Real.exp (linearSum s t φ) ∂freeState g b J (hs i))) l
      (𝓝 (Real.log (∫ φ, Real.exp (linearSum s t φ) ∂freeState g b J h))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (Hs.mono fun i hi => ?_) hδ)
    refine abs_log_laplace_sub_le hgb hJ hi.1 H (fun z => ?_) s t
    exact Summable.of_nonneg_of_le (fun x => mul_nonneg (hG0 x z) (abs_nonneg _)) (hterm hi.2 z) (hsum z)
  have key := (Real.continuous_exp.tendsto _).comp hlog
  rw [Real.exp_log (hpos H)] at key
  exact key.congr' (Hs.mono fun i hi => Real.exp_log (hpos hi.1))

end Phi44Eps.Proofs.GrowingSource
