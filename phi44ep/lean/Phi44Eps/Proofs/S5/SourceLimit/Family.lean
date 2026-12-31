module

public import Phi44Eps.Defs.S5.Volume
public import Mathlib.MeasureTheory.Measure.Tilted
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Local
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Families of laws in a source: convergence from the source zero and the influence of the source

Paper `paper/phi44eps.tex`, line 1060. Let `μ i k` be laws in the source `k`, for the sources with `|k| ≤ B`. Suppose that the source at `x` changes the logarithm of the Laplace transform of finitely many spins by at most
`D β(x)|k(x)|`, with `∑_x β(x)B(x) < ∞` and `D` independent of `i`, that a finite source is a weight, and that the laws at zero source converge. Then the laws in the sources `h_i` converge if `h_i → h` at every site:
the source outside a large box is negligible uniformly in `i`, and the source in the box is a fixed weight.

* `logL`: the logarithm of the Laplace transform of the spins in a finite set.
* `convergesLocally_of_sources`: the convergence.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceLimit

/-- The logarithm of the Laplace transform of the spins in `s`. -/
@[expose] noncomputable def logL (μ : Measure Field) (s : Finset Site) (t : Field) : ℝ := Real.log (∫ φ, Real.exp (linearSum s t φ) ∂μ)

/-- The source `k` in the box `[-n,n]³`, and zero outside. -/
@[expose] noncomputable def cutSource (n : ℕ) (k : Field) : Field := open Classical in fun x => if x ∈ box n then k x else 0

theorem abs_cutSource_le (n : ℕ) (k : Field) (x : Site) : |cutSource n k x| ≤ |k x| := by
  unfold cutSource
  split_ifs
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

theorem tendsto_cutSource (k : Field) (x : Site) : Tendsto (fun n => cutSource n k x) atTop (𝓝 (k x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [FreeState.tendsto_box.eventually_ge_atTop {x}] with n hn
  exact (ite_eq_left (hn (mem_singleton_self x))).symm

private theorem laplace_pos {μ : Measure Field} (hμ : HasExpMoments μ) (s : Finset Site) (t : Field) : 0 < ∫ φ, Real.exp (linearSum s t φ) ∂μ := by
  have := hμ.1
  exact integral_exp_pos ((GrowingSource.isLocal_exp_linearSum s t).integrable hμ)

theorem tendsto_logL {ι : Type*} {l : Filter ι} {μ : ι → Measure Field} {ν : Measure Field} (hν : HasExpMoments ν) (h : ConvergesLocally μ l ν) (s : Finset Site)
    (t : Field) : Tendsto (fun i => logL (μ i) s t) l (𝓝 (logL ν s t)) :=
  ((GrowingSource.isLocal_exp_linearSum s t).tendsto_integral h).log (laplace_pos hν s t).ne'

/-- If the laws converge, then so do the laws with a fixed weight that depends on finitely many spins. -/
private theorem tendsto_logL_tilted {ι : Type*} {l : Filter ι} {μ : ι → Measure Field} {ν : Measure Field} (hν : HasExpMoments ν) (h : ConvergesLocally μ l ν)
    (S : Finset Site) (k : Field) (s : Finset Site) (t : Field) :
    Tendsto (fun i => logL ((μ i).tilted (linearSum S k)) s t) l (𝓝 (logL (ν.tilted (linearSum S k)) s t)) := by
  have hloc := (GrowingSource.isLocal_exp_linearSum S k).mul (GrowingSource.isLocal_exp_linearSum s t)
  have hP := hν.1
  have hpos : 0 < ∫ φ, Real.exp (linearSum S k φ) * Real.exp (linearSum s t φ) ∂ν := by
    simp only [← Real.exp_add]
    exact integral_exp_pos (by simpa only [Real.exp_add] using hloc.integrable hν)
  simp only [logL, integral_exp_tilted, Pi.add_apply, Real.exp_add]
  refine ((hloc.tendsto_integral h).div ((GrowingSource.isLocal_exp_linearSum S k).tendsto_integral h) (laplace_pos hν S k).ne').log ?_
  exact (div_pos hpos (laplace_pos hν S k)).ne'

/-- If the Laplace transforms of finitely many spins converge to those of `ν`, then the laws converge to `ν` locally. -/
private theorem convergesLocally_of_logL {ι : Type} {l : Filter ι} {μ : ι → Measure Field} {ν : Measure Field} (hμ : ∀ᶠ i in l, HasExpMoments (μ i))
    (hν : HasExpMoments ν) (hL : ∀ (s : Finset Site) (t : Field), Tendsto (fun i => logL (μ i) s t) l (𝓝 (logL ν s t))) : ConvergesLocally μ l ν := by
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
  have hint {ρ : Measure Field} (hρ : HasExpMoments ρ) : Integrable (fun φ => F (restrictTo s φ)) ρ := by
    obtain ⟨C, hC⟩ := hb
    exact (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).1
      (Convergence.integrable_of_expBound ((hexp hρ).2 univ C) hF.measurable.aestronglyMeasurable hC)
  refine ⟨hint hν, hμ.mono fun i hi => hint hi, ?_⟩
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hE (t : s → ℝ) (ρ : Measure Field) :
      ∫ z, Real.exp (∑ x, t x * z x) ∂ρ.map (restrictTo s) = ∫ φ, Real.exp (linearSum s (extendZero s t) φ) ∂ρ := by
    rw [hI ρ (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun φ => congrArg Real.exp ?_)
    rw [linearSum, ← sum_coe_sort s]
    exact sum_congr rfl fun x _ => by simp [extendZero, restrictTo]
  have hlap (t : s → ℝ) : Tendsto (fun i => ∫ z, Real.exp (∑ x, t x * z x) ∂(μ i).map (restrictTo s)) l
      (𝓝 (∫ z, Real.exp (∑ x, t x * z x) ∂ν.map (restrictTo s))) := by
    simp only [hE]
    have key := (Real.continuous_exp.tendsto _).comp (hL s (extendZero s t))
    rw [logL, Real.exp_log (laplace_pos hν _ _)] at key
    exact key.congr' (hμ.mono fun i hi => Real.exp_log (laplace_pos hi _ _))
  obtain ⟨ρ, -, hρ, huniq⟩ := convergenceFromLaplace s ι l (fun i => (μ i).map (restrictTo s)) (hμ.mono fun _ => hexp) fun t => ⟨_, hlap t⟩
  rw [← huniq _ (hexp hν) hlap] at hρ
  simpa only [hI _ hF] using (hρ F hF hb).2.2

/-- Sources with a common bound that converge at every site converge in the weighted `ℓ¹` norm. -/
private theorem tendsto_weighted {ι : Type*} {l : Filter ι} {B β : Field} (hβ : ∀ x, 0 ≤ β x) (hsum : Summable fun x => β x * B x) {hs : ι → Field} {h : Field}
    (hh : ∀ x, |h x| ≤ B x) (hhs : ∀ᶠ i in l, ∀ x, |hs i x| ≤ B x) (hlim : ∀ x, Tendsto (fun i => hs i x) l (𝓝 (h x))) (D : ℝ) :
    Tendsto (fun i => D * ∑' x, β x * |hs i x - h x|) l (𝓝 0) := by
  suffices K : Tendsto (fun i => ∑' x, β x * |hs i x - h x|) l (𝓝 (∑' _ : Site, (0 : ℝ))) by
    rw [tsum_zero] at K
    simpa only [mul_zero] using K.const_mul D
  refine tendsto_tsum_of_dominated_convergence (hsum.mul_left 2) (fun x => ?_) (hhs.mono fun i hi x => ?_)
  · simpa only [sub_self, abs_zero, mul_zero] using ((hlim x).sub_const (h x)).abs.const_mul (β x)
  · rw [Real.norm_of_nonneg (mul_nonneg (hβ x) (abs_nonneg _))]
    have h1 := mul_le_mul_of_nonneg_left ((abs_sub (hs i x) (h x)).trans (add_le_add (hi x) (hh x))) (hβ x)
    linarith

/-- **Convergence of laws in a source.** The laws `μ i k` and `ν k` are given for the sources with `|k| ≤ B`; `hI` is the influence of the source, uniform in `i`; `hW` says that a finite source is a weight. -/
theorem convergesLocally_of_sources {ι : Type} {l : Filter ι} {μ : ι → Field → Measure Field} {ν : Field → Measure Field} {B β : Field} (hβ : ∀ x, 0 ≤ β x)
    (hsum : Summable fun x => β x * B x) (hE : ∀ᶠ i in l, ∀ k : Field, (∀ x, |k x| ≤ B x) → HasExpMoments (μ i k))
    (hI : ∀ (s : Finset Site) (t : Field), ∃ D : ℝ, ∀ᶠ i in l, ∀ k k' : Field, (∀ x, |k x| ≤ B x) → (∀ x, |k' x| ≤ B x) →
      |logL (μ i k) s t - logL (μ i k') s t| ≤ D * ∑' x, β x * |k x - k' x|)
    (hW : ∀ (S : Finset Site) (k : Field), (∀ x, |k x| ≤ B x) → (∀ x ∉ S, k x = 0) → ∀ᶠ i in l, μ i k = (μ i 0).tilted (linearSum S k))
    (h0 : ConvergesLocally (fun i => μ i 0) l (ν 0)) (hEν : ∀ k : Field, (∀ x, |k x| ≤ B x) → HasExpMoments (ν k))
    (hWν : ∀ (S : Finset Site) (k : Field), (∀ x, |k x| ≤ B x) → (∀ x ∉ S, k x = 0) → ν k = (ν 0).tilted (linearSum S k))
    (hcut : ∀ k : Field, (∀ x, |k x| ≤ B x) → ConvergesLocally (fun n => ν (cutSource n k)) atTop (ν k))
    {hs : ι → Field} {h : Field} (hh : ∀ x, |h x| ≤ B x) (hhs : ∀ᶠ i in l, ∀ x, |hs i x| ≤ B x) (hlim : ∀ x, Tendsto (fun i => hs i x) l (𝓝 (h x))) :
    ConvergesLocally (fun i => μ i (hs i)) l (ν h) := by
  have hB (x : Site) : 0 ≤ B x := (abs_nonneg _).trans (hh x)
  refine convergesLocally_of_logL ((hE.and hhs).mono fun i hi => hi.1 _ hi.2) (hEν h hh) fun s t => Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨D, hD⟩ := hI s t
  have hη4 : 0 < η / 4 := by positivity
  have hcB (n : ℕ) (x : Site) : |cutSource n h x| ≤ B x := (abs_cutSource_le n h x).trans (hh x)
  -- the box
  obtain ⟨n, hn1, hn2⟩ := (((tendsto_weighted hβ hsum hh (Eventually.of_forall hcB) (tendsto_cutSource h) D).eventually_lt_const hη4).and
    (Metric.tendsto_nhds.1 (tendsto_logL (hEν h hh) (hcut h hh) s t) (η / 4) hη4)).exists
  -- the law with the source in the box
  have h1 : Tendsto (fun i => logL (μ i (cutSource n h)) s t) l (𝓝 (logL (ν (cutSource n h)) s t)) := by
    have hS : ∀ x ∉ box n, cutSource n h x = 0 := fun x hx => ite_eq_right hx
    have h2 := tendsto_logL_tilted (hEν 0 fun x => by simpa using hB x) h0 (box n) (cutSource n h) s t
    rw [← hWν _ _ (hcB n) hS] at h2
    exact h2.congr' ((hW _ _ (hcB n) hS).mono fun i hi => congrArg (fun ρ => logL ρ s t) hi.symm)
  filter_upwards [hD, hhs, Metric.tendsto_nhds.1 h1 (η / 4) hη4, (tendsto_weighted hβ hsum hh hhs hlim D).eventually_lt_const hη4] with i hi1 hi2 hi3 hi4
  have a1 := (hi1 _ _ hi2 hh).trans_lt hi4
  have a2 := (hi1 _ _ (hcB n) hh).trans_lt hn1
  rw [Real.dist_eq, abs_lt] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, hn2.1, hn2.2, hi3.1, hi3.2]

end Phi44Eps.Proofs.SourceLimit
