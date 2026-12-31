module

public import Phi44Eps.Defs.S5.Volume
public import Mathlib.MeasureTheory.Measure.Tilted
public import Phi44Eps.Proofs.S5.SourceLimit.Family
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S5.Sources.Laplace

/-!
# The laws on a torus in a source

Paper `paper/phi44eps.tex`, line 1060: "The laws on `𝕋_n` in the same field on the cube have the same limit, since (e.ferro.decay) is uniform in large tori." The law on the torus of side `N` is regarded as a law of
fields on `ℤ³` that vanish outside the cube.

* `hasExpMoments_torusFieldLaw`: exponential moments, for every source.
* `torusFieldLaw_eq_tilted`: a source in the cube is a weight.
* `abs_logL_torus_sub_le`: the influence of the source, for a two-point function with exponential decay.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceLimit

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

/-- A sum over a set in the cube is a sum over the torus. -/
private theorem sum_torus {s : Finset Site} (hs : ∀ x ∈ s, InTorusCube N x) (u : Site → ℝ) :
    ∑ v : TorusSite N, (open Classical in if torusRep v ∈ s then u (torusRep v) else 0) = ∑ x ∈ s, u x := by
  classical
  rw [← sum_filter]
  exact sum_nbij' torusRep (torusProj N) (fun v hv => (mem_filter.1 hv).2) (fun x hx => mem_filter.2 ⟨mem_univ _, (hs x hx).symm ▸ hx⟩)
    (fun v _ => torusProj_torusRep v) (fun x hx => hs x hx) fun _ _ => rfl

/-- A linear function of the spins in the cube, on the torus. -/
private theorem linearSum_torus {s : Finset Site} (hs : ∀ x ∈ s, InTorusCube N x) (t : Field) (φ : TorusField N) :
    linearSum s t (torusToField N φ) = linearSum univ (fun v => open Classical in if torusRep v ∈ s then t (torusRep v) else 0) φ := by
  rw [linearSum, linearSum, ← sum_torus hs]
  refine sum_congr rfl fun v _ => ?_
  rw [torusToField_torusRep, ite_mul, zero_mul]

theorem hasExpMoments_torusFieldLaw (hg : 0 < g) (h : Field) : HasExpMoments (torusFieldLaw N ε g lam R h) := by
  have hF : HasExpMoments (torusCutLawTop N ε g lam R (restrictToTorus N h)) := hasExpMoments_ferroLaw hg _ _ _
  have hT := measurable_torusToField N
  refine ⟨(Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hF.1, fun s C => ?_⟩
  have hm : Measurable fun φ : Field => Real.exp (C * ∑ x ∈ s, |φ x|) := by fun_prop
  rw [torusFieldLaw, integrable_map_measure hm.aestronglyMeasurable hT.aemeasurable]
  refine (hF.2 univ (|C| * #s)).mono' (hm.comp hT).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp]
  have h1 (x : Site) : |torusToField N φ x| ≤ ∑ v, |φ v| := by
    unfold torusToField
    split_ifs
    · exact single_le_sum (f := fun v => |φ v|) (fun _ _ => abs_nonneg _) (mem_univ _)
    · rw [abs_zero]
      exact sum_nonneg fun _ _ => abs_nonneg _
  refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self C) (sum_nonneg fun _ _ => abs_nonneg _)).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => h1 x).trans_eq ?_) (abs_nonneg C)
  rw [sum_const, nsmul_eq_mul]

private theorem tilted_map {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] (μ : Measure α) {T : α → γ} (hT : Measurable T) {f : γ → ℝ}
    (hf : Measurable f) : (μ.tilted fun a => f (T a)).map T = (μ.map T).tilted f := by
  have he : ∫ x, Real.exp (f x) ∂μ.map T = ∫ a, Real.exp (f (T a)) ∂μ :=
    integral_map hT.aemeasurable (by fun_prop : Measurable fun x => Real.exp (f x)).aestronglyMeasurable
  ext A hA
  rw [Measure.map_apply hT hA, tilted_apply' _ _ (hT hA), tilted_apply' _ _ hA, he, Measure.restrict_map hT hA, lintegral_map (by fun_prop) hT]

/-- A source in the cube is a weight. -/
theorem torusFieldLaw_eq_tilted (hg : 0 < g) {S : Finset Site} (hS : ∀ x ∈ S, InTorusCube N x) {k : Field} (hk : ∀ x ∉ S, k x = 0) :
    torusFieldLaw N ε g lam R k = (torusFieldLaw N ε g lam R 0).tilted (linearSum S k) := by
  classical
  have h1 : (fun φ : TorusField N => linearSum S k (torusToField N φ)) = linearSum univ (restrictToTorus N k) := by
    funext φ
    rw [linearSum_torus hS]
    refine sum_congr rfl fun v _ => ?_
    congr 1
    by_cases hv : torusRep v ∈ S
    · exact ite_eq_left hv
    · exact (ite_eq_right hv).trans (hk _ hv).symm
  have h2 := Sources.ferroLaw_add_source hg (-lam) (torusCutInteraction N ε lam R) 0 (restrictToTorus N k)
  rw [zero_add, ← h1] at h2
  have h3 : torusCutLawTop N ε g lam R (restrictToTorus N k) =
      (torusCutLawTop N ε g lam R (restrictToTorus N 0)).tilted fun φ => linearSum S k (torusToField N φ) := h2
  rw [torusFieldLaw, h3, tilted_map _ (measurable_torusToField N) (by unfold linearSum; fun_prop)]
  rfl

/-- **The influence of the source** on the Laplace transform, on a torus on which the two-point function decays exponentially. -/
theorem abs_logL_torus_sub_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {c C : ℝ} (hC : 0 ≤ C)
    (hdec : ∀ x z : TorusSite N, pairMoment (torusCutLawTop N ε g lam R 0) x z ≤ C * Real.exp (c * torusNorm z) * Real.exp (-(c * torusNorm x)))
    {s : Finset Site} (hs : ∀ x ∈ s, InTorusCube N x) (t k k' : Field) (hsum : Summable fun x : Site => Real.exp (-(c * siteNorm x)) * |k x - k' x|) :
    |logL (torusFieldLaw N ε g lam R k) s t - logL (torusFieldLaw N ε g lam R k') s t| ≤
      (∑ z ∈ s, |t z| * (C * Real.exp (c * siteNorm z))) * ∑' x : Site, Real.exp (-(c * siteNorm x)) * |k x - k' x| := by
  classical
  set D := ∑ z ∈ s, |t z| * (C * Real.exp (c * siteNorm z)) with hD
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => by positivity
  have hm : Measurable fun φ : Field => Real.exp (linearSum s t φ) := by unfold linearSum; fun_prop
  have hL (q : Field) : logL (torusFieldLaw N ε g lam R q) s t = Real.log (∫ φ, Real.exp
      (linearSum univ (fun v => if torusRep v ∈ s then t (torusRep v) else 0) φ) ∂ferroLaw g (-lam) (torusCutInteraction N ε lam R) (restrictToTorus N q)) := by
    rw [logL, torusFieldLaw, integral_map (measurable_torusToField N).aemeasurable hm.aestronglyMeasurable]
    simp only [linearSum_torus hs]
    rfl
  have key := Sources.abs_log_laplace_sub_le hgb (((interactionIncreases ε hε lam).2.2 N).1 R hR) (restrictToTorus N k')
    (restrictToTorus N k - restrictToTorus N k') fun v => if torusRep v ∈ s then t (torusRep v) else 0
  rw [add_sub_cancel, ← hL, ← hL] at key
  refine key.trans ?_
  have hrow (v : TorusSite N) : ∑ w, pairMoment (ferroLaw g (-lam) (torusCutInteraction N ε lam R) 0) v w * |if torusRep w ∈ s then t (torusRep w) else 0| ≤
      D * Real.exp (-(c * siteNorm (torusRep v))) := by
    rw [hD, ← sum_torus hs, sum_mul]
    refine sum_le_sum fun w _ => ?_
    split_ifs
    · refine (mul_le_mul_of_nonneg_right (hdec v w) (abs_nonneg _)).trans_eq ?_
      simp only [torusNorm]
      ring
    · simp
  calc ∑ v, |(restrictToTorus N k - restrictToTorus N k') v| *
        ∑ w, pairMoment (ferroLaw g (-lam) (torusCutInteraction N ε lam R) 0) v w * |if torusRep w ∈ s then t (torusRep w) else 0|
      ≤ ∑ v : TorusSite N, |k (torusRep v) - k' (torusRep v)| * (D * Real.exp (-(c * siteNorm (torusRep v)))) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hrow v) (abs_nonneg _)
    _ = D * ∑ x ∈ univ.map ⟨torusRep, FiniteSet.torusRep_injective (N := N)⟩, Real.exp (-(c * siteNorm x)) * |k x - k' x| := by
        rw [sum_map, mul_sum]
        exact sum_congr rfl fun v _ => by
          simp only [Function.Embedding.coeFn_mk]
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun x _ => by positivity) hD0

end Phi44Eps.Proofs.SourceLimit
