module

public import Phi44Eps.Proofs.S5.Limits.Family
import Phi44Eps.Proofs.S5.FiniteSet.Criterion
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.FreeLaws.Torus
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Lebowitz.Moments
import Phi44Eps.Proofs.S5.Limits.Lattice

/-!
# Lemma 5.8(ii): the laws on tori

Paper `paper/phi44eps.tex`, lines 1026 and 1043–1054. "Functions on a torus are regarded as functions on its cube, continued by zero." So a moment is that on the torus if all sites are in the cube, and zero
otherwise. A finite set `Λ` is in the cube of every large torus.

* `spinMoment_torusFieldLaw`, `spinMoment_torusFieldLaw_of_notMem`, `signedCumulant_torusFieldLaw`, `signedCumulant_torusFieldLaw_of_notMem`: moments and cumulants.
* `eventually_cube`: a finite set is in the cube of a large torus.
* `limitFamily_torus`: the laws on tori whose side tends to infinity form a `LimitFamily`.
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Limits

section OneLaw

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

theorem spinMoment_torusFieldLaw {κ : Type*} (s : Finset κ) {x : κ → Site} (hx : ∀ j ∈ s, InTorusCube N (x j)) :
    spinMoment (torusFieldLaw N ε g lam R 0) s x = spinMoment (torusCutLawTop N ε g lam R 0) s fun j => torusProj N (x j) := by
  rw [spinMoment, torusFieldLaw, integral_map (measurable_torusToField N).aemeasurable
    (by fun_prop : Measurable fun φ : Field => ∏ j ∈ s, φ (x j)).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun φ => prod_congr rfl fun j hj => ?_)
  simp only [torusToField, hx j hj, ite_true]

theorem spinMoment_torusFieldLaw_of_notMem {κ : Type*} {s : Finset κ} {x : κ → Site} {j : κ} (hj : j ∈ s) (hx : ¬InTorusCube N (x j)) :
    spinMoment (torusFieldLaw N ε g lam R 0) s x = 0 := by
  rw [spinMoment, torusFieldLaw, integral_map (measurable_torusToField N).aemeasurable
    (by fun_prop : Measurable fun φ : Field => ∏ j ∈ s, φ (x j)).aestronglyMeasurable]
  have h0 (φ : TorusField N) : ∏ j ∈ s, torusToField N φ (x j) = 0 := prod_eq_zero hj (by simp only [torusToField, hx, ite_false])
  simp only [h0, integral_zero]

theorem signedCumulant_torusFieldLaw {m : ℕ} {x : Fin m → Site} (hx : ∀ j, InTorusCube N (x j)) :
    signedCumulant (torusFieldLaw N ε g lam R 0) x = signedCumulant (torusCutLawTop N ε g lam R 0) fun j => torusProj N (x j) := by
  unfold signedCumulant jointCumulant
  exact congrArg _ (sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun Q _ => spinMoment_torusFieldLaw Q fun j _ => hx j))

theorem signedCumulant_torusFieldLaw_of_notMem {m : ℕ} {x : Fin m → Site} {j : Fin m} (hx : ¬InTorusCube N (x j)) :
    signedCumulant (torusFieldLaw N ε g lam R 0) x = 0 := by
  unfold signedCumulant jointCumulant
  refine mul_eq_zero_of_right _ (sum_eq_zero fun π _ => mul_eq_zero_of_right _ ?_)
  obtain ⟨Q, hQ, hj⟩ := π.exists_mem (mem_univ j)
  exact prod_eq_zero hQ (spinMoment_torusFieldLaw_of_notMem hj hx)

private theorem pair_cube {x y : Site} (hx : InTorusCube N x) (hy : InTorusCube N y) :
    pairMoment (torusFieldLaw N ε g lam R 0) x y = pairMoment (torusCutLawTop N ε g lam R 0) (torusProj N x) (torusProj N y) := by
  have h := spinMoment_torusFieldLaw (ε := ε) (g := g) (lam := lam) (R := R) univ (x := ![x, y]) fun j _ => by fin_cases j <;> assumption
  rw [spinMoment_pair, spinMoment_pair] at h
  exact h

private theorem pair_notMem {x y : Site} (h : ¬InTorusCube N x ∨ ¬InTorusCube N y) : pairMoment (torusFieldLaw N ε g lam R 0) x y = 0 := by
  have h1 : spinMoment (torusFieldLaw N ε g lam R 0) univ ![x, y] = 0 := by
    rcases h with h | h
    · exact spinMoment_torusFieldLaw_of_notMem (mem_univ (0 : Fin 2)) h
    · exact spinMoment_torusFieldLaw_of_notMem (mem_univ (1 : Fin 2)) h
  rwa [spinMoment_pair] at h1

omit [NeZero N] in
private theorem cube_rep (v : TorusSite N) : InTorusCube N (torusRep v) := by
  rw [InTorusCube, torusProj_torusRep]

private theorem cube_zero : InTorusCube N 0 := FiniteSet.inTorusCube_of_lt fun k => by
  have := NeZero.pos N
  simp only [Pi.zero_apply, abs_zero, mul_zero]
  exact_mod_cast this

/-- A sum over `ℤ³` of a function that vanishes outside the cube is a sum over the torus. -/
private theorem tsum_cube {G : Site → ℝ≥0∞} (hG : ∀ x, ¬InTorusCube N x → G x = 0) : ∑' x, G x = ∑ v : TorusSite N, G (torusRep v) := by
  rw [← tsum_fintype (L := .unconditional (TorusSite N))]
  refine (FiniteSet.torusRep_injective.tsum_eq fun x hx => ?_).symm
  by_contra hc
  exact hx (hG x fun h => hc ⟨torusProj N x, h⟩)

private theorem tsum_pair {x : Site} (hx : InTorusCube N x) :
    ∑' u, ENNReal.ofReal (pairMoment (torusFieldLaw N ε g lam R 0) x u) = ∑ v, ENNReal.ofReal (twoPoint (torusCutLawTop N ε g lam R 0) v) := by
  rw [tsum_cube (N := N) fun u hu => by rw [pair_notMem (.inr hu), ENNReal.ofReal_zero]]
  simp only [pair_cube hx (cube_rep _), torusProj_torusRep, FiniteSet.torus_pairMoment_eq]
  exact (Equiv.subRight (torusProj N x)).sum_comp fun v => ENNReal.ofReal (twoPoint (torusCutLawTop N ε g lam R 0) v)

theorem lawSusceptibility_torusFieldLaw :
    lawSusceptibility (torusFieldLaw N ε g lam R 0) = ∑ v, ENNReal.ofReal (twoPoint (torusCutLawTop N ε g lam R 0) v) := tsum_pair cube_zero

variable (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R)
include hε hgb hR

private theorem hasExpMoments_torus : HasExpMoments (torusCutLawTop N ε g lam R 0) :=
  ((correlationInequalitiesGriffiths (TorusSite N) g).1 (-lam) _ hgb (((interactionIncreases ε hε lam).2.2 N).1 R hR)).1

private theorem isProbabilityMeasure_torusFieldLaw : IsProbabilityMeasure (torusFieldLaw N ε g lam R 0) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_torusToField N).aemeasurable).2 (hasExpMoments_torus (N := N) hε hgb hR).1

private theorem pair_nonneg_torus (x y : Site) : 0 ≤ pairMoment (torusFieldLaw N ε g lam R 0) x y := by
  by_cases hx : InTorusCube N x
  · by_cases hy : InTorusCube N y
    · rw [pair_cube hx hy]
      exact FiniteSet.torus_pairMoment_nonneg hε hgb hR _ _
    · exact (pair_notMem (.inr hy)).ge
  · exact (pair_notMem (.inl hx)).ge

private theorem site_torus (x : Site) (t : ℝ) : Integrable (fun φ : Field => Real.exp (t * φ x)) (torusFieldLaw N ε g lam R 0) ∧
    ∫ φ, Real.exp (t * φ x) ∂torusFieldLaw N ε g lam R 0 ≤ Real.exp (t ^ 2 * pairMoment (torusFieldLaw N ε g lam R 0) x x / 2) := by
  have hμ := hasExpMoments_torus (N := N) hε hgb hR
  have hP := hμ.1
  have hm : AEStronglyMeasurable (fun φ : Field => Real.exp (t * φ x)) ((torusCutLawTop N ε g lam R 0).map (torusToField N)) :=
    (by fun_prop : Measurable fun φ : Field => Real.exp (t * φ x)).aestronglyMeasurable
  have hF : torusFieldLaw N ε g lam R 0 = (torusCutLawTop N ε g lam R 0).map (torusToField N) := rfl
  by_cases hx : InTorusCube N x
  · have hG := (correlationInequalitiesMoments (TorusSite N) g (-lam) _ hgb (((interactionIncreases ε hε lam).2.2 N).1 R hR)).2.2.1
    have h1 := site_exp_le hμ hG (torusProj N x) t
    rw [pair_cube hx hx, hF, integrable_map_measure hm (measurable_torusToField N).aemeasurable, integral_map (measurable_torusToField N).aemeasurable hm]
    simp only [Function.comp_def, torusToField, hx, ite_true]
    exact h1
  · rw [pair_notMem (.inl hx), hF, integrable_map_measure hm (measurable_torusToField N).aemeasurable,
      integral_map (measurable_torusToField N).aemeasurable hm]
    simp only [Function.comp_def, torusToField, hx, ite_false, mul_zero, Real.exp_zero, zero_div]
    exact ⟨integrable_const 1, by simp⟩

private theorem below_torus {Λ : Finset Site} (hΛ : ∀ x ∈ Λ, InTorusCube N x) {m : ℕ} (x : Fin m → Site) :
    spinMoment (cutBoxLaw ε g lam R Λ) univ x ≤ spinMoment (torusFieldLaw N ε g lam R 0) univ x := by
  by_cases hx : ∀ j, InTorusCube N (x j)
  · rw [spinMoment_torusFieldLaw univ fun j _ => hx j]
    exact (freeLawBelowTorus ε hε g lam R hgb hR Λ N (FiniteSet.embedsInTorus_of_cube hΛ)).1 m x
  · obtain ⟨j, hj⟩ := not_forall.1 hx
    rw [spinMoment_torusFieldLaw_of_notMem (mem_univ j) hj, cutBoxLaw, FreeLaws.spinMoment_boxLaw_of_notMem _ _ _ (mem_univ j) fun h => hj (hΛ _ h)]

private theorem compare_torus {Λ : Finset Site} (hΛ : ∀ x ∈ Λ, InTorusCube N x) {M : ℝ} (hM : ∀ y, pairMoment (torusFieldLaw N ε g lam R 0) y y ≤ M) {m : ℕ}
    (x : Fin m → Site) (hx : ∀ j, x j ∈ Λ) :
    ENNReal.ofReal (spinMoment (torusFieldLaw N ε g lam R 0) univ x - spinMoment (cutBoxLaw ε g lam R Λ) univ x) ≤
      ∑ j, ENNReal.ofReal (momentConst m M) *
        ∑' u, ENNReal.ofReal (pairMoment (torusFieldLaw N ε g lam R 0) (x j) u) * ENNReal.ofReal (excess (cutInteraction ε lam R) Λ u) := by
  have hJ := isInteractionKernel_cutInteraction hε lam hR
  have hK := ((interactionIncreases ε hε lam).2.2 N).1 R hR
  have hM0 : 0 ≤ M := (pair_nonneg_torus hε hgb hR 0 0).trans (hM 0)
  have hemb := FiniteSet.embedsInTorus_of_cube hΛ
  have hcube (j : Fin m) : InTorusCube N (x j) := hΛ _ (hx j)
  lift x to Fin m → Λ using hx
  let f : Λ → TorusSite N := fun u => torusProj N u
  have hrow (u : Λ) : ∑ v : Λ, kernelMatrix (cutInteraction ε lam R) Λ u v = ∑ z ∈ Λ, cutInteraction ε lam R (u - z) :=
    sum_coe_sort Λ fun z => cutInteraction ε lam R (u - z)
  have hpm (u v : TorusSite N) : pairMoment (ferroLaw g (-lam) (torusCutInteraction N ε lam R) 0) u v =
      pairMoment (torusFieldLaw N ε g lam R 0) (torusRep u) (torusRep v) := by
    rw [pair_cube (cube_rep u) (cube_rep v), torusProj_torusRep, torusProj_torusRep]
    rfl
  have h1 := spinMoment_sub_le_part (f := f) hemb.injective hgb (isFerromagnetic_kernelMatrix hJ Λ) hK
    (fun u v => FreeLaws.cutInteraction_le_torus hε lam hR hemb u.2 v.2)
    (D := fun u => excess (cutInteraction ε lam R) Λ (torusRep u)) (fun u => ?_) (fun y hy => ?_) (M := M) (fun y => ?_) x
  · have e2 := FreeLaws.spinMoment_boxLaw_coe g (-lam) (cutInteraction ε lam R) univ x
    rw [← e2] at h1
    rw [spinMoment_torusFieldLaw univ fun j _ => hcube j]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    have e3 (j : Fin m) : torusRep (f (x j)) = x j := hcube j
    simp only [hpm, e3]
    exact ofReal_sum_le (e := fun u : TorusSite N => torusRep u) FiniteSet.torusRep_injective (momentConst_nonneg m hM0)
      (P := fun j u => pairMoment (torusFieldLaw N ε g lam R 0) (x j) (torusRep u)) (P' := fun j u => pairMoment (torusFieldLaw N ε g lam R 0) (x j) u)
      (fun j u => pair_nonneg_torus hε hgb hR _ _) (fun j u => le_rfl) (excess (cutInteraction ε lam R) Λ)
  · have e3 : torusRep (f u) = u := hΛ _ u.2
    rw [e3, sum_torus_row N hε lam hR, hrow, excess_of_mem u.2]
  · have hy' : torusRep y ∉ Λ := fun h => hy ⟨⟨torusRep y, h⟩, torusProj_torusRep y⟩
    rw [excess_of_notMem hy']
    exact sum_torus_row_le N hε lam hR y
  · rw [hpm]
    exact hM _

end OneLaw

variable {ι : Type} {l : Filter ι} {εs : ι → ℝ} {gs : ι → ℝ≥0∞} {lams : ι → ℝ} {Rs : ι → ℝ≥0∞} {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

/-- A finite set is in the cube of every large torus. -/
theorem eventually_cube {Ns : ι → ℕ} [∀ i, NeZero (Ns i)] (hN : Tendsto Ns l atTop) (Λ : Finset Site) : ∀ᶠ i in l, ∀ x ∈ Λ, InTorusCube (Ns i) x := by
  obtain ⟨n, hn⟩ := FiniteSet.exists_subset_box Λ
  exact (hN.eventually_ge_atTop (2 * n + 1)).mono fun i hi x hx => FiniteSet.inTorusCube_of_mem_box hi (hn hx)

/-- The laws on tori whose side tends to infinity, with convergent parameters, form a `LimitFamily`. -/
theorem limitFamily_torus (h : ParamsConverge l εs gs lams Rs ε g lam R) {Ns : ι → ℕ} [∀ i, NeZero (Ns i)] (hN : Tendsto Ns l atTop) :
    LimitFamily l (fun i => torusFieldLaw (Ns i) (εs i) (gs i) (lams i) (Rs i) 0) εs gs lams Rs where
  prob := h.1.mono fun i hi => isProbabilityMeasure_torusFieldLaw hi.1 hi.2.1 hi.2.2
  site := h.1.mono fun i hi => site_torus hi.1 hi.2.1 hi.2.2
  nonneg := h.1.mono fun i hi => pair_nonneg_torus hi.1 hi.2.1 hi.2.2
  diag := h.1.mono fun i hi x => by
    have h0 : twoPoint (torusFieldLaw (Ns i) (εs i) (gs i) (lams i) (Rs i) 0) 0 = twoPoint (torusCutLawTop (Ns i) (εs i) (gs i) (lams i) (Rs i) 0) 0 := by
      rw [twoPoint_eq_pairMoment, pair_cube cube_zero cube_zero, FiniteSet.torus_pairMoment_eq, sub_self]
    by_cases hx : InTorusCube (Ns i) x
    · rw [pair_cube hx hx, FiniteSet.torus_pairMoment_eq, sub_self, h0]
    · rw [pair_notMem (.inl hx)]
      exact pair_nonneg_torus hi.1 hi.2.1 hi.2.2 0 0
  row := fun x => (eventually_cube hN {x}).mono fun i hi => by
    rw [tsum_pair (hi x (mem_singleton_self x)), lawSusceptibility_torusFieldLaw]
  below := fun Λ => (h.1.and (eventually_cube hN Λ)).mono fun i hi _ x => below_torus hi.1.1 hi.1.2.1 hi.1.2.2 hi.2 x
  test := fun Λ h0 => (h.1.and (eventually_cube hN Λ)).mono fun i hi hρ => by
    have h1 := (finiteSetTestCriterion _ hi.1.1 _ _ _ hi.1.2.1 hi.1.2.2 Λ 0 h0 le_rfl hρ).2.2 (Ns i) (FiniteSet.embedsInTorus_of_cube hi.2)
    rw [lawSusceptibility_torusFieldLaw]
    simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] at h1 ⊢
    exact h1
  compare := fun Λ => (h.1.and (eventually_cube hN Λ)).mono fun i hi _ hM _ x hx => compare_torus hi.1.1 hi.1.2.1 hi.1.2.2 hi.2 hM x hx

end Phi44Eps.Proofs.Limits
