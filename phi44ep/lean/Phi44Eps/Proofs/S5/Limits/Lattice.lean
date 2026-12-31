module

public import Phi44Eps.Proofs.S5.Limits.Family
import Phi44Eps.Proofs.S5.FiniteSet.Criterion
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Pair

/-!
# Lemma 5.8(ii): the free states on `ℤ³`

Paper `paper/phi44eps.tex`, lines 1043–1054. The comparison of all moments is made in a finite set `Λ' ⊇ Λ` and passes to `ℤ³` as `Λ' ↑ ℤ³`.

* `ofReal_sum_le`: a sum over a finite set of sites as a part of the sum over `ℤ³`; also used on tori.
* `site_exp_le`: the bound (e.ferro.gauss) for one spin.
* `limitFamily_lattice`: the free states form a `LimitFamily`.
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Limits

private theorem ofReal_sum_le_sum {κ : Type*} (s : Finset κ) (a : κ → ℝ) : ENNReal.ofReal (∑ j ∈ s, a j) ≤ ∑ j ∈ s, ENNReal.ofReal (a j) :=
  le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) s a

theorem ofReal_sum_le {Y κ : Type*} [Fintype Y] [Fintype κ] {e : Y → Site} (he : Function.Injective e) {B : ℝ} (hB : 0 ≤ B) {P : κ → Y → ℝ} {P' : κ → Site → ℝ}
    (hP : ∀ j u, 0 ≤ P j u) (hPP : ∀ j u, P j u ≤ P' j (e u)) (D : Site → ℝ) :
    ENNReal.ofReal (∑ j, ∑ u, B * (P j u * D (e u))) ≤ ∑ j, ENNReal.ofReal B * ∑' u, ENNReal.ofReal (P' j u) * ENNReal.ofReal (D u) := by
  refine (ofReal_sum_le_sum _ _).trans (sum_le_sum fun j _ => (ofReal_sum_le_sum _ _).trans ?_)
  simp only [ENNReal.ofReal_mul hB, ENNReal.ofReal_mul (hP _ _), ← mul_sum]
  refine mul_le_mul_right ((sum_le_sum fun u _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hPP j u)) _).trans ?_) _
  rw [← tsum_fintype (L := .unconditional Y)]
  exact ENNReal.tsum_comp_le_tsum_of_injective he fun u => ENNReal.ofReal (P' j u) * ENNReal.ofReal (D u)

/-- The Gaussian bound for one spin. -/
theorem site_exp_le {X : Type*} {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (hG : GaussianMomentBounds μ) (x : X) (t : ℝ) :
    Integrable (fun φ : X → ℝ => Real.exp (t * φ x)) μ ∧ ∫ φ, Real.exp (t * φ x) ∂μ ≤ Real.exp (t ^ 2 * pairMoment μ x x / 2) := by
  refine ⟨(hμ.2 {x} |t|).mono' (by fun_prop : Measurable fun φ : X → ℝ => Real.exp (t * φ x)).aestronglyMeasurable (ae_of_all _ fun φ => ?_), ?_⟩
  · rw [Real.norm_eq_abs, Real.abs_exp, sum_singleton, ← abs_mul]
    exact Real.exp_le_exp.2 (le_abs_self _)
  · have h := (hG {x} fun _ => t).2
    simp only [linearSum, absQuadratic, sum_singleton] at h
    refine h.trans_eq ?_
    rw [mul_right_comm, abs_mul_abs_self, ← sq]

section OneLaw

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R)
include hε hgb hR

private theorem compare_lattice (Λ : Finset Site) {M : ℝ} (hM : ∀ y, pairMoment (cutLawTop ε g lam R 0) y y ≤ M) {m : ℕ} (x : Fin m → Site) (hx : ∀ j, x j ∈ Λ) :
    ENNReal.ofReal (spinMoment (cutLawTop ε g lam R 0) univ x - spinMoment (cutBoxLaw ε g lam R Λ) univ x) ≤
      ∑ j, ENNReal.ofReal (momentConst m M) *
        ∑' u, ENNReal.ofReal (pairMoment (cutLawTop ε g lam R 0) (x j) u) * ENNReal.ofReal (excess (cutInteraction ε lam R) Λ u) := by
  have hJ := isInteractionKernel_cutInteraction hε lam hR
  have hM0 : 0 ≤ M := (Sources.pairMoment_freeState_nonneg hgb hJ 0 0).trans (hM 0)
  lift x to Fin m → Λ using hx
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
    ((FreeInequalities.tendsto_spinMoment hgb hJ univ fun j => (x j : Site)).sub_const _)) ?_
  filter_upwards [eventually_ge_atTop Λ] with Λ' hΛ
  let f : Λ → Λ' := fun u => ⟨u, hΛ u.2⟩
  have hf : Function.Injective f := fun u v h => Subtype.ext (congrArg (fun w : Λ' => (w : Site)) h)
  have hrow (Λ₁ : Finset Site) (u : Site) : ∑ v : Λ₁, cutInteraction ε lam R (u - v.1) = ∑ z ∈ Λ₁, cutInteraction ε lam R (u - z) :=
    sum_coe_sort Λ₁ fun z => cutInteraction ε lam R (u - z)
  have hpm (u v : Λ') : pairMoment (ferroLaw g (-lam) (kernelMatrix (cutInteraction ε lam R) Λ') 0) u v = pairMoment (cutBoxLaw ε g lam R Λ') u v :=
    (Sources.pairMoment_boxLaw_of_mem g (-lam) (cutInteraction ε lam R) u.2 v.2).symm
  have h1 := spinMoment_sub_le_part hf hgb (isFerromagnetic_kernelMatrix hJ Λ) (isFerromagnetic_kernelMatrix hJ Λ') (fun u v => le_rfl)
    (D := fun u => excess (cutInteraction ε lam R) Λ u.1) (fun u => ?_) (fun y hy => ?_) (M := M) (fun y => ?_) x
  · have e1 := FreeLaws.spinMoment_boxLaw_coe g (-lam) (cutInteraction ε lam R) univ (f ∘ x)
    have e2 := FreeLaws.spinMoment_boxLaw_coe g (-lam) (cutInteraction ε lam R) univ x
    rw [← e1, ← e2] at h1
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    simp only [hpm]
    exact ofReal_sum_le (e := fun u : Λ' => (u : Site)) Subtype.val_injective (momentConst_nonneg m hM0)
      (P := fun j u => pairMoment (cutBoxLaw ε g lam R Λ') (x j) u) (P' := fun j u => pairMoment (cutLawTop ε g lam R 0) (x j) u)
      (fun j u => Sources.pairMoment_boxLaw_nonneg hgb hJ Λ' _ _) (fun j u => Sources.pairMoment_boxLaw_le hgb hJ Λ' _ _) (excess (cutInteraction ε lam R) Λ)
  · have h := sum_box_row_le hJ hΛ u.2
    rwa [← hrow, ← hrow] at h
  · have hy' : y.1 ∉ Λ := fun h => hy ⟨⟨y.1, h⟩, rfl⟩
    have h := sum_box_row_le' hJ y.2 hy'
    rwa [← hrow] at h
  · rw [hpm]
    exact (Sources.pairMoment_boxLaw_le hgb hJ Λ' _ _).trans (hM y)

end OneLaw

variable {ι : Type} {l : Filter ι} {εs : ι → ℝ} {gs : ι → ℝ≥0∞} {lams : ι → ℝ} {Rs : ι → ℝ≥0∞} {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

/-- The free states with convergent parameters form a `LimitFamily`. -/
theorem limitFamily_lattice (h : ParamsConverge l εs gs lams Rs ε g lam R) :
    LimitFamily l (fun i => cutLawTop (εs i) (gs i) (lams i) (Rs i) 0) εs gs lams Rs where
  prob := h.1.mono fun i hi => (freeStateLimit _ _ _ hi.2.1 (isInteractionKernel_cutInteraction hi.1 _ hi.2.2)).2.1.1
  site := h.1.mono fun i hi x t => by
    have h1 := (freeStateInequalities _ _ _ hi.2.1 (isInteractionKernel_cutInteraction hi.1 (lams i) hi.2.2)).2
    exact site_exp_le h1.expMoments h1.gaussian x t
  nonneg := h.1.mono fun i hi => Sources.pairMoment_freeState_nonneg hi.2.1 (isInteractionKernel_cutInteraction hi.1 _ hi.2.2)
  diag := h.1.mono fun i hi x => by
    have h1 := Sources.pairMoment_freeState_eq hi.2.1 (isInteractionKernel_cutInteraction hi.1 (lams i) hi.2.2) x x
    rw [sub_self] at h1
    exact h1.le
  row := fun x => h.1.mono fun i hi => (tsum_pair_eq hi.1 hi.2.1 hi.2.2 x).le
  below := fun Λ => h.1.mono fun i hi m x => ((freeStateLimit _ _ _ hi.2.1 (isInteractionKernel_cutInteraction hi.1 _ hi.2.2)).2.2.2.1 m x).2 Λ
  test := fun Λ h0 => h.1.mono fun i hi hρ => by
    have h1 := (finiteSetTestCriterion _ hi.1 _ _ _ hi.2.1 hi.2.2 Λ 0 h0 le_rfl hρ).2.1
    simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] at h1 ⊢
    exact h1
  compare := fun Λ => h.1.mono fun i hi _ hM _ x hx => compare_lattice hi.1 hi.2.1 hi.2.2 Λ hM x hx

end Phi44Eps.Proofs.Limits
