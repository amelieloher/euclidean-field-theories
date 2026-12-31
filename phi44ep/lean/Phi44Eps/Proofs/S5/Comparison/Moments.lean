module

public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Lebowitz.Covariance
import Phi44Eps.Proofs.S5.Lebowitz.LinearForms
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Two interactions, all moments

Paper `paper/phi44eps.tex`, lines 1049–1052 (in the proof of Lemma 5.8(ii)). Along the segment `J_s = J' + s(J - J')` the derivative of a moment is
`½ ∑_{u,v} (J-J')(u,v) cov_s(φ_I, φ(u)φ(v))`. The upper bound in (e.ferro.cov) and the monotonicity of the moments bound it by the right side at `s = 1`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Comparison

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ}

/-- Moments of families with any finite set of indices are nonnegative and increase with the matrix. -/
private theorem moment_mono (hgb : IsFerroParam g b) {J J' : Matrix X X ℝ} (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J')
    (hle : ∀ x y, J' x y ≤ J x y) {ι : Type*} [Fintype ι] (x : ι → X) :
    0 ≤ ∫ φ, ∏ i, φ (x i) ∂ferroLaw g b J' 0 ∧ ∫ φ, ∏ i, φ (x i) ∂ferroLaw g b J' 0 ≤ ∫ φ, ∏ i, φ (x i) ∂ferroLaw g b J 0 := by
  have hG := correlationInequalitiesGriffiths X g
  let e := (Fintype.equivFin ι).symm
  have h (φ : X → ℝ) : ∏ i, φ (x i) = ∏ i, φ (x (e i)) := (Equiv.prod_comp e fun i => φ (x i)).symm
  simp only [h]
  exact ⟨((hG.1 b J' hgb hJ').2 _ _ (x ∘ e) (x ∘ e)).1, hG.2 _ (x ∘ e) b b J' J hgb hJ' hJ le_rfl hle⟩

private theorem pair_mono (hgb : IsFerroParam g b) {J J' : Matrix X X ℝ} (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J')
    (hle : ∀ x y, J' x y ≤ J x y) (x y : X) :
    0 ≤ pairMoment (ferroLaw g b J' 0) x y ∧ pairMoment (ferroLaw g b J' 0) x y ≤ pairMoment (ferroLaw g b J 0) x y := by
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pairMoment] using moment_mono hgb hJ hJ' hle ![x, y]

private theorem erase_mono (hgb : IsFerroParam g b) {J J' : Matrix X X ℝ} (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J')
    (hle : ∀ x y, J' x y ≤ J x y) {m : ℕ} (x : Fin m → X) (i : Fin m) (v : X) :
    0 ≤ ∫ φ, φ v * ∏ i' ∈ univ.erase i, φ (x i') ∂ferroLaw g b J' 0 ∧
      ∫ φ, φ v * ∏ i' ∈ univ.erase i, φ (x i') ∂ferroLaw g b J' 0 ≤ ∫ φ, φ v * ∏ i' ∈ univ.erase i, φ (x i') ∂ferroLaw g b J 0 := by
  have h := moment_mono hgb hJ hJ' hle fun o : Option (univ.erase i : Finset (Fin m)) => o.elim v fun i' => x i'
  simpa only [Fintype.prod_option, Option.elim_none, Option.elim_some, fun φ : X → ℝ => prod_coe_sort (univ.erase i) fun a => φ (x a)] using h

/-- The covariance of a product of spins with `½⟨φ,Kφ⟩`. -/
private theorem covariance_exponent {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (K : Matrix X X ℝ) {m : ℕ} (x : Fin m → X) :
    cov[fun φ => ∏ i, φ (x i), ferroExponent K 0; μ] =
      ∑ u, ∑ v, K u v / 2 * cov[fun φ => ∏ i, φ (x i), fun φ => φ u * φ v; μ] := by
  have := hμ.1
  have hL {F : (X → ℝ) → ℝ} (hF : Continuous F) (hb : ExpBounded F) : MemLp F 2 μ := by
    rw [memLp_two_iff_integrable_sq hF.aestronglyMeasurable]
    simp_rw [pow_two]
    exact Lebowitz.integrable_of_expBounded hμ (hF.mul hF) (expBounded_mul hb hb)
  have hF := hL (F := fun φ => ∏ i, φ (x i)) (by fun_prop) (Lebowitz.expBounded_prod univ x)
  have hP (u v : X) : MemLp (fun φ : X → ℝ => K u v / 2 * (φ u * φ v)) 2 μ :=
    (hL (F := fun φ => φ u * φ v) (by fun_prop) (by simpa using Lebowitz.expBounded_prod (univ : Finset (Fin 2)) ![u, v])).const_mul _
  have hE : ferroExponent K 0 = fun φ : X → ℝ => ∑ u, ∑ v, K u v / 2 * (φ u * φ v) := by
    funext φ
    simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, sum_div]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [hE, covariance_fun_sum_right (fun u => memLp_finsetSum _ fun v _ => hP u v) hF]
  refine sum_congr rfl fun u _ => ?_
  rw [covariance_fun_sum_right (hP u) hF]
  exact sum_congr rfl fun v _ => covariance_const_mul_right _

omit [Fintype X] in
/-- The bound (e.ferro.cov) for a product of spins and `φ(u)φ(v)`. -/
private theorem covariance_pair_le {μ : Measure (X → ℝ)} (hc : CovarianceBound μ) {m : ℕ} (x : Fin m → X) (u v : X) :
    cov[fun φ => ∏ i, φ (x i), fun φ => φ u * φ v; μ] ≤
      ∑ i, (pairMoment μ (x i) u * ∫ φ, φ v * ∏ i' ∈ univ.erase i, φ (x i') ∂μ +
        pairMoment μ (x i) v * ∫ φ, φ u * ∏ i' ∈ univ.erase i, φ (x i') ∂μ) := by
  have h := hc m 2 x ![u, v]
  have e0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have e2 (i : Fin m) (w : X) (φ : X → ℝ) : φ w * ∏ i' ∈ univ.erase i, φ (x i') = (∏ i' ∈ univ.erase i, φ (x i')) * φ w := mul_comm _ _
  simp only [e2]
  simpa only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e0, e1, prod_singleton] using h

/-- The derivative along the segment is at most the right side at the end of the segment. -/
private theorem covariance_exponent_le (hgb : IsFerroParam g b) {J L K : Matrix X X ℝ} (hJ : IsFerromagnetic J) (hL : IsFerromagnetic L)
    (hle : ∀ x y, L x y ≤ J x y) (hK : K.IsSymm) (hK0 : ∀ x y, 0 ≤ K x y) {m : ℕ} (x : Fin m → X) :
    cov[fun φ => ∏ i, φ (x i), ferroExponent K 0; ferroLaw g b L 0] ≤
      ∑ i, ∑ u, ∑ v, pairMoment (ferroLaw g b J 0) (x i) u * K u v * ∫ φ, φ v * ∏ i' ∈ univ.erase i, φ (x i') ∂ferroLaw g b J 0 := by
  obtain ⟨hμ, hc⟩ := correlationInequalitiesCovariance X g b L hgb hL
  let G : Fin m → X → ℝ := fun i u => pairMoment (ferroLaw g b J 0) (x i) u
  let E : Fin m → X → ℝ := fun i v => ∫ φ, φ v * ∏ i' ∈ univ.erase i, φ (x i') ∂ferroLaw g b J 0
  have h1 (i : Fin m) (u v : X) : pairMoment (ferroLaw g b L 0) (x i) u * ∫ φ, φ v * ∏ i' ∈ univ.erase i, φ (x i') ∂ferroLaw g b L 0 ≤ G i u * E i v := by
    obtain ⟨ha, hb⟩ := pair_mono hgb hJ hL hle (x i) u
    obtain ⟨hc, hd⟩ := erase_mono hgb hJ hL hle x i v
    exact mul_le_mul hb hd hc (ha.trans hb)
  rw [covariance_exponent hμ]
  calc ∑ u, ∑ v, K u v / 2 * cov[fun φ => ∏ i, φ (x i), fun φ => φ u * φ v; ferroLaw g b L 0]
      ≤ ∑ u, ∑ v, K u v / 2 * ∑ i, (G i u * E i v + G i v * E i u) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          ((covariance_pair_le hc x u v).trans (sum_le_sum fun i _ => add_le_add (h1 i u v) (h1 i v u))) (div_nonneg (hK0 u v) zero_le_two)
    _ = ∑ i, ∑ u, ∑ v, K u v / 2 * (G i u * E i v + G i v * E i u) := by
        simp only [mul_sum]
        rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
    _ = ∑ i, ∑ u, ∑ v, G i u * K u v * E i v := by
        refine sum_congr rfl fun i _ => ?_
        have h2 : ∑ u, ∑ v, K u v / 2 * (G i v * E i u) = ∑ u, ∑ v, K u v / 2 * (G i u * E i v) := by
          rw [sum_comm]
          exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hK.apply u v]
        simp only [mul_add, sum_add_distrib]
        rw [h2, ← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun v _ => by ring

end Comparison

open Comparison in
/-- **Two interactions, all moments** (lines 1049–1052). -/
theorem momentComparison : Phi44Eps.MomentComparison.Stmt := by
  intro X _ g b J J' hgb hJ hJ' hle m x
  refine ⟨sub_nonneg.2 ((correlationInequalitiesGriffiths X g).2 m x b b J' J hgb hJ' hJ le_rfl hle), ?_⟩
  let A : ℝ → Matrix X X ℝ := fun s => J' + s • (J - J')
  let f : ℝ → ℝ := fun s => ∫ φ, ∏ i, φ (x i) ∂ferroLaw g b (A s) 0
  have hd : ∀ s, HasDerivAt f (cov[fun φ => ∏ i, φ (x i), ferroExponent (J - J') 0; ferroLaw g b (A s) 0]) s := fun s =>
    ferroLawDerivative X g b A (fun _ => 0) (J - J') 0 s hgb
      (fun u v => by simpa [A] using ((hasDerivAt_id s).mul_const ((J - J') u v)).const_add (J' u v))
      (fun u => by simpa using hasDerivAt_const s (0 : ℝ)) _ (by fun_prop) (Lebowitz.expBounded_prod univ x)
  have hK0 (u v : X) : 0 ≤ (J - J') u v := sub_nonneg.2 (hle u v)
  have hA (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsFerromagnetic (A s) := by
    refine ⟨hJ'.1.add ((hJ.1.sub hJ'.1).smul s), fun u v huv => ?_⟩
    simpa [A] using add_nonneg (hJ'.2 u v huv) (mul_nonneg hs.1 (hK0 u v))
  have hAle (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u v : X) : A s u v ≤ J u v := by
    have := mul_le_mul_of_nonneg_right hs.2 (hK0 u v)
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at this ⊢
    linarith
  have key := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le (f := f) (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt) (fun s hs => by
      have hs' := interior_subset hs
      rw [(hd s).deriv]
      exact covariance_exponent_le hgb hJ (hA s hs') (hAle s hs') (hJ.1.sub hJ'.1) hK0 x)
    0 (Set.left_mem_Icc.2 zero_le_one) 1 (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simpa [f, A, spinMoment] using key

end Phi44Eps.Proofs
