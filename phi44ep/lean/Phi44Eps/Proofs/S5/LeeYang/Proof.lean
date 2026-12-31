module

public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Statements.Foundations.FndA.LeeYang
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.LeeYang.ProductLimit
import Phi44Eps.Proofs.Foundations.LeeYang.ProductSigns
import Phi44Eps.Proofs.Foundations.LogLaplace.Newman
import Phi44Eps.Proofs.S5.SignApproximation.Limit
import Phi44Eps.Proofs.S5.Signs.Normalisation

/-!
# Lemma 5.3 (Lee and Yang, in the form of Newman)

Target `leeYang : Phi44Eps.LeeYang.Stmt`; paper `paper/phi44eps.tex`, `l.ferro.LY`, lines 833–845.

* `isNewmanProduct_top`: for `g = ∞` the variable `⟨f,φ⟩` is `⟨√b f,σ⟩` for signs `σ` with the matrix `bJ` (`isingNormalisation`), and `newmanProductSigns` applies.
* `isNewmanProduct_quartic`: for `g < ∞` the variable `⟨f,φ⟩` is the limit in law of the variables `⟨f,φ_N⟩` of the blocks of signs (`signApproximation`). These are sums of signs
  with nonnegative coefficients, and their second moments converge, so they are bounded. `newmanProductLimit` applies.
* `leeYang`: a law as in the lemma is a limit in law of such variables with bounded variances, so `newmanProductLimit` applies again; the formulas for the variance and for the
  cumulants are `newmanProductCumulants`.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs

namespace LeeYangSum

variable {X : Type} [Fintype X]

private theorem continuous_sum (f : X → ℝ) : Continuous fun φ : X → ℝ => ∑ x, f x * φ x := by fun_prop

private theorem isProbabilityMeasure_sum {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (f : X → ℝ) :
    IsProbabilityMeasure ((ferroLaw g b J 0).map fun φ => ∑ x, f x * φ x) := by
  have := isProbabilityMeasure_ferroLaw hg b J 0
  exact (Measure.isProbabilityMeasure_map_iff (continuous_sum f).aemeasurable).2 this

/-! ### Signs -/

/-- The product formula for `⟨f,φ⟩` in the Ising model. -/
private theorem isNewmanProduct_top {b : ℝ} (hb : 0 < b) {J : Matrix X X ℝ} {f : X → ℝ} (hJ : IsFerromagnetic J) (hf : ∀ x, 0 ≤ f x) :
    ∃ (v : ℝ) (u : ℕ → ℝ), IsNewmanProduct ((ferroLaw ⊤ b J 0).map fun φ => ∑ x, f x * φ x) v u := by
  have hJ' : IsFerromagnetic (b • J) := ⟨hJ.1.smul b, fun x y hxy => mul_nonneg hb.le (hJ.2 x y hxy)⟩
  have h := newmanProductSigns X (b • J) (fun x => √b * f x) hJ' fun x => mul_nonneg (Real.sqrt_nonneg b) (hf x)
  have e : (ferroLaw ⊤ b J 0).map (fun φ => ∑ x, f x * φ x) = (ferroLaw ⊤ 1 (b • J) 0).map fun φ => ∑ x, √b * f x * φ x := by
    rw [(isingNormalisation X b hb J 0).2, smul_zero, Measure.map_map (continuous_sum f).measurable (by fun_prop)]
    congr 1
    funext φ
    exact sum_congr rfl fun x _ => by ring
  rwa [e]

/-! ### Quartic spins -/

omit [Fintype X] in
private theorem isFerromagnetic_blockMatrix [DecidableEq X] {g : ℝ≥0∞} {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) {N : ℕ}
    (hN : ∀ p q, 0 ≤ blockMatrix g J N p q) : IsFerromagnetic (blockMatrix g J N) := by
  refine ⟨Matrix.IsSymm.ext fun p q => ?_, fun p q _ => hN p q⟩
  simp only [blockMatrix, hJ.1.apply p.1 q.1, eq_comm (a := q.1)]

private theorem blockScale_nonneg (g : ℝ≥0∞) (N : ℕ) : 0 ≤ blockScale g N := by
  unfold blockScale
  positivity

private theorem sum_signBlockSpin (g : ℝ≥0∞) (N : ℕ) (f : X → ℝ) (σ : X × Fin N → ℝ) :
    ∑ x, f x * signBlockSpin g N σ x = ∑ p : X × Fin N, blockScale g N * f p.1 * σ p := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [signBlockSpin, mul_sum, mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- The law of `⟨f,φ_N⟩` for a block of signs. -/
private theorem isNewmanProduct_block [DecidableEq X] {g : ℝ≥0∞} {J : Matrix X X ℝ} {f : X → ℝ} (hJ : IsFerromagnetic J) (hf : ∀ x, 0 ≤ f x) {N : ℕ}
    (hN : ∀ p q, 0 ≤ blockMatrix g J N p q) :
    ∃ (v : ℝ) (u : ℕ → ℝ), IsNewmanProduct ((blockSignLaw g J 0 N).map fun σ => ∑ x, f x * signBlockSpin g N σ x) v u := by
  have h := newmanProductSigns (X × Fin N) (blockMatrix g J N) (fun p => blockScale g N * f p.1) (isFerromagnetic_blockMatrix hJ hN)
    fun p => mul_nonneg (blockScale_nonneg g N) (hf p.1)
  have e : (fun p : X × Fin N => blockScale g N * (0 : X → ℝ) p.1) = 0 := by
    funext p
    simp
  simp only [sum_signBlockSpin]
  rwa [blockSignLaw, e]

private theorem sq_sum_bound (f φ : X → ℝ) :
    |(∑ x, f x * φ x) ^ 2| ≤ (2 * (∑ x, |f x|) ^ 2 + 1) * Real.exp ((2 * (∑ x, |f x|) ^ 2 + 1) * ∑ x, |φ x|) := by
  set M := ∑ x, |f x|
  set S := ∑ x, |φ x|
  have hS : 0 ≤ S := sum_nonneg fun x _ => abs_nonneg _
  have hM : 0 ≤ M := sum_nonneg fun x _ => abs_nonneg _
  have h1 : |∑ x, f x * φ x| ≤ M * S := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun x => |φ x|) (fun y _ => abs_nonneg _) (mem_univ x)) (abs_nonneg _)
  have h2 : S ^ 2 ≤ 2 * Real.exp S := by linarith [Real.quadratic_le_exp_of_nonneg hS]
  have h3 : Real.exp S ≤ Real.exp ((2 * M ^ 2 + 1) * S) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_left hS (by linarith [sq_nonneg M]))
  calc |(∑ x, f x * φ x) ^ 2| = |∑ x, f x * φ x| ^ 2 := abs_pow _ _
    _ ≤ (M * S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = M ^ 2 * S ^ 2 := mul_pow _ _ _
    _ ≤ M ^ 2 * (2 * Real.exp S) := mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
    _ ≤ (2 * M ^ 2 + 1) * Real.exp S := by linarith [Real.exp_pos S]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The product formula for `⟨f,φ⟩` with quartic spins. -/
private theorem isNewmanProduct_quartic {g : ℝ≥0∞} (hg0 : 0 < g) (hg1 : g < ⊤) (b : ℝ) {J : Matrix X X ℝ} {f : X → ℝ} (hJ : IsFerromagnetic J)
    (hf : ∀ x, 0 ≤ f x) : ∃ (v : ℝ) (u : ℕ → ℝ), IsNewmanProduct ((ferroLaw g b J 0).map fun φ => ∑ x, f x * φ x) v u := by
  classical
  obtain ⟨hpos, hlim⟩ := signApproximation X g b hg0 hg1 J hJ
  -- convergence of `E[G(⟨f,φ_N⟩)]`
  have hmap : ∀ G : ℝ → ℝ, Continuous G → (∃ C : ℝ, ∀ φ : X → ℝ, |G (∑ x, f x * φ x)| ≤ C * Real.exp (C * ∑ x, |φ x|)) →
      Tendsto (fun N => ∫ s, G s ∂(blockSignLaw g J 0 N).map fun σ => ∑ x, f x * signBlockSpin g N σ x) atTop
        (𝓝 (∫ s, G s ∂(ferroLaw g b J 0).map fun φ => ∑ x, f x * φ x)) := by
    intro G hG hb
    have h := (hlim 0 (fun φ => G (∑ x, f x * φ x)) (hG.comp (continuous_sum f)) hb).2.2
    rw [integral_map (continuous_sum f).aemeasurable hG.aestronglyMeasurable]
    refine h.congr fun N => ?_
    have hc : Continuous fun σ : X × Fin N → ℝ => ∑ x, f x * signBlockSpin g N σ x := by
      unfold signBlockSpin
      fun_prop
    rw [integral_map hc.aemeasurable hG.aestronglyMeasurable]
  have hsq := hmap (fun s => s ^ 2) (by fun_prop) ⟨_, sq_sum_bound f⟩
  set M := ∫ s, s ^ 2 ∂(ferroLaw g b J 0).map fun φ => ∑ x, f x * φ x
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hpos.and (hsq.eventually_le_const (lt_add_one M)))
  choose v u hvu using fun k => isNewmanProduct_block hJ hf (hN₀ (k + N₀) (Nat.le_add_left _ _)).1
  refine newmanProductLimit _ v u _ (M + 1) hvu (fun k => (hN₀ (k + N₀) (Nat.le_add_left _ _)).2) (isProbabilityMeasure_sum hg0 b J f) fun F => ?_
  refine (hmap F F.continuous ⟨‖F‖, fun φ => ?_⟩).comp (tendsto_add_atTop_nat N₀)
  refine (F.norm_coe_le_norm _).trans (le_mul_of_one_le_right (norm_nonneg F) (Real.one_le_exp ?_))
  exact mul_nonneg (norm_nonneg F) (sum_nonneg fun x _ => abs_nonneg _)

private theorem isNewmanProduct_of_isFerromagneticSum {ν : Measure ℝ} (h : IsFerromagneticSum ν) : ∃ (v : ℝ) (u : ℕ → ℝ), IsNewmanProduct ν v u := by
  obtain ⟨X, _, g, b, J, f, hg, hJ, hf, rfl⟩ := h
  rcases eq_or_ne g ⊤ with rfl | hg1
  · exact isNewmanProduct_top (hg.2 rfl) hJ hf
  · exact isNewmanProduct_quartic hg.1 hg1.lt_top b hJ hf

end LeeYangSum

/-- **Lemma 5.3** (`l.ferro.LY`, line 833; Lee and Yang, in the form of Newman). -/
theorem leeYang : Phi44Eps.LeeYang.Stmt := by
  intro ν ⟨hν, ν', C, hsum, hC, hlim⟩
  choose vs us hvu using fun k => LeeYangSum.isNewmanProduct_of_isFerromagneticSum (hsum k)
  obtain ⟨v, u, h⟩ := newmanProductLimit ν' vs us ν C hvu hC hν fun F => hlim F F.continuous ⟨‖F‖, F.norm_coe_le_norm⟩
  obtain ⟨hvar, -, hcum⟩ := newmanProductCumulants ν v u h
  exact ⟨h.expMoments, v, u, h.nonneg, h.nonneg_seq, h.summable, hvar, h.transform, fun n hn => (hcum n hn).2⟩

end Phi44Eps.Proofs
