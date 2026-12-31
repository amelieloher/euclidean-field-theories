module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Defs.S6.Signs
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.SignApproximation.Limit
import Phi44Eps.Proofs.S5.Signs.Normalisation
import Phi44Eps.Proofs.S6.Folding.Proof

/-!
# Two-point functions of finite ferromagnets under a folding

Paper `paper/phi44eps.tex`, lines 1529–1534. If the involution `τ` folds the finite ferromagnet with the matrix `J`, then `E[φ(u)φ(τv)] ≤ E[φ(u)φ(v)]` for `u, v` in the half `P`.

* For signs this is the first clause of Lemma 6.7, since the two-point functions of the folded ferromagnet are nonnegative.
* The Ising model with the parameter `b` is a multiple of the signs with the matrix `bJ`.
* For `g < ∞` the spins are limits of blocks of signs. The involution `(x,a) ↦ (τx,a)` folds the blocks for large `N`. For two signs at one site `x` the folded coupling is
  `1/N + η_N²(J(x,x) - J(x,τx))`, a coupling of the blocks of a diagonal matrix, and so it is nonnegative for large `N` by the first clause of `SignApproximation.Stmt`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.TwoPointFold

variable {V : Type} [Fintype V] {J : Matrix V V ℝ} {τ : V → V} {P : Finset V}

private theorem pairMoment_nonneg {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (u v : V) : 0 ≤ pairMoment (ferroLaw g b J 0) u v := by
  have h := (((correlationInequalitiesGriffiths V g).1 b J hgb hJ).2 2 0 ![u, v] ![]).1
  rwa [spinMoment_pair] at h

omit [Fintype V] in
/-- The folded matrix is a ferromagnet on every subset of the half `P`. -/
private theorem isFerromagnetic_folded (hJ : IsFerromagnetic J) (h : IsFolding J τ P) {U : Finset V} (hU : U ⊆ P) :
    IsFerromagnetic fun u v : U => foldedMatrix J τ u v := by
  refine ⟨Matrix.IsSymm.ext fun u v => ?_, fun u v huv => h.nonneg u (hU u.2) v (hU v.2) fun e => huv (Subtype.ext e)⟩
  have h1 : J v (τ u) = J u (τ v) := by
    rw [← h.map_eq, h.involutive, hJ.1.apply]
  simp only [foldedMatrix, h1, hJ.1.apply]

/-- Signs: the first clause of Lemma 6.7. -/
private theorem reflect_le_signs (hJ : IsFerromagnetic J) (h : IsFolding J τ P) {u v : V} (hu : u ∈ P) (hv : v ∈ P) :
    pairMoment (ferroLaw ⊤ 1 J 0) u (τ v) ≤ pairMoment (ferroLaw ⊤ 1 J 0) u v := by
  classical
  obtain ⟨𝒢, h𝒢, -⟩ := folding V J τ P hJ h
  refine sub_nonneg.1 (le_of_le_of_eq (sum_nonneg fun U hU => mul_nonneg (𝒢.nonneg U) ?_) (h𝒢 u hu v hv))
  unfold ferroTwoPointOn
  split_ifs with hm
  · exact pairMoment_nonneg ⟨ENNReal.zero_lt_top, fun _ => one_pos⟩ (isFerromagnetic_folded hJ h (mem_powerset.1 hU)) _ _
  · exact le_rfl

/-- The Ising model with the parameter `b`. -/
private theorem reflect_le_ising {b : ℝ} (hb : 0 < b) (hJ : IsFerromagnetic J) (h : IsFolding J τ P) {u v : V} (hu : u ∈ P) (hv : v ∈ P) :
    pairMoment (ferroLaw ⊤ b J 0) u (τ v) ≤ pairMoment (ferroLaw ⊤ b J 0) u v := by
  have hJ' : IsFerromagnetic (b • J) := ⟨hJ.1.smul b, fun x y hxy => mul_nonneg hb.le (hJ.2 x y hxy)⟩
  have h' : IsFolding (b • J) τ P := by
    refine ⟨h.involutive, fun x y => congrArg (b * ·) (h.map_eq x y), h.not_mem_of_mem, h.fixed, fun x hx y hy hxy => ?_⟩
    have := mul_nonneg hb.le (h.nonneg x hx y hy hxy)
    simpa only [foldedMatrix, Matrix.smul_apply, smul_eq_mul, mul_sub] using this
  have key (x y : V) : pairMoment (ferroLaw ⊤ b J 0) x y = b * pairMoment (ferroLaw ⊤ 1 (b • J) 0) x y := by
    rw [(isingNormalisation V b hb J 0).2, smul_zero, pairMoment, pairMoment,
      integral_map (by fun_prop : Measurable fun (σ : V → ℝ) x => √b * σ x).aemeasurable (by fun_prop : Measurable fun φ : V → ℝ => φ x * φ y).aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    linear_combination (σ x * σ y) * Real.mul_self_sqrt hb.le
  rw [key, key]
  exact mul_le_mul_of_nonneg_left (reflect_le_signs hJ' h' hu hv) hb.le

/-- For large `N` the involution `(x,a) ↦ (τx,a)` folds the blocks of signs. -/
private theorem isFolding_blocks [DecidableEq V] {g : ℝ≥0∞} (h0 : 0 < g) (hg : g < ⊤) (hJ : IsFerromagnetic J) (h : IsFolding J τ P) :
    ∀ᶠ N : ℕ in atTop, IsFerromagnetic (blockMatrix g J N) ∧
      IsFolding (blockMatrix g J N) (fun p => (τ p.1, p.2)) (P ×ˢ (univ : Finset (Fin N))) := by
  have hdiag : IsFerromagnetic (Matrix.diagonal fun x => J x x - J x (τ x)) :=
    ⟨Matrix.isSymm_diagonal _, fun x y hxy => by rw [Matrix.diagonal_apply_ne _ hxy]⟩
  filter_upwards [(signApproximation V g 1 h0 hg J hJ).1, (signApproximation V g 1 h0 hg _ hdiag).1] with N hN hN'
  refine ⟨⟨Matrix.IsSymm.ext fun p q => ?_, fun p q _ => hN p q⟩, ?_, fun p q => ?_, fun p hp hp' => ?_, fun p hp hp' => ?_, fun p hp q hq hpq => ?_⟩
  · simp only [blockMatrix, hJ.1.apply, eq_comm]
  · exact fun p => Prod.ext (h.involutive p.1) rfl
  · simp only [blockMatrix, h.map_eq, h.involutive.injective.eq_iff]
  · exact h.not_mem_of_mem p.1 (mem_product.1 hp).1 (mem_product.1 hp').1
  · refine Prod.ext (h.fixed p.1 (fun hm => hp ?_) fun hm => hp' ?_) rfl
    · exact mem_product.2 ⟨hm, mem_univ _⟩
    · exact mem_product.2 ⟨hm, mem_univ _⟩
  · have hp1 := (mem_product.1 hp).1
    have hq1 := (mem_product.1 hq).1
    have hne : p.1 ≠ τ q.1 := fun e => h.not_mem_of_mem _ hq1 (e ▸ hp1)
    by_cases e : p.1 = q.1
    · have := hN' p q
      simp only [blockMatrix, e, ite_true, Matrix.diagonal_apply_eq] at this
      simp only [foldedMatrix, blockMatrix, ite_eq_right hne, ite_eq_left e]
      rw [e]
      linarith
    · simp only [foldedMatrix, blockMatrix, ite_eq_right hne, ite_eq_right e]
      have := mul_nonneg (sq_nonneg (blockScale g N)) (h.nonneg _ hp1 _ hq1 e)
      simp only [foldedMatrix] at this
      linarith

/-- The two-point function of the block spins is a sum over the signs at the two sites. -/
private theorem integral_blockSpin [DecidableEq V] {g : ℝ≥0∞} {N : ℕ} (hN : IsFerromagnetic (blockMatrix g J N)) (x y : V) :
    ∫ σ, signBlockSpin g N σ x * signBlockSpin g N σ y ∂blockSignLaw g J 0 N =
      blockScale g N ^ 2 * ∑ a, ∑ c, pairMoment (ferroLaw ⊤ 1 (blockMatrix g J N) 0) (x, a) (y, c) := by
  have hexp := ((correlationInequalitiesGriffiths (V × Fin N) ⊤).1 1 _ ⟨ENNReal.zero_lt_top, fun _ => one_pos⟩ hN).1
  have hlaw : blockSignLaw g J 0 N = ferroLaw ⊤ 1 (blockMatrix g J N) 0 := by
    unfold blockSignLaw
    congr 1
    funext p
    simp
  have hint (p q : V × Fin N) : Integrable (fun σ : V × Fin N → ℝ => σ p * σ q) (ferroLaw ⊤ 1 (blockMatrix g J N) 0) := by
    have := Convergence.integrable_monomial hexp ![p, q]
    simpa [Fin.prod_univ_two] using this
  have hsum (σ : V × Fin N → ℝ) : signBlockSpin g N σ x * signBlockSpin g N σ y = blockScale g N ^ 2 * ∑ a, ∑ c, σ (x, a) * σ (y, c) := by
    rw [← sum_mul_sum, signBlockSpin, signBlockSpin]
    ring
  simp only [hlaw, hsum]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ => hint _ _]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  rw [integral_finsetSum _ fun c _ => hint _ _]
  rfl

/-- **Finite ferromagnets under a folding** (lines 1529–1534): `E[φ(u)φ(τv)] ≤ E[φ(u)φ(v)]` for `u, v` in the half `P`, also if `u = v`. -/
theorem pairMoment_reflect_le {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (h : IsFolding J τ P) {u v : V} (hu : u ∈ P) (hv : v ∈ P) :
    pairMoment (ferroLaw g b J 0) u (τ v) ≤ pairMoment (ferroLaw g b J 0) u v := by
  classical
  rcases eq_or_ne g ⊤ with rfl | hg
  · exact reflect_le_ising (hgb.2 rfl) hJ h hu hv
  have hlt : g < ⊤ := lt_top_iff_ne_top.2 hg
  have hlim (x y : V) : Tendsto (fun N : ℕ => ∫ σ, signBlockSpin g N σ x * signBlockSpin g N σ y ∂blockSignLaw g J 0 N) atTop
      (𝓝 (pairMoment (ferroLaw g b J 0) x y)) := by
    refine ((signApproximation V g b hgb.1 hlt J hJ).2 0 (fun φ => φ x * φ y) (by fun_prop) ⟨2, fun φ => ?_⟩).2.2
    have hx : |φ x| ≤ ∑ z, |φ z| := single_le_sum (f := fun z => |φ z|) (fun _ _ => abs_nonneg _) (mem_univ x)
    have hy : |φ y| ≤ ∑ z, |φ z| := single_le_sum (f := fun z => |φ z|) (fun _ _ => abs_nonneg _) (mem_univ y)
    have hS : 0 ≤ ∑ z, |φ z| := (abs_nonneg _).trans hx
    have h1 : ∑ z, |φ z| ≤ Real.exp (∑ z, |φ z|) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    calc |φ x * φ y| = |φ x| * |φ y| := abs_mul _ _
      _ ≤ Real.exp (∑ z, |φ z|) * Real.exp (∑ z, |φ z|) :=
        mul_le_mul (hx.trans h1) (hy.trans h1) (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * ∑ z, |φ z|) := by rw [← Real.exp_add, two_mul]
      _ ≤ 2 * Real.exp (2 * ∑ z, |φ z|) := le_mul_of_one_le_left (Real.exp_pos _).le one_le_two
  refine le_of_tendsto_of_tendsto (hlim u (τ v)) (hlim u v) ?_
  filter_upwards [isFolding_blocks hgb.1 hlt hJ h] with N hN
  rw [integral_blockSpin hN.1, integral_blockSpin hN.1]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun c _ => ?_) (sq_nonneg _)
  exact reflect_le_signs hN.1 hN.2 (u := (u, a)) (v := (v, c)) (mem_product.2 ⟨hu, mem_univ a⟩) (mem_product.2 ⟨hv, mem_univ c⟩)

end Phi44Eps.Proofs.TwoPointFold
