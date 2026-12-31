module

public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Comparison.Currents
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Lebowitz.LinearForms
import Phi44Eps.Proofs.S5.SignApproximation.Limit
import Phi44Eps.Proofs.S5.Signs.Normalisation

/-!
# Two interactions (Lemma 5.2)

Paper `paper/phi44eps.tex`, lines 809–828. The lower bound holds since moments increase with the interaction. The upper bound for signs (`Currents.lean`) passes to the
Ising model with any `b > 0`, whose spins are `√b σ`, and to quartic spins: two different signs at the sites `u` and `v` of a block have the excess coupling
`η_N² (J - J')(u,v)`, also for `u = v`. The terms with twice the same sign are nonnegative and are added.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Comparison

private theorem pairMoment_nonneg {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J)
    (x y : X) : 0 ≤ pairMoment (ferroLaw g b J 0) x y := by
  have h := (((correlationInequalitiesGriffiths X g).1 b J hgb hJ).2 2 2 ![x, y] ![x, y]).1
  simpa only [spinMoment_pair, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- The bound for signs with the terms `u = v`. -/
private theorem compare_signs_diagonal {V : Type} [Fintype V] {J J' : Matrix V V ℝ} (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J')
    (hle : ∀ x y, J' x y ≤ J x y) (x y : V) :
    pairMoment (ferroLaw ⊤ 1 J 0) x y - pairMoment (ferroLaw ⊤ 1 J' 0) x y ≤
      ∑ u, ∑ v, pairMoment (ferroLaw ⊤ 1 J' 0) x u * (J u v - J' u v) * pairMoment (ferroLaw ⊤ 1 J 0) v y := by
  classical
  have h1 : IsFerroParam ⊤ 1 := ⟨ENNReal.zero_lt_top, fun _ => one_pos⟩
  refine (pairMoment_compare_signs hJ hJ' (fun u v _ => hle u v) x y).trans (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pairMoment_nonneg h1 hJ' x u)) (pairMoment_nonneg h1 hJ v y)
  split_ifs
  · exact sub_nonneg.2 (hle u v)
  · exact le_rfl

/-- The covariances of the Ising model with the parameter `b`. -/
private theorem pairMoment_ising {X : Type} [Fintype X] {b : ℝ} (hb : 0 < b) (J : Matrix X X ℝ) (x y : X) :
    pairMoment (ferroLaw ⊤ b J 0) x y = b * pairMoment (ferroLaw ⊤ 1 (b • J) 0) x y := by
  have hlaw : ferroLaw ⊤ b J 0 = (ferroLaw ⊤ 1 (b • J) 0).map fun σ x => √b * σ x := by
    simpa only [smul_zero] using (isingNormalisation X b hb J 0).2
  have hm : AEMeasurable (fun (σ : X → ℝ) x => √b * σ x) (ferroLaw ⊤ 1 (b • J) 0) :=
    (show Continuous fun (σ : X → ℝ) x => √b * σ x by fun_prop).aemeasurable
  rw [pairMoment, hlaw, integral_map hm (Continuous.aestronglyMeasurable (by fun_prop)), pairMoment, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hb.le]

private theorem compare_ising {X : Type} [Fintype X] {b : ℝ} (hb : 0 < b) {J J' : Matrix X X ℝ} (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J')
    (hle : ∀ x y, J' x y ≤ J x y) (x y : X) :
    pairMoment (ferroLaw ⊤ b J 0) x y - pairMoment (ferroLaw ⊤ b J' 0) x y ≤
      ∑ u, ∑ v, pairMoment (ferroLaw ⊤ b J' 0) x u * (J u v - J' u v) * pairMoment (ferroLaw ⊤ b J 0) v y := by
  have hs {L : Matrix X X ℝ} (hL : IsFerromagnetic L) : IsFerromagnetic (b • L) :=
    ⟨hL.1.smul _, fun u v huv => mul_nonneg hb.le (hL.2 u v huv)⟩
  have key := mul_le_mul_of_nonneg_left
    (compare_signs_diagonal (hs hJ) (hs hJ') (fun u v => mul_le_mul_of_nonneg_left (hle u v) hb.le) x y) hb.le
  simp only [pairMoment_ising hb]
  rw [mul_sub] at key
  refine key.trans (le_of_eq ?_)
  simp only [mul_sum, Matrix.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-! ### Blocks of signs -/

private theorem isFerromagnetic_block {X : Type} [Fintype X] [DecidableEq X] {g : ℝ≥0∞} {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) {N : ℕ}
    (hN : ∀ p q, 0 ≤ blockMatrix g J N p q) : IsFerromagnetic (blockMatrix g J N) := by
  refine ⟨Matrix.IsSymm.ext fun p q => ?_, fun p q _ => hN p q⟩
  simp only [blockMatrix, eq_comm (a := q.1), hJ.1.apply p.1 q.1]

private theorem blockSignLaw_zero {X : Type} [Fintype X] [DecidableEq X] (g : ℝ≥0∞) (J : Matrix X X ℝ) (N : ℕ) :
    blockSignLaw g J 0 N = ferroLaw ⊤ 1 (blockMatrix g J N) 0 := by
  simp only [blockSignLaw, Pi.zero_apply, mul_zero]
  rfl

/-- The covariances of the blocks. -/
private theorem integral_blocks {X : Type} [Fintype X] [DecidableEq X] (g : ℝ≥0∞) {J : Matrix X X ℝ} (N : ℕ)
    (hB : IsFerromagnetic (blockMatrix g J N)) (x y : X) :
    ∫ σ, signBlockSpin g N σ x * signBlockSpin g N σ y ∂blockSignLaw g J 0 N =
      blockScale g N ^ 2 * ∑ a, ∑ c, pairMoment (ferroLaw ⊤ 1 (blockMatrix g J N) 0) (x, a) (y, c) := by
  have hν := (((correlationInequalitiesGriffiths (X × Fin N) ⊤).1 1 _ ⟨ENNReal.zero_lt_top, fun _ => one_pos⟩ hB)).1
  have hi (p q : X × Fin N) : Integrable (fun σ : X × Fin N → ℝ => σ p * σ q) (ferroLaw ⊤ 1 (blockMatrix g J N) 0) := by
    simpa using Lebowitz.integrable_prod_mul_prod hν {()} {()} (fun _ => p) (fun _ => q)
  have hpt (σ : X × Fin N → ℝ) : signBlockSpin g N σ x * signBlockSpin g N σ y = blockScale g N ^ 2 * ∑ a, ∑ c, σ (x, a) * σ (y, c) := by
    rw [signBlockSpin, signBlockSpin, ← sum_mul_sum]
    ring
  simp only [hpt, blockSignLaw_zero, pairMoment]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ => hi _ _]
  congr 1
  exact sum_congr rfl fun a _ => integral_finsetSum _ fun c _ => hi _ _

private theorem sum_blocks {X : Type} [Fintype X] {N : ℕ} (P Q : X × Fin N → X × Fin N → ℝ) (K : X → X → ℝ) (r : ℝ) (x y : X) :
    r * ∑ a, ∑ c, ∑ p : X × Fin N, ∑ q : X × Fin N, P (x, a) p * (r * K p.1 q.1) * Q q (y, c) =
      ∑ u, ∑ v, (r * ∑ a, ∑ d, P (x, a) (u, d)) * K u v * (r * ∑ d, ∑ c, Q (v, d) (y, c)) := by
  have h1 : ∑ a, ∑ c, ∑ p : X × Fin N, ∑ q : X × Fin N, P (x, a) p * (r * K p.1 q.1) * Q q (y, c) =
      ∑ p : X × Fin N, ∑ q : X × Fin N, (∑ a, P (x, a) p) * (r * K p.1 q.1) * ∑ c, Q q (y, c) := by
    simp only [sum_mul, mul_sum]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    exact sum_congr rfl fun q _ => sum_comm
  have h2 (u v : X) : (r * ∑ a, ∑ d, P (x, a) (u, d)) * K u v * (r * ∑ d, ∑ c, Q (v, d) (y, c)) =
      r * ∑ d, ∑ d', (∑ a, P (x, a) (u, d)) * (r * K u v) * ∑ c, Q (v, d') (y, c) := by
    rw [sum_comm (f := fun a d => P (x, a) (u, d))]
    simp only [← mul_sum, ← sum_mul]
    ring
  rw [h1]
  simp only [h2, Fintype.sum_prod_type, ← mul_sum]
  congr 1
  exact sum_congr rfl fun u _ => sum_comm

private theorem compare_blocks {X : Type} [Fintype X] [DecidableEq X] {g : ℝ≥0∞} {J J' : Matrix X X ℝ} (hle : ∀ x y, J' x y ≤ J x y) {N : ℕ}
    (hB : IsFerromagnetic (blockMatrix g J N)) (hB' : IsFerromagnetic (blockMatrix g J' N)) (x y : X) :
    ∫ σ, signBlockSpin g N σ x * signBlockSpin g N σ y ∂blockSignLaw g J 0 N - ∫ σ, signBlockSpin g N σ x * signBlockSpin g N σ y ∂blockSignLaw g J' 0 N ≤
      ∑ u, ∑ v, (∫ σ, signBlockSpin g N σ x * signBlockSpin g N σ u ∂blockSignLaw g J' 0 N) * (J u v - J' u v) *
        ∫ σ, signBlockSpin g N σ v * signBlockSpin g N σ y ∂blockSignLaw g J 0 N := by
  have hK (p q : X × Fin N) : blockMatrix g J N p q - blockMatrix g J' N p q = blockScale g N ^ 2 * (J p.1 q.1 - J' p.1 q.1) := by
    simp only [blockMatrix]
    ring
  have h0 : 0 ≤ blockScale g N ^ 2 := sq_nonneg _
  have hle' (p q : X × Fin N) : blockMatrix g J' N p q ≤ blockMatrix g J N p q := by
    rw [← sub_nonneg, hK]
    exact mul_nonneg h0 (sub_nonneg.2 (hle _ _))
  simp only [integral_blocks g N hB, integral_blocks g N hB']
  rw [← mul_sub, ← sum_sub_distrib, ← sum_blocks _ _ fun u v => J u v - J' u v]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) h0
  rw [← sum_sub_distrib]
  refine sum_le_sum fun c _ => ?_
  simpa only [hK] using compare_signs_diagonal hB hB' hle' (x, a) (y, c)

private theorem compare_quartic {X : Type} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) {J J' : Matrix X X ℝ}
    (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J') (hle : ∀ x y, J' x y ≤ J x y) (x y : X) :
    pairMoment (ferroLaw g b J 0) x y - pairMoment (ferroLaw g b J' 0) x y ≤
      ∑ u, ∑ v, pairMoment (ferroLaw g b J' 0) x u * (J u v - J' u v) * pairMoment (ferroLaw g b J 0) v y := by
  classical
  have hb (u v : X) : ExpBounded fun φ : X → ℝ => φ u * φ v := by
    simpa using Lebowitz.expBounded_prod (univ : Finset (Fin 2)) ![u, v]
  have hlim {L : Matrix X X ℝ} (hL : IsFerromagnetic L) (u v : X) :=
    ((signApproximation X g b hg ht L hL).2 0 (fun φ => φ u * φ v) (by fun_prop) (hb u v)).2.2
  refine le_of_tendsto_of_tendsto ((hlim hJ x y).sub (hlim hJ' x y))
    (tendsto_finsetSum univ fun u _ => tendsto_finsetSum univ fun v _ => ((hlim hJ' x u).mul_const (J u v - J' u v)).mul (hlim hJ v y)) ?_
  filter_upwards [(signApproximation X g b hg ht J hJ).1, (signApproximation X g b hg ht J' hJ').1] with N hN hN'
  exact compare_blocks hle (isFerromagnetic_block hJ hN) (isFerromagnetic_block hJ' hN') x y

end Comparison

open Comparison in
/-- **Lemma 5.2** (`l.ferro.compare`, line 809): comparison of two interactions. -/
theorem interactionComparison : Phi44Eps.InteractionComparison.Stmt := by
  intro X _ g b J J' hgb hJ hJ' hle
  have hG := correlationInequalitiesGriffiths X g
  refine ⟨(hG.1 b J hgb hJ).1, (hG.1 b J' hgb hJ').1, fun x y => ⟨?_, ?_⟩⟩
  · have h := hG.2 2 ![x, y] b b J' J hgb hJ' hJ le_rfl hle
    simp only [spinMoment_pair, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact sub_nonneg.2 h
  · by_cases ht : g = ⊤
    · subst ht
      exact compare_ising (hgb.2 rfl) hJ hJ' hle x y
    · exact compare_quartic hgb.1 (lt_top_iff_ne_top.2 ht) b hJ hJ' hle x y

end Phi44Eps.Proofs
