module

public import YMFlow.M2.Proofs.CovOps.Cop
import YMFlow.Lib.Resolvent.Resolvent01

/-!
# x.covops, helper: coercivity of `K_∞ + T̄*T̄` on the free links

The upper bound `⟨g,Γg⟩ ≤ C|g|²` of l.fluctuation (i) and the Legendre supremum `⟨g,Γg⟩ = sup_A {2⟨g,A⟩ - ⟨A,MA⟩}`,
read at `g = C⁻¹A`, give `⟨A,MA⟩ ≥ C⁻¹|A|²` for finitely supported `A` vanishing on the tree.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.CovOps

open YMFlow

theorem l2sq_fin (s : Finset (Link ℤ)) (A : Field ℤ ℝ) (h0 : ∀ e ∉ s, A e = 0) : l2sq A = ∑ e ∈ s, A e ^ 2 :=
  tsum_eq_sum fun e he => by rw [h0 e he]; ring

theorem freeL2_fin (b : ℕ) (s : Finset (Link ℤ)) (A : Field ℤ ℝ) (h0 : ∀ e ∉ s, A e = 0)
    (hf : ∀ e, inTree b e → A e = 0) : FreeL2 b A :=
  ⟨summable_of_ne_finset_zero (s := s) fun e he => by rw [h0 e he]; ring, hf⟩

theorem pair_fin (K : Kern) (s : Finset (Link ℤ)) (A : Field ℤ ℝ) (h0 : ∀ e ∉ s, A e = 0) :
    K.pair A A = ∑ e ∈ s, ∑ e' ∈ s, A e * K e e' * A e' := by
  unfold Kern.pair l2inner
  rw [tsum_eq_sum (s := s) fun e he => by rw [h0 e he, zero_mul]]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold Kern.act
  rw [tsum_eq_sum (s := s) fun e' he => by rw [h0 e' he, smul_zero], Finset.mul_sum]
  exact Finset.sum_congr rfl fun e' _ => by rw [smul_eq_mul]; ring

theorem tb_fin (p : BlockParams) (hb : 1 ≤ p.b) (s : Finset (Link ℤ)) (A : Field ℤ ℝ)
    (h0 : ∀ e ∉ s, A e = 0) :
    l2sq (p.Tb A) = ∑ e ∈ s, ∑ e' ∈ s, A e * (∑' f, p.TbKern f e * p.TbKern f e') * A e' := by
  classical
  set F := s.biUnion fun e => colSet p e
  have hF : ∀ e ∈ s, ∀ f ∉ F, p.TbKern f e = 0 := fun e he f hf =>
    TbKern_col_zero p hb e f fun h => hf (Finset.mem_biUnion.2 ⟨e, he, h⟩)
  have hT : ∀ f, p.Tb A f = ∑ e ∈ s, p.TbKern f e * A e := fun f => by
    rw [Lib.Resolvent.Tb_eq_tsum, tsum_eq_sum (s := s) fun e he => by rw [h0 e he, mul_zero]]
  have h1 : l2sq (p.Tb A) = ∑ f ∈ F, p.Tb A f ^ 2 := by
    refine tsum_eq_sum fun f hf => ?_
    rw [hT, Finset.sum_eq_zero fun e he => by rw [hF e he f hf, zero_mul]]
    ring
  rw [h1]
  have h2 : ∀ f, p.Tb A f ^ 2 = ∑ e ∈ s, ∑ e' ∈ s, A e * (p.TbKern f e * p.TbKern f e') * A e' := fun f => by
    rw [hT, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [tsum_eq_sum (s := F) fun f hf => by rw [hF e he f hf, zero_mul], Finset.mul_sum, Finset.sum_mul]

theorem mker_fin (p : BlockParams) (hb : 1 ≤ p.b) (K : Kern) (s : Finset (Link ℤ)) (A : Field ℤ ℝ)
    (h0 : ∀ e ∉ s, A e = 0) :
    K.pair A A + l2sq (p.Tb A) = ∑ e ∈ s, ∑ e' ∈ s, A e * Mker p K e e' * A e' := by
  rw [pair_fin K s A h0, tb_fin p hb s A h0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e' _ => by rw [Mker]; ring

/-- **Coercivity of `K + T̄*T̄`** on the finitely supported fields which vanish on the tree. -/
theorem mker_coercive (p : BlockParams) (hb : 1 ≤ p.b) (K : Kern) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hV : ∀ g, Memℓ2 g → gammaSup p K g = (K.gamma p).pair g g)
    (hG : ∀ g, FreeL2 p.b g → c * l2sq g ≤ (K.gamma p).pair g g ∧ (K.gamma p).pair g g ≤ C * l2sq g)
    (s : Finset (Link ℤ)) (A : Field ℤ ℝ) (h0 : ∀ e ∉ s, A e = 0) (hf : ∀ e, inTree p.b e → A e = 0) :
    C⁻¹ * ∑ e ∈ s, A e ^ 2 ≤ ∑ e ∈ s, ∑ e' ∈ s, A e * Mker p K e e' * A e' := by
  set S := ∑ e ∈ s, A e ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS0.eq_or_lt with hS | hS
  · have hA : ∀ e ∈ s, A e = 0 := fun e he =>
      pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hS.symm e he)
    rw [← hS, mul_zero, Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun e' _ => by rw [hA e he]; ring]
  set g : Field ℤ ℝ := fun e => C⁻¹ * A e
  have hg0 : ∀ e ∉ s, g e = 0 := fun e he => by simp only [g, h0 e he, mul_zero]
  have hgF : FreeL2 p.b g := freeL2_fin p.b s g hg0 fun e he => by simp only [g, hf e he, mul_zero]
  have hAF : FreeL2 p.b A := freeL2_fin p.b s A h0 hf
  have hgS : l2sq g = C⁻¹ ^ 2 * S := by
    rw [l2sq_fin s g hg0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by simp only [g]; ring
  have hgA : l2inner g A = C⁻¹ * S := by
    unfold l2inner
    rw [tsum_eq_sum (s := s) fun e he => by rw [h0 e he, mul_zero], Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by simp only [g]; ring
  obtain ⟨h1, h2⟩ := hG g hgF
  have hpos : 0 < (K.gamma p).pair g g := lt_of_lt_of_le (by rw [hgS]; positivity) h1
  have hbd : BddAbove (Set.range fun B : {B : Field ℤ ℝ // FreeL2 p.b B} =>
      2 * l2inner g B.1 - (K.pair B.1 B.1 + l2sq (p.Tb B.1))) := by
    by_contra h
    have h3 := hV g hgF.1
    unfold gammaSup at h3
    rw [Real.iSup_of_not_bddAbove h] at h3
    exact hpos.ne h3
  have h4 := le_ciSup hbd ⟨A, hAF⟩
  have h5 : (⨆ B : {B : Field ℤ ℝ // FreeL2 p.b B}, 2 * l2inner g B.1 - (K.pair B.1 B.1 + l2sq (p.Tb B.1))) =
      (K.gamma p).pair g g := hV g hgF.1
  rw [h5] at h4
  simp only [hgA, mker_fin p hb K s A h0] at h4
  have h6 : C * l2sq g = C⁻¹ * S := by rw [hgS]; field_simp
  linarith [h4.trans (h2.trans h6.le)]

end YMFlow.M2.Proofs.CovOps
