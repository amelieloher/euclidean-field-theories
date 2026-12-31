module

public import SigmaModel.Proofs.Spin.Grouped.Derivative
public import SigmaModel.Proofs.Spin.Grouped.Weights

/-! Pulling a lifted test to the actual period (L3595). -/

public section

open scoped ENNReal RealInnerProductSpace

namespace SigmaModel.SpinGrouped

open Bg

noncomputable section

@[expose] def readMap {G : Type} [AddCommGroup G] {n : ℕ} {S : Finset Lattice}
    (T : Periods G) : (G → Amb n) →L[ℝ] (S → Amb n) :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (T.proj y.1)

theorem readMap_apply {G : Type} [AddCommGroup G] {n : ℕ} {S : Finset Lattice}
    (T : Periods G) (q : G → Amb n) (y : S) : readMap T q y = q (T.proj y.1) := rfl

theorem read_cOne {G : Type} [AddCommGroup G] [Fintype G] {n l : ℕ} {S : Finset Lattice}
    (T : Periods G) {F : (S → Amb n) → Tensor n l} (h : SpinCOne F) :
    SpinCOne (F ∘ readMap T) := by
  obtain ⟨U,hU,hF,hq⟩ := h
  refine ⟨(readMap T) ⁻¹' U, hU.preimage (readMap T).continuous,
    hF.comp (readMap T).contDiff.contDiffOn (fun _ h => h), ?_⟩
  intro q
  exact hq (spinRestrict T S q)

theorem read_derivative_bound {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n l : ℕ} {S : Finset Lattice} (T : Periods G) (o : Lattice)
    (F : (S → Amb n) → Tensor n l) (hF : SpinCOne F)
    (A R : ℝ) (hA : 0 ≤ A) (_hR : 1 ≤ R)
    (hRsum : (∑' y, weight (Periods.plane.dist o y)) ≤ R)
    (hRs : Summable (fun y => weight (Periods.plane.dist o y)))
    (h : ∀ q : Config S n, ∀ y : S,
      spinSiteDeriv F q y ≤ ENNReal.ofReal (A * spinDecay (euclNorm (y.1 - o)))) :
    ∀ q : Config G n, ∀ y : G, ∀ v : Amb n, ‖v‖ ≤ 1 → inner ℝ (q y : Amb n) v = 0 →
      ‖fderiv ℝ (F ∘ readMap T) (ambientConfig q) (Pi.single y v)‖ ≤
        (A * R) * weight (T.dist y (T.proj o)) := by
  intro q y v hv ht
  let q' := spinRestrict T S q
  have hD := cOne_diff hF q'
  have he : readMap T (ambientConfig q) = ambientConfig q' := rfl
  rw [fderiv_comp _ (he.symm ▸ hD) (readMap T).differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, he]
  have hvec : readMap T (Pi.single y v) =
      ∑ z : S, Pi.single z (if T.proj z.1 = y then v else 0) := by
    ext z
    simp [readMap_apply, Pi.single_apply, Finset.sum_apply]
  rw [hvec, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z : S, (A * weight (T.dist y (T.proj o))) *
        weight (Periods.plane.dist o z.1) := by
      apply Finset.sum_le_sum
      intro z hz
      by_cases hzy : T.proj z.1 = y
      · rw [ite_eq_left hzy]
        have ht' : inner ℝ (q' z : Amb n) v = 0 := by
          change inner ℝ (q (T.proj z.1) : Amb n) v = 0
          rwa [hzy]
        have hh := (site_value_le F q' z v hv ht').trans
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h q' z))
        have hnon : 0 ≤ A * spinDecay (euclNorm (z.1 - o)) := by
          rw [decay_eq (ObsTorus.euclNorm_nonneg _)]
          exact mul_nonneg hA (mul_nonneg (weight_nonneg (ObsTorus.euclNorm_nonneg _))
            (weight_nonneg (ObsTorus.euclNorm_nonneg _)))
        rw [ENNReal.toReal_ofReal hnon, decay_eq (ObsTorus.euclNorm_nonneg _)] at hh
        have hd : T.dist y (T.proj o) ≤ euclNorm (z.1 - o) := by
          rw [Tools.dist_symm, ← hzy]
          exact ObsTorus.dist_le T (by rw [map_sub])
        have hw := weight_anti (Tools.dist_nonneg T y (T.proj o)) hd
        rw [DriftHighPrediction.plane_dist]
        refine hh.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw
          (weight_nonneg (ObsTorus.euclNorm_nonneg _))) hA
      · rw [ite_eq_right hzy]
        simp only [Pi.single_zero, map_zero, norm_zero]
        exact mul_nonneg (mul_nonneg hA (weight_nonneg (Tools.dist_nonneg T _ _)))
          (weight_nonneg (Tools.dist_nonneg _ _ _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hsum : ∑ z : S, weight (Periods.plane.dist o z.1) ≤ R := by
        change ∑ z ∈ S.attach, weight (Periods.plane.dist o z.1) ≤ R
        rw [Finset.sum_attach S (fun z => weight (Periods.plane.dist o z))]
        exact (hRs.sum_le_tsum S (fun y _ => weight_nonneg (Tools.dist_nonneg _ _ _))).trans hRsum
      calc
        _ ≤ A * weight (T.dist y (T.proj o)) * R :=
          mul_le_mul_of_nonneg_left hsum
            (mul_nonneg hA (weight_nonneg (Tools.dist_nonneg T _ _)))
        _ = _ := by ring

end

end SigmaModel.SpinGrouped

