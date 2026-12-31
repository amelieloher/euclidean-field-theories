module

public import SigmaModel.Proofs.Entropy.Weak.WeakTransport
public import SigmaModel.Proofs.Entropy.Weak.MeanSelection
public import SigmaModel.Proofs.Entropy.Weak.Compactness
public import SigmaModel.Proofs.Entropy.Moments.WeakMoments
public import SigmaModel.Proofs.Entropy.Moments.Determinate
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# EntropyMeanTransport
Finite moment tests by compactness and the mean over anchors,
P2:L5293–5297 and P2:L5424.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SigmaModel
namespace EntropyWeak

private theorem uniform_test : EntropyMomentTransport.Stmt := by
  classical
  intro D _ M c C hc p hp ε hε
  by_contra! h
  have hex (j : ℕ) : ∃ μ ν : ProbabilityMeasure (EuclideanSpace ℝ D),
      (∀ k : ℕ, Integrable (fun x => ‖x‖ ^ k) μ.toMeasure ∧
        Integrable (fun x => ‖x‖ ^ k) ν.toMeasure ∧
        (∫ x, ‖x‖ ^ k ∂μ.toMeasure) + (∫ x, ‖x‖ ^ k ∂ν.toMeasure) ≤ M k) ∧
      (∀ i : D, Integrable (fun x => Real.exp (c * |x i|)) ν.toMeasure ∧
        (∫ x, Real.exp (c * |x i|) ∂ν.toMeasure) ≤ C) ∧
      (∀ a : D → ℕ, (∑ i, a i) ≤ j →
        |(∫ x, ∏ i, x i ^ a i ∂μ.toMeasure) -
          (∫ x, ∏ i, x i ^ a i ∂ν.toMeasure)| ≤ ((j : ℝ) + 1)⁻¹) ∧
      (∀ π : Measure (EuclideanSpace ℝ D × EuclideanSpace ℝ D),
        Bg.IsCoupling μ.toMeasure ν.toMeasure π →
        ε < ∫⁻ z, edist z.1 z.2 ^ p ∂π) := by
    obtain ⟨μ, ν, hm, hn, hM, hC, ha, hπ⟩ := h j ((j : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨⟨μ, hm⟩, ⟨ν, hn⟩, hM, hC, ha, hπ⟩
  choose μ ν hM hC ha hπ using hex
  have hMB (j : ℕ) :
      (∫⁻ x, ‖x‖ₑ ∂(μ j).toMeasure) + ∫⁻ x, ‖x‖ₑ ∂(ν j).toMeasure ≤
        ENNReal.ofReal (M 1) := by
    simpa using enorm_moments_le _ _ 1 _ (hM j 1).1 (hM j 1).2.1 (hM j 1).2.2
  have hμ := tight_of_moment_bound μ _ ENNReal.ofReal_ne_top
    (fun j => le_self_add.trans (hMB j))
  have hν := tight_of_moment_bound ν _ ENNReal.ofReal_ne_top
    (fun j => le_add_self.trans (hMB j))
  obtain ⟨ξ, _, φ, hφ, hlim⟩ := (hμ.prod hν).tendsto_subseq
    (x := fun j => (μ j, ν j)) (fun j => ⟨subset_closure ⟨j, rfl⟩,
      subset_closure ⟨j, rfl⟩⟩)
  have h₁ : Tendsto (μ ∘ φ) atTop (𝓝 ξ.1) := continuous_fst.continuousAt.tendsto.comp hlim
  have h₂ : Tendsto (ν ∘ φ) atTop (𝓝 ξ.2) := continuous_snd.continuousAt.tendsto.comp hlim
  have hMm (k : ℕ) (j : ℕ) :
      (∫ x, ‖x‖ ^ k ∂(μ j).toMeasure) ≤ M k :=
    le_trans (le_add_of_nonneg_right (integral_nonneg fun x => pow_nonneg (norm_nonneg x) k))
      (hM j k).2.2
  have hMn (k : ℕ) (j : ℕ) :
      (∫ x, ‖x‖ ^ k ∂(ν j).toMeasure) ≤ M k :=
    le_trans (le_add_of_nonneg_left (integral_nonneg fun x => pow_nonneg (norm_nonneg x) k))
      (hM j k).2.2
  obtain ⟨hξ₁mom, hξ₁mon, _⟩ := EntropyWeakMoments.proof D (μ ∘ φ) ξ.1 h₁
    (fun k => ⟨M k, fun j => ⟨(hM (φ j) k).1, hMm k (φ j)⟩⟩)
  obtain ⟨hξ₂mom, hξ₂mon, hξ₂exp⟩ := EntropyWeakMoments.proof D (ν ∘ φ) ξ.2 h₂
    (fun k => ⟨M k, fun j => ⟨(hM (φ j) k).2.1, hMn k (φ j)⟩⟩)
  have heq (a : D → ℕ) :
      (∫ x, ∏ i, x i ^ a i ∂ξ.1.toMeasure) = ∫ x, ∏ i, x i ^ a i ∂ξ.2.toMeasure := by
    have ht : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have ht' := ht.comp hφ.tendsto_atTop
    have hz : Tendsto (fun j => |(∫ x, ∏ i, x i ^ a i ∂(μ (φ j)).toMeasure) -
      (∫ x, ∏ i, x i ^ a i ∂(ν (φ j)).toMeasure)|) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      · exact Eventually.of_forall fun _ => abs_nonneg _
      · filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (∑ i, a i))]
          with j hj
        exact ha (φ j) a hj
    have hdiff := ((hξ₁mon a).sub (hξ₂mon a)).abs
    exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique hdiff hz))
  have he : ξ.1 = ξ.2 := ProbabilityMeasure.toMeasure_injective
    (EntropyMomentDeterminate.proof D _ _ (fun k => ⟨hξ₁mom k, hξ₂mom k⟩)
      (fun i => ⟨c, hc, (hξ₂exp i c C hc (fun j => hC (φ j) i)).1⟩) heq)
  rw [← he] at h₂
  obtain ⟨N, hN⟩ := EntropyWeakTransport.proof D (μ ∘ φ) (ν ∘ φ) ξ.1 h₁ h₂
    (fun k => ⟨M k, fun j => hM (φ j) k⟩) p hp ε hε
  obtain ⟨π, hπ', hcost⟩ := hN N le_rfl
  exact (not_lt_of_ge hcost) (hπ (φ N) π hπ')

private theorem uniform_coordinate_exp {D : Type*} [Fintype D]
    (N : ℕ → ℕ) (ν : (j : ℕ) → Fin (N j) → Measure (EuclideanSpace ℝ D))
    (h : ∀ i : D, ∃ c C : ℝ, 0 < c ∧ ∀ j a,
      Integrable (fun x => Real.exp (c * |x i|)) (ν j a) ∧
      (∫ x, Real.exp (c * |x i|) ∂ν j a) ≤ C) :
    ∃ c C : ℝ, 0 < c ∧ ∀ j a i,
      Integrable (fun x => Real.exp (c * |x i|)) (ν j a) ∧
      (∫ x, Real.exp (c * |x i|) ∂ν j a) ≤ C := by
  classical
  choose c C hc hC using h
  let c' : Option D → ℝ := fun d => d.elim 1 c
  let C' : Option D → ℝ := fun d => d.elim 1 C
  obtain ⟨d, hd⟩ := Finite.exists_min c'
  obtain ⟨b, hb⟩ := Finite.exists_max C'
  have hd0 : 0 < c' d := by cases d <;> simp [c', hc]
  refine ⟨c' d, C' b, hd0, fun j a i => ?_⟩
  have hle (x : EuclideanSpace ℝ D) :
      Real.exp (c' d * |x i|) ≤ Real.exp (c i * |x i|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hd (some i)) (abs_nonneg _))
  have hm : Continuous (fun x : EuclideanSpace ℝ D => Real.exp (c' d * |x i|)) :=
    Real.continuous_exp.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i).abs)
  have hi : Integrable (fun x => Real.exp (c' d * |x i|)) (ν j a) :=
    (hC i j a).1.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hle x)
  exact ⟨hi, (integral_mono hi (hC i j a).1 hle).trans
    ((hC i j a).2.trans (hb (some i)))⟩

private theorem mean_transport.{u} (hTest : EntropyMomentTransport.Stmt.{u}) :
    EntropyMeanTransport.Stmt.{u} := by
  classical
  intro D _ N hN μ ν _ _ hM hExp hMom p hp ε hε
  choose M hM using hM
  obtain ⟨c, C, hc, hC⟩ := uniform_coordinate_exp N ν hExp
  obtain ⟨K, δ, hδ, hTest⟩ := hTest D M c C hc p hp (ε / 2)
    (ENNReal.div_pos hε.ne' (by norm_num))
  let d (a : D → ℕ) (j : ℕ) (i : Fin (N j)) : ℝ :=
    |(∫ x, ∏ l, x l ^ a l ∂μ j i) - (∫ x, ∏ l, x l ^ a l ∂ν j i)|
  let score (j : ℕ) (i : Fin (N j)) : ℝ :=
    ∑ b : D → Fin (K + 1), d (fun l => (b l : ℕ)) j i
  have hscore (j : ℕ) (i : Fin (N j)) : 0 ≤ score j i :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hlim : Tendsto (fun j => (∑ i, score j i) / (N j : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (D → Fin (K + 1)))
      (fun b _ => hMom (fun l : D => (b l).val))
    have hsum (j : ℕ) :
        (∑ i, score j i) / (N j : ℝ) =
        ∑ b : D → Fin (K + 1), (∑ i, d (fun l => (b l : ℕ)) j i) / (N j : ℝ) := by
      unfold score
      rw [Finset.sum_comm, Finset.sum_div]
    change Tendsto (fun j => ∑ b : D → Fin (K + 1),
      (∑ i, d (fun l => (b l : ℕ)) j i) / (N j : ℝ)) atTop
      (𝓝 (∑ _b : D → Fin (K + 1), (0 : ℝ))) at h
    simpa only [← hsum, Finset.sum_const_zero] using h
  have htestScore (j : ℕ) (i : Fin (N j)) (hs : score j i ≤ δ) :
      ∀ a : D → ℕ, (∑ l, a l) ≤ K → d a j i ≤ δ := by
    intro a ha
    have ha' (l : D) : a l ≤ K :=
      (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans ha
    let b : D → Fin (K + 1) := fun l => ⟨a l, Nat.lt_succ_of_le (ha' l)⟩
    have he : (fun l => (b l : ℕ)) = a := rfl
    refine le_trans ?_ hs
    rw [← he]
    exact Finset.single_le_sum (f := fun b : D → Fin (K + 1) => d (fun l => (b l : ℕ)) j i)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  obtain ⟨k, hk⟩ := exists_nat_ge p
  let B : ℝ≥0∞ := 1 + 2 ^ k * ENNReal.ofReal (M k)
  have hBfin : B ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨by simp, ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) ENNReal.ofReal_ne_top⟩
  let L := B / ENNReal.ofReal δ
  have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  have hL : L ≠ ∞ := ENNReal.div_ne_top hBfin hδ'
  have hex (j : ℕ) (i : Fin (N j)) :
      ∃ π : Measure (EuclideanSpace ℝ D × EuclideanSpace ℝ D),
        Bg.IsCoupling (μ j i) (ν j i) π ∧
        (∫⁻ z, edist z.1 z.2 ^ p ∂π) ≤ ε / 2 + L * ENNReal.ofReal (score j i) := by
    by_cases hs : score j i ≤ δ
    · obtain ⟨π, hπ, hcost⟩ := hTest (μ j i) (ν j i)
        (fun k => hM k j i) (hC j i) (htestScore j i hs)
      exact ⟨π, hπ, hcost.trans le_self_add⟩
    · let π := (μ j i).prod (ν j i)
      have hπ : Bg.IsCoupling (μ j i) (ν j i) π := by
        simp [π, Bg.IsCoupling, Measure.map_fst_prod, Measure.map_snd_prod]
      have hcost : (∫⁻ z, edist z.1 z.2 ^ p ∂π) ≤ B :=
        coupling_cost_le _ _ π hπ (by linarith) hk
          (enorm_moments_le _ _ k _ (hM k j i).1 (hM k j i).2.1 (hM k j i).2.2)
      have hBL : B ≤ L * ENNReal.ofReal (score j i) := by
        calc
          B = L * ENNReal.ofReal δ :=
            (ENNReal.div_mul_cancel hδ' ENNReal.ofReal_ne_top).symm
          _ ≤ _ := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_of_not_ge hs))
      exact ⟨π, hπ, hcost.trans (hBL.trans le_add_self)⟩
  choose π hπ hcost using hex
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (eventually_mean_cost_le N hN score hscore hlim
      (fun j i => ∫⁻ z, edist z.1 z.2 ^ p ∂π j i) hε hL hcost)
  exact ⟨J, fun j hj => ⟨π j, hπ j, hJ j hj⟩⟩

end EntropyWeak

open EntropyWeak in
theorem EntropyMeanTransport.proof : EntropyMeanTransport.Stmt :=
  mean_transport uniform_test

end SigmaModel
