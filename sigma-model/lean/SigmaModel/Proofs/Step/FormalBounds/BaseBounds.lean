module

public import SigmaModel.Proofs.Step.FormalBounds.ConnectedGram
public import SigmaModel.Proofs.Step.FormalBounds.ExponentNorm

/-!
# The absolute and connected parts of `FormalBoundsParts` (L1943, L1962–L1963)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy
open StepEvaluation

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem term_degree (I : FormalInput G G') (j : ℕ) (Y : G') :
    LetterDegree 3000 (I.term j Y) :=
  exponent_degree I Y (j + 2)

private theorem term_norm (I : FormalInput G G') {a K : ℝ}
    (h : ∀ Y, TruncatedNormLe (I.exponentAt Y) (anchorWeight I.grid I.fine I.coarse a Y) K)
    (Y : G') (j : ℕ) (hj : j ≤ 5) :
    (I.term j Y).NormLe (anchorWeight I.grid I.fine I.coarse a Y) K :=
  h Y (j + 2) (by omega)

private theorem term_norm_small_rate (I : FormalInput G G') {a q K : ℝ}
    (ha : 0 ≤ a) (haq : a ≤ q)
    (h : ∀ Y, TruncatedNormLe (I.exponentAt Y) (anchorWeight I.grid I.fine I.coarse q Y) K)
    (Y : G') (j : ℕ) (hj : j ≤ 5) :
    (I.term j Y).NormLe (anchorWeight I.grid I.fine I.coarse a Y) K := by
  have hh := normLe_change_weight
    (fun l => zero_le_one.trans (anchorWeight_one_le I.grid I.fine I.coarse ha Y l))
    (zero_le_one : (0 : ℝ) ≤ 1) (term_norm I h Y j hj)
    (fun m _ => by
      rw [one_mul, monomialWeight_eq_exp, monomialWeight_eq_exp]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haq (monomialRadius_nonneg I Y m)))
  simpa only [one_mul] using hh

private noncomputable def pairMajorant (I : FormalInput G G') (B K ρ : ℝ) (Y Z : G') : ℝ :=
  connectedConstant I.n 3000 3000 B * K * K *
    Real.exp (-(ρ / 2) * I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
      (I.fine.blockBase I.grid I.coarse Z))

private noncomputable def pairSumBound (n : ℕ) (B K ρ : ℝ) : ℝ :=
  connectedConstant n 3000 3000 B * K * K * DriftHighPrediction.latticeExpSum (ρ / 4)

private theorem pairMajorant_nonneg (I : FormalInput G G') {B K ρ : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (Y Z : G') : 0 ≤ pairMajorant I B K ρ Y Z :=
  mul_nonneg (mul_nonneg (mul_nonneg (connectedConstant_nonneg _ _ _ hB) hK) hK)
    (Real.exp_nonneg _)

private theorem pairSumBound_nonneg (n : ℕ) {B K ρ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    0 ≤ pairSumBound n B K ρ :=
  mul_nonneg (mul_nonneg (mul_nonneg (connectedConstant_nonneg _ _ _ hB) hK) hK)
    (tsum_nonneg fun _ => Real.exp_nonneg _)

private theorem pairMajorant_sum (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {a B K ρ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (_ha : 0 ≤ a) (ha' : a ≤ ρ / 4) (Y : G') :
    Summable (fun Z => Real.exp (a * I.coarse.dist Y Z) * pairMajorant I B K ρ Y Z) ∧
      (∑' Z, Real.exp (a * I.coarse.dist Y Z) * pairMajorant I B K ρ Y Z) ≤
        pairSumBound I.n B K ρ := by
  let C := connectedConstant I.n 3000 3000 B * K * K
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (connectedConstant_nonneg _ _ _ hB) hK) hK
  obtain ⟨hs, hb⟩ := DriftHighPrediction.dist_exp_mass I.coarse (by positivity : 0 < ρ / 4) Y
  have hle (Z : G') : Real.exp (a * I.coarse.dist Y Z) * pairMajorant I B K ρ Y Z ≤
      C * Real.exp (-(ρ / 4) * I.coarse.dist Y Z) := by
    dsimp [pairMajorant]
    calc
      _ = C * Real.exp (a * I.coarse.dist Y Z - ρ / 2 *
          I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
            (I.fine.blockBase I.grid I.coarse Z)) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        dsimp [C]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
        have h := coarse_dist_le_fine I hg hT Y Z
        nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ ρ / 2 by positivity),
          mul_le_mul_of_nonneg_right ha' (dist_nonneg I.coarse Y Z)]
  have hs' := (hs.mul_left C).of_nonneg_of_le
    (fun Z => mul_nonneg (Real.exp_nonneg _) (pairMajorant_nonneg I hB hK Y Z)) hle
  refine ⟨hs', (hs'.tsum_le_tsum hle (hs.mul_left C)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb hC

private theorem pairMajorant_unweighted_sum (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {a B K ρ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (ha : 0 ≤ a) (ha' : a ≤ ρ / 4) (Y : G') :
    Summable (pairMajorant I B K ρ Y) ∧ (∑' Z, pairMajorant I B K ρ Y Z) ≤
      pairSumBound I.n B K ρ := by
  obtain ⟨hs, hb⟩ := pairMajorant_sum I hg hT hB hK hρ ha ha' Y
  have hle (Z : G') : pairMajorant I B K ρ Y Z ≤
      Real.exp (a * I.coarse.dist Y Z) * pairMajorant I B K ρ Y Z :=
    le_mul_of_one_le_left (pairMajorant_nonneg I hB hK Y Z)
      (Real.one_le_exp (mul_nonneg ha (dist_nonneg I.coarse Y Z)))
  have hs' := hs.of_nonneg_of_le (pairMajorant_nonneg I hB hK Y) hle
  exact ⟨hs', (hs'.tsum_le_tsum hle hs).trans hb⟩

private theorem pair_norm (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {a q c B K ρ : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hC : KernelLe I.fine.dist c I.ops.cov B B) (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hρc : ρ ≤ c) (haq : a + ρ ≤ q) (hdec : 2 * 3000 * a ≤ ρ / 2)
    (h : ∀ Y, TruncatedNormLe (I.exponentAt Y) (anchorWeight I.grid I.fine I.coarse q Y) K)
    (Y Z : G') (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) :
    (I.term i Y).HasCov I.n I.ops.cov (I.term j Z) ∧
      (gramCov I.n I.ops.cov (I.term i Y) (I.term j Z)).NormLe
        (anchorWeight I.grid I.fine I.coarse a Y) (pairMajorant I B K ρ Y Z) := by
  exact connected_gramCov_bound I hg hT hc hB hC ha hρ hρc haq hdec Y Z
    (term_norm I h Y i hi) (term_norm I h Z j hj) (term_degree I i Y) (term_degree I j Z)

private theorem origin_pair_bounds (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {a B K ρ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (ha : 0 ≤ a) (ha' : a ≤ ρ / 4)
    (hm : ∀ Y i, i ≤ 5 → (I.term i Y).HasMean I.n I.ops.cov)
    (hp : ∀ Y Z i j, i ≤ 5 → j ≤ 5 →
      (I.term i Y).HasCov I.n I.ops.cov (I.term j Z) ∧
        (gramCov I.n I.ops.cov (I.term i Y) (I.term j Z)).NormLe
          (anchorWeight I.grid I.fine I.coarse a Y) (pairMajorant I B K ρ Y Z)) :
    FormalConnectedBounds I (anchorWeight I.grid I.fine I.coarse a) a
      (pairSumBound I.n B K ρ) := by
  refine ⟨?_, ?_⟩
  · intro Y
    refine ⟨hm Y, fun i hi j hj => ?_⟩
    refine ⟨fun Z => (hp Y Z i j hi hj).1, ?_⟩
    exact summable_family (anchorWeight_one_le I.grid I.fine I.coarse ha Y)
      (fun Z => (hp Y Z i j hi hj).2)
      (pairMajorant_unweighted_sum I hg hT hB hK hρ ha ha' Y).1
  · intro Y i hi j hj
    obtain ⟨hs, hb⟩ := pairMajorant_sum I hg hT hB hK hρ ha ha' Y
    refine ⟨pairMajorant I B K ρ Y, fun Z => (hp Y Z i j hi hj).2, hs, ?_⟩
    intro S
    exact (hs.sum_le_tsum S (fun Z _ =>
      mul_nonneg (Real.exp_nonneg _) (pairMajorant_nonneg I hB hK Y Z))).trans hb

private theorem pair_sum_norm (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {a B K ρ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (ha : 0 ≤ a) (ha' : a ≤ ρ / 4) (Y : G') {i j : ℕ}
    (hp : ∀ Z, (gramCov I.n I.ops.cov (I.term i Y) (I.term j Z)).NormLe
      (anchorWeight I.grid I.fine I.coarse a Y) (pairMajorant I B K ρ Y Z)) :
    (gramSum fun Z => gramCov I.n I.ops.cov (I.term i Y) (I.term j Z)).NormLe
      (anchorWeight I.grid I.fine I.coarse a Y) (pairSumBound I.n B K ρ) := by
  obtain ⟨hs, hb⟩ := pairMajorant_unweighted_sum I hg hT hB hK hρ ha ha' Y
  exact normLe_mono (normLe_gramSum (anchorWeight_one_le I.grid I.fine I.coarse ha Y) hp hs) hb

private theorem low_pair_sum_norm (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {a B K ρ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (ha : 0 ≤ a) (ha' : a ≤ ρ / 4) (Y : G') (m : ℕ) (hm : m ≤ 5)
    (hp : ∀ Z i j, i ≤ 5 → j ≤ 5 →
      (gramCov I.n I.ops.cov (I.term i Y) (I.term j Z)).NormLe
        (anchorWeight I.grid I.fine I.coarse a Y) (pairMajorant I B K ρ Y Z)) :
    (gramSum fun Z => ∑ p ∈ Finset.antidiagonal m,
      gramCov I.n I.ops.cov (I.term p.1 Y) (I.term p.2 Z)).NormLe
      (anchorWeight I.grid I.fine I.coarse a Y) (6 * pairSumBound I.n B K ρ) := by
  have ht (Z : G') :
      (∑ p ∈ Finset.antidiagonal m,
        gramCov I.n I.ops.cov (I.term p.1 Y) (I.term p.2 Z)).NormLe
        (anchorWeight I.grid I.fine I.coarse a Y) (6 * pairMajorant I B K ρ Y Z) := by
    apply normLe_mono (normLe_sum (b := fun _ => pairMajorant I B K ρ Y Z)
      (fun l => zero_le_one.trans (anchorWeight_one_le I.grid I.fine I.coarse ha Y l)) _
      (fun p hp' => ?_))
    · rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hm)
        (pairMajorant_nonneg I hB hK Y Z)
    · have h := Finset.mem_antidiagonal.mp hp'
      exact hp Z p.1 p.2 (by omega) (by omega)
  obtain ⟨hs, hb⟩ := pairMajorant_unweighted_sum I hg hT hB hK hρ ha ha' Y
  apply normLe_mono (normLe_gramSum (anchorWeight_one_le I.grid I.fine I.coarse ha Y)
    ht (hs.mul_left 6))
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

private theorem origin_moment_bounds (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {a B K ρ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (ha : 0 ≤ a) (ha' : a ≤ ρ / 4) (Y : G')
    (hm : ∀ i, i ≤ 5 → (I.avgNoise (I.term i Y)).NormLe
        (anchorWeight I.grid I.fine I.coarse a Y) (wickConstant I.n 3000 B * K))
    (hp : ∀ Z i j, i ≤ 5 → j ≤ 5 →
      (gramCov I.n I.ops.cov (I.term i Y) (I.term j Z)).NormLe
        (anchorWeight I.grid I.fine I.coarse a Y) (pairMajorant I B K ρ Y Z)) :
    (∀ i ≤ 5, (I.lowCoef i Y).NormLe (anchorWeight I.grid I.fine I.coarse a Y)
      (wickConstant I.n 3000 B * K + 3 * pairSumBound I.n B K ρ)) ∧
    (I.second Y).NormLe (anchorWeight I.grid I.fine I.coarse a Y)
      (wickConstant I.n 3000 B * K + 3 * pairSumBound I.n B K ρ) ∧
    (I.fourth Y).NormLe (anchorWeight I.grid I.fine I.coarse a Y)
      (wickConstant I.n 3000 B * K + 3 * pairSumBound I.n B K ρ) := by
  have hpair := pairSumBound_nonneg I.n hB hK (ρ := ρ)
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · unfold FormalInput.lowCoef
    apply normLe_mono (normLe_sub (normLe_neg (hm i hi))
      (normLe_smul (low_pair_sum_norm I hg hT hB hK hρ ha ha' Y i hi hp) (1 / 2)))
    norm_num
    linarith
  · exact normLe_mono (normLe_neg (hm 2 (by decide))) (le_add_of_nonneg_right (by positivity))
  · unfold FormalInput.fourth
    apply normLe_mono (normLe_sub (normLe_neg (hm 4 (by decide)))
      (normLe_smul (pair_sum_norm I hg hT hB hK hρ ha ha' Y
        (fun Z => hp Z 2 2 (by decide) (by decide))) (1 / 2)))
    norm_num
    linarith

variable {p : BoundParams}

/-- The origin norms and connected sums share one rate and one uniform bound. -/
theorem uniform_base_bounds (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B)
    (hσ : ∀ k, 0 < p.σ k) : ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ d : BoundData p,
      FormalOriginBounds d.I (anchorWeight d.I.grid d.I.fine d.I.coarse a) K ∧
        FormalConnectedBounds d.I (anchorWeight d.I.grid d.I.fine d.I.coarse a) a K := by
  obtain ⟨N, q₁, hN, hq₁, hEx⟩ := uniform_exponent hc hl hB hσ
  obtain ⟨M, q₂, hM, hq₂, hEn⟩ := uniform_energy hc hl hB
  let q := min q₁ q₂
  have hq : 0 < q := lt_min hq₁ hq₂
  let ρ := min p.c (q / 2)
  have hρ : 0 < ρ := lt_min hc (by positivity)
  have hρc : ρ ≤ p.c := min_le_left _ _
  have hρq : ρ ≤ q / 2 := min_le_right _ _
  let a := ρ / (4 * (3000 + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a ≤ ρ / 4 := by dsimp [a]; linarith
  have haq : a + ρ ≤ q := by linarith
  have haq' : a ≤ q := by linarith
  have hdec : 2 * 3000 * a ≤ ρ / 2 := by dsimp [a]; linarith
  let L := wickConstant p.n 3000 p.B * N + 3 * pairSumBound p.n p.B N ρ
  have hL : 0 ≤ L := add_nonneg (mul_nonneg (wickConstant_nonneg _ _ hB) hN)
    (mul_nonneg (by norm_num) (pairSumBound_nonneg _ hB hN))
  let K := N + M + L + pairSumBound p.n p.B N ρ + 1
  have hPair := pairSumBound_nonneg p.n hB hN (ρ := ρ)
  have hK : 0 < K := add_pos_of_nonneg_of_pos
    (add_nonneg (add_nonneg (add_nonneg hN hM) hL) hPair) zero_lt_one
  refine ⟨a, K, ha, hK, fun d => ?_⟩
  have hE : ∀ Y, TruncatedNormLe (d.I.exponentAt Y)
      (anchorWeight d.I.grid d.I.fine d.I.coarse q Y) N :=
    hEx d q hq.le (min_le_left _ _)
  have hE' := hEx d a ha.le (haq'.trans (min_le_left q₁ q₂))
  have hU := hEn d a ha.le (haq'.trans (min_le_right q₁ q₂))
  have hmean (Y : d.X') (i : ℕ) (hi : i ≤ 5) :=
    gramMean_bound (anchorWeight_one_le d.I.grid d.I.fine d.I.coarse ha.le Y) hB
      (covariance_uniform_bound d.I.fine hc.le d.small.cov) d.I.n 3000
      (term_norm_small_rate d.I ha.le haq' hE Y i hi) (term_degree d.I i Y)
  have hpair (Y Z : d.X') (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) :=
    pair_norm d.I d.lawful d.coarse hc.le hB d.small.cov ha.le hρ.le hρc haq hdec hE Y Z i j hi hj
  have hConnected := origin_pair_bounds d.I d.lawful d.coarse hB hN hρ ha.le ha'
    (fun Y i hi => (hmean Y i hi).1) hpair
  have hOrigin (Y : d.X') := origin_moment_bounds d.I d.lawful d.coarse hB hN hρ ha.le ha' Y
    (fun i hi => (hmean Y i hi).2) (fun Z i j hi hj => (hpair Y Z i j hi hj).2)
  have hNK : N ≤ K := by dsimp only [K]; linarith
  have hMK : M ≤ K := by dsimp only [K]; linarith
  have hLK : L ≤ K := by dsimp only [K]; linarith
  have hPK : pairSumBound d.I.n p.B N ρ ≤ K := by rw [d.n_eq]; dsimp only [K]; linarith
  refine ⟨fun Y => ?_, ?_⟩
  · obtain ⟨hLow, hSecond, hFourth⟩ := hOrigin Y
    refine ⟨fun j hj => normLe_mono (hE' Y j hj) hNK, ?_, ?_, ?_,
      fun j hj => normLe_mono (hU Y j (hj.trans (by decide))) hMK⟩
    · exact fun i hi => normLe_mono (hLow i hi) (by rwa [d.n_eq])
    · exact normLe_mono hSecond (by rwa [d.n_eq])
    · exact normLe_mono hFourth (by rwa [d.n_eq])
  · obtain ⟨hs, hC⟩ := hConnected
    refine ⟨hs, fun Y i hi j hj => ?_⟩
    obtain ⟨f, hf, hf', hf''⟩ := hC Y i hi j hj
    exact ⟨f, hf, hf', fun S => (hf'' S).trans hPK⟩

end SigmaModel.FormalBoundsEstimates
