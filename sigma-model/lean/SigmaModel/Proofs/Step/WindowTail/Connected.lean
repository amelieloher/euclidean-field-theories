module

public import SigmaModel.Proofs.Step.FormalBounds.ConnectedMonomials
public import SigmaModel.Proofs.Tools.GramNorm.Gram

/-! LowWindowTailBound: connected Wick sums in the unweighted norm (L2050–L2056). -/

public section

namespace SigmaModel.WindowTail

open FormalBoundsEstimates StepEvaluation ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- A constant for a connected covariance of two polynomials of bounded degree. -/
noncomputable def connectedConstant (n D E : ℕ) (B : ℝ) : ℝ :=
  wickConstant n (D + E) B + wickConstant n D B * wickConstant n E B +
    B * wickDiffConstant n (D + E) B

theorem connectedConstant_nonneg (n D E : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ connectedConstant n D E B := by
  unfold connectedConstant
  exact add_nonneg (add_nonneg (wickConstant_nonneg _ _ hB)
    (mul_nonneg (wickConstant_nonneg _ _ hB) (wickConstant_nonneg _ _ hB)))
    (mul_nonneg hB (wickDiffConstant_nonneg _ _ hB))

private theorem anchor_zero (I : FormalInput G G') (Y : G') :
    anchorWeight I.grid I.fine I.coarse 0 Y = fun _ => 1 := by
  funext a
  cases a <;> simp [anchorWeight]

private theorem distance_budget (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) (Y Z : G') (m k : Monomial G G')
    {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) :
    Real.exp (-c * max 0 (I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
      (I.fine.blockBase I.grid I.coarse Z) - monomialRadius I Y m - monomialRadius I Z k)) ≤
    Real.exp (-(min q c / 2) * I.coarse.dist Y Z) *
      Real.exp (q * monomialRadius I Y m) * Real.exp (q * monomialRadius I Z k) := by
  let R := monomialRadius I Y m
  let S := monomialRadius I Z k
  let D := I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
    (I.fine.blockBase I.grid I.coarse Z)
  let ρ := min q c
  have hρ : 0 ≤ ρ := le_min hq hc
  have hR := monomialRadius_nonneg I Y m
  have hS := monomialRadius_nonneg I Z k
  have hd := coarse_dist_le_fine I hg hT Y Z
  have hcZ := dist_nonneg I.coarse Y Z
  have hmax : -c * max 0 (D - R - S) ≤ -ρ * (D - R - S) :=
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right q c)) (le_max_left 0 _)).trans
      (mul_le_mul_of_nonpos_left (le_max_right 0 _) (neg_nonpos.mpr hρ))
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -c * max 0 (D - R - S) ≤ -(ρ / 2) * I.coarse.dist Y Z + q * R + q * S
  have h1 := mul_le_mul_of_nonneg_right (min_le_left q c) hR
  have h2 := mul_le_mul_of_nonneg_right (min_le_left q c) hS
  have h3 := mul_le_mul_of_nonneg_left hd hρ
  have h4 := mul_nonneg hρ hcZ
  nlinarith only [hmax, h1, h2, h3, h4]

private theorem scaled_pair (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {q c B : ℝ}
    (hq : 0 ≤ q) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hC : KernelLe I.fine.dist c I.ops.cov B B) (Y Z : G')
    {D E : ℕ} {F H : Gram G G'} (hD : LetterDegree D F) (hE : LetterDegree E H)
    (m k : Monomial G G') :
    ((MvPowerSeries.coeff m F * MvPowerSeries.coeff k H) •
      monomialCov I.n I.ops.cov m k).NormLe (fun _ => 1)
      (connectedConstant I.n D E B * Real.exp (-(min q c / 2) * I.coarse.dist Y Z) *
        (coefficientMajorant (anchorWeight I.grid I.fine I.coarse q Y) F m *
          coefficientMajorant (anchorWeight I.grid I.fine I.coarse q Z) H k)) := by
  by_cases hm : MvPowerSeries.coeff m F = 0
  · simpa [hm, coefficientMajorant] using
      (normLe_zero (ω := fun _ : Leg G G' => 1) fun _ => zero_le_one)
  by_cases hk : MvPowerSeries.coeff k H = 0
  · simpa [hk, coefficientMajorant] using
      (normLe_zero (ω := fun _ : Leg G G' => 1) fun _ => zero_le_one)
  have hm' := le_of_not_gt (fun h => hm (hD m h))
  have hk' := le_of_not_gt (fun h => hk (hE k h))
  have hp := connected_monomial_bound I hc hB hC (a := 0) le_rfl D E Y Z hm' hk'
  simp only [monomialWeight_eq_exp, zero_mul, Real.exp_zero, mul_one] at hp
  rw [anchor_zero I Y] at hp
  apply normLe_mono (normLe_smul hp _)
  let K := connectedConstant I.n D E B
  let u := |MvPowerSeries.coeff m F|
  let v := |MvPowerSeries.coeff k H|
  have hK := connectedConstant_nonneg I.n D E hB
  rw [abs_mul]
  unfold coefficientMajorant
  simp only [monomialWeight_eq_exp]
  change u * v * (K * Real.exp _) ≤ K * Real.exp _ * (u * Real.exp _ * (v * Real.exp _))
  calc
    _ = (K * u * v) * Real.exp (-c * max 0
        (I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
          (I.fine.blockBase I.grid I.coarse Z) - monomialRadius I Y m - monomialRadius I Z k)) :=
      by ring
    _ ≤ (K * u * v) * (Real.exp (-(min q c / 2) * I.coarse.dist Y Z) *
        Real.exp (q * monomialRadius I Y m) * Real.exp (q * monomialRadius I Z k)) :=
      mul_le_mul_of_nonneg_left (distance_budget I hg hT Y Z m k hc hq)
        (mul_nonneg (mul_nonneg hK (abs_nonneg _)) (abs_nonneg _))
    _ = _ := by ring

omit [AddCommGroup G] [AddCommGroup G'] in
private theorem absolute_covariance {n D E : ℕ} {C : G → G → ℝ} {B U V : ℝ}
    {F H : Gram G G'} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (hF : F.NormLe (fun _ => 1) U) (hH : H.NormLe (fun _ => 1) V)
    (hD : LetterDegree D F) (hE : LetterDegree E H) :
    F.HasCov n C H := by
  have ho : ∀ _ : Leg G G', 1 ≤ (1 : ℝ) := fun _ => le_rfl
  exact ⟨(gramMean_bound ho hB hC n D hF hD).1,
    (gramMean_bound ho hB hC n E hH hE).1,
    (gramMean_bound ho hB hC n (D + E) (normLe_mul hF hH) (hD.mul hE)).1⟩

private theorem pair_sum_bound (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {q c B : ℝ}
    (hq : 0 ≤ q) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hC : KernelLe I.fine.dist c I.ops.cov B B) (Y Z : G')
    {D E : ℕ} {F H : Gram G G'} {U V : ℝ}
    (hF : F.NormLe (anchorWeight I.grid I.fine I.coarse q Y) U)
    (hH : H.NormLe (anchorWeight I.grid I.fine I.coarse q Z) V)
    (hD : LetterDegree D F) (hE : LetterDegree E H) :
    (gramSum fun p : Monomial G G' × Monomial G G' =>
        (MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 H) •
          monomialCov I.n I.ops.cov p.1 p.2).NormLe (fun _ => 1)
      (connectedConstant I.n D E B * U * V *
        Real.exp (-(min q c / 2) * I.coarse.dist Y Z)) := by
  let ωY := anchorWeight I.grid I.fine I.coarse q Y
  let ωZ := anchorWeight I.grid I.fine I.coarse q Z
  have hωY := anchorWeight_one_le I.grid I.fine I.coarse hq Y
  have hωZ := anchorWeight_one_le I.grid I.fine I.coarse hq Z
  obtain ⟨hs, hb⟩ := coefficientMajorant_bound hωY hF
  obtain ⟨ht, he⟩ := coefficientMajorant_bound hωZ hH
  have hprod := hs.mul_of_nonneg ht (coefficientMajorant_nonneg hωY F)
    (coefficientMajorant_nonneg hωZ H)
  let L := connectedConstant I.n D E B * Real.exp (-(min q c / 2) * I.coarse.dist Y Z)
  have hL : 0 ≤ L := mul_nonneg (connectedConstant_nonneg _ _ _ hB) (Real.exp_nonneg _)
  let b (p : Monomial G G' × Monomial G G') :=
    L * (coefficientMajorant ωY F p.1 * coefficientMajorant ωZ H p.2)
  have hsum : Summable b := hprod.mul_left L
  have hp (p : Monomial G G' × Monomial G G') :
      ((MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 H) •
        monomialCov I.n I.ops.cov p.1 p.2).NormLe (fun _ => 1) (b p) :=
    scaled_pair I hg hT hq hc hB hC Y Z hD hE p.1 p.2
  have hnorm := normLe_gramSum (fun _ => le_rfl) hp hsum
  apply normLe_mono hnorm
  change (∑' p : Monomial G G' × Monomial G G',
    L * (coefficientMajorant ωY F p.1 * coefficientMajorant ωZ H p.2)) ≤ _
  rw [tsum_mul_left, hprod.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right]
  calc
    _ ≤ L * (U * V) := mul_le_mul_of_nonneg_left (mul_le_mul hb he
      (tsum_nonneg (coefficientMajorant_nonneg hωZ H)) (normLe_nonneg hF)) hL
    _ = connectedConstant I.n D E B * U * V *
        Real.exp (-(min q c / 2) * I.coarse.dist Y Z) := by dsimp [L]; ring

/-- The unweighted connected covariance estimate, summed over absolutely bounded monomials. -/
theorem connected_covariance (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {q c B : ℝ}
    (hq : 0 ≤ q) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hC : KernelLe I.fine.dist c I.ops.cov B B) (Y Z : G')
    {D E : ℕ} {F H : Gram G G'} {U V : ℝ}
    (hF : F.NormLe (anchorWeight I.grid I.fine I.coarse q Y) U)
    (hH : H.NormLe (anchorWeight I.grid I.fine I.coarse q Z) V)
    (hD : LetterDegree D F) (hE : LetterDegree E H) :
    F.HasCov I.n I.ops.cov H ∧
    (gramCov I.n I.ops.cov F H).NormLe (fun _ => 1)
      (connectedConstant I.n D E B * U * V *
        Real.exp (-(min q c / 2) * I.coarse.dist Y Z)) := by
  have hF' : F.NormLe (fun _ => 1) U := Tools.normLe_weight_mono hF
    (fun _ => zero_le_one) (anchorWeight_one_le I.grid I.fine I.coarse hq Y)
  have hH' : H.NormLe (fun _ => 1) V := Tools.normLe_weight_mono hH
    (fun _ => zero_le_one) (anchorWeight_one_le I.grid I.fine I.coarse hq Z)
  have hcov : ∀ x y, |I.ops.cov x y| ≤ B := covariance_uniform_bound I.fine hc hC
  refine ⟨absolute_covariance hB hcov hF' hH' hD hE, ?_⟩
  have heq : gramCov I.n I.ops.cov F H = gramSum (fun p : Monomial G G' × Monomial G G' =>
      (MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 H) •
        monomialCov I.n I.ops.cov p.1 p.2) :=
    gramCov_monomial_sum (fun _ => le_rfl) hB hcov I.n D E hF' hH' hD hE
  rw [heq]
  exact pair_sum_bound I hg hT hq hc hB hC Y Z hF hH hD hE

end SigmaModel.WindowTail
