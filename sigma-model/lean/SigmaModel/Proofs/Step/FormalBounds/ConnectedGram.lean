module

public import SigmaModel.Proofs.Step.FormalBounds.ConnectedMonomials

/-!
# Summed connected Wick bounds (L1960, L1962–L1963, L2050–L2056)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy
open StepEvaluation

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

omit [AddCommGroup G] [AddCommGroup G'] in
/-- A norm can be transferred to new weights using a bound on supported monomials. -/
theorem normLe_change_weight {ω η : Leg G G' → ℝ} {F : Gram G G'} {N t : ℝ}
    (hη : ∀ l, 0 ≤ η l) (ht : 0 ≤ t) (hF : F.NormLe ω N)
    (hle : ∀ m, MvPowerSeries.coeff m F ≠ 0 →
      monomialWeight η m ≤ t * monomialWeight ω m) :
    F.NormLe η (t * N) := by
  refine ⟨hη, fun S => ?_⟩
  calc
    _ ≤ ∑ m ∈ S, t * (|MvPowerSeries.coeff m F| * monomialWeight ω m) := by
      apply Finset.sum_le_sum
      intro m _
      by_cases hm : MvPowerSeries.coeff m F = 0
      · simp [hm]
      · calc
          _ ≤ |MvPowerSeries.coeff m F| * (t * monomialWeight ω m) :=
            mul_le_mul_of_nonneg_left (hle m hm) (abs_nonneg _)
          _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hF.2 S) ht

private theorem normLe_rate_mono (I : FormalInput G G') {a q : ℝ}
    (ha : 0 ≤ a) (haq : a ≤ q) (Y : G') {F : Gram G G'} {N : ℝ}
    (h : F.NormLe (anchorWeight I.grid I.fine I.coarse q Y) N) :
    F.NormLe (anchorWeight I.grid I.fine I.coarse a Y) N := by
  have h' := normLe_change_weight
    (fun l => zero_le_one.trans (anchorWeight_one_le I.grid I.fine I.coarse ha Y l))
    (zero_le_one : (0 : ℝ) ≤ 1) h
    (fun m _ => by
      rw [one_mul, monomialWeight_eq_exp, monomialWeight_eq_exp]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haq (monomialRadius_nonneg I Y m)))
  simpa only [one_mul] using h'

private theorem normLe_move (I : FormalInput G G') {a q : ℝ}
    (hg : I.grid.IsLawful) (hT : I.fine.IsCoarse I.grid I.coarse)
    (ha : 0 ≤ a) (haq : a ≤ q) (Y Z : G') {F : Gram G G'} {N : ℝ} {D : ℕ}
    (h : F.NormLe (anchorWeight I.grid I.fine I.coarse q Z) N) (hd : LetterDegree D F) :
    F.NormLe (anchorWeight I.grid I.fine I.coarse a Y)
      (Real.exp (a * (2 * D) * I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
        (I.fine.blockBase I.grid I.coarse Z)) * N) := by
  apply normLe_change_weight
    (fun l => zero_le_one.trans (anchorWeight_one_le I.grid I.fine I.coarse ha Y l))
    (Real.exp_nonneg _) h
  intro m hm
  have hh : m.sum (fun _ k => k) ≤ D := by by_contra! hn; exact hm (hd m hn)
  have hshift := monomialRadius_shift I hg hT Y Z m hh
  rw [monomialWeight_eq_exp, monomialWeight_eq_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hshift ha,
    mul_le_mul_of_nonneg_right haq (monomialRadius_nonneg I Z m)]

private theorem connected_weight_product (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {a q c ρ : ℝ}
    (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hρc : ρ ≤ c) (haq : a + ρ ≤ q)
    (Y Z : G') (m k : Monomial G G') {E : ℕ} (hk : k.sum (fun _ l => l) ≤ E)
    (hdec : 2 * E * a ≤ ρ / 2) :
    monomialWeight (anchorWeight I.grid I.fine I.coarse a Y) m *
      monomialWeight (anchorWeight I.grid I.fine I.coarse a Y) k *
      Real.exp (-c * max 0 (I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
        (I.fine.blockBase I.grid I.coarse Z) - monomialRadius I Y m - monomialRadius I Z k)) ≤
    monomialWeight (anchorWeight I.grid I.fine I.coarse q Y) m *
      monomialWeight (anchorWeight I.grid I.fine I.coarse q Z) k *
      Real.exp (-(ρ / 2) * I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
        (I.fine.blockBase I.grid I.coarse Z)) := by
  let d := I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
    (I.fine.blockBase I.grid I.coarse Z)
  let R := monomialRadius I Y m
  let S := monomialRadius I Z k
  let T := monomialRadius I Y k
  have hd : 0 ≤ d := dist_nonneg I.fine _ _
  have hR : 0 ≤ R := monomialRadius_nonneg I Y m
  have hS : 0 ≤ S := monomialRadius_nonneg I Z k
  have hshift : T ≤ S + 2 * E * d := monomialRadius_shift I hg hT Y Z k hk
  have hmax : -c * max 0 (d - R - S) ≤ -ρ * (d - R - S) := by
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hρc) (le_max_left 0 _)).trans
      (mul_le_mul_of_nonpos_left (le_max_right 0 _) (neg_nonpos.mpr hρ))
  simp only [monomialWeight_eq_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change a * R + a * T + -c * max 0 (d - R - S) ≤ q * R + q * S + -(ρ / 2) * d
  nlinarith [mul_le_mul_of_nonneg_left hshift ha, mul_le_mul_of_nonneg_right haq hR,
    mul_le_mul_of_nonneg_right haq hS, mul_le_mul_of_nonneg_right hdec hd]

/-- The connected constant before the sum over the second origin. -/
@[expose] noncomputable def connectedConstant (n D E : ℕ) (B : ℝ) : ℝ :=
  wickConstant n (D + E) B + wickConstant n D B * wickConstant n E B +
    B * wickDiffConstant n (D + E) B

theorem connectedConstant_nonneg (n D E : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ connectedConstant n D E B := by
  unfold connectedConstant
  exact add_nonneg (add_nonneg (wickConstant_nonneg _ _ hB)
    (mul_nonneg (wickConstant_nonneg _ _ hB) (wickConstant_nonneg _ _ hB)))
    (mul_nonneg hB (wickDiffConstant_nonneg _ _ hB))

private theorem connected_pair_norm (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {a q c ρ B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hC : KernelLe I.fine.dist c I.ops.cov B B) (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hρc : ρ ≤ c) (haq : a + ρ ≤ q) {D E : ℕ} (hdec : 2 * E * a ≤ ρ / 2)
    (Y Z : G') (F H : Gram G G') (hD : LetterDegree D F) (hE : LetterDegree E H)
    (m k : Monomial G G') :
    Gram.NormLe ((MvPowerSeries.coeff m F * MvPowerSeries.coeff k H) •
      monomialCov I.n I.ops.cov m k) (anchorWeight I.grid I.fine I.coarse a Y)
      (connectedConstant I.n D E B * Real.exp (-(ρ / 2) *
        I.fine.dist (I.fine.blockBase I.grid I.coarse Y) (I.fine.blockBase I.grid I.coarse Z)) *
        (coefficientMajorant (anchorWeight I.grid I.fine I.coarse q Y) F m *
          coefficientMajorant (anchorWeight I.grid I.fine I.coarse q Z) H k)) := by
  let ω := anchorWeight I.grid I.fine I.coarse a Y
  let θ := connectedConstant I.n D E B
  let d := I.fine.dist (I.fine.blockBase I.grid I.coarse Y) (I.fine.blockBase I.grid I.coarse Z)
  have hω := anchorWeight_one_le I.grid I.fine I.coarse ha Y
  by_cases hm : MvPowerSeries.coeff m F = 0
  · simpa [hm, coefficientMajorant] using normLe_zero (fun l => zero_le_one.trans (hω l))
  by_cases hk : MvPowerSeries.coeff k H = 0
  · simpa [hk, coefficientMajorant] using normLe_zero (fun l => zero_le_one.trans (hω l))
  have hm' : m.sum (fun _ j => j) ≤ D := by by_contra! h; exact hm (hD m h)
  have hk' : k.sum (fun _ j => j) ≤ E := by by_contra! h; exact hk (hE k h)
  have h := normLe_smul (connected_monomial_bound I hc hB hC ha D E Y Z hm' hk')
    (MvPowerSeries.coeff m F * MvPowerSeries.coeff k H)
  apply normLe_mono h
  have hw := connected_weight_product I hg hT ha hρ hρc haq Y Z m k hk' hdec
  have hθ := connectedConstant_nonneg I.n D E hB
  rw [abs_mul]
  unfold coefficientMajorant
  change _ ≤ θ * Real.exp (-(ρ / 2) * d) * _
  calc
    _ = (|MvPowerSeries.coeff m F| * |MvPowerSeries.coeff k H| * θ) *
        (monomialWeight ω m * monomialWeight ω k * Real.exp (-c * max 0
          (d - monomialRadius I Y m - monomialRadius I Z k))) := by
      dsimp [θ, connectedConstant, ω, d]
      ring
    _ ≤ (|MvPowerSeries.coeff m F| * |MvPowerSeries.coeff k H| * θ) *
        (monomialWeight (anchorWeight I.grid I.fine I.coarse q Y) m *
          monomialWeight (anchorWeight I.grid I.fine I.coarse q Z) k *
          Real.exp (-(ρ / 2) * d)) :=
      mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hθ)
    _ = _ := by ring

private theorem connected_sum_norm (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {a q c ρ B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hC : KernelLe I.fine.dist c I.ops.cov B B) (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hρc : ρ ≤ c) (haq : a + ρ ≤ q) {D E : ℕ} (hdec : 2 * E * a ≤ ρ / 2)
    (Y Z : G') {F H : Gram G G'} {N M : ℝ}
    (hF : F.NormLe (anchorWeight I.grid I.fine I.coarse q Y) N)
    (hH : H.NormLe (anchorWeight I.grid I.fine I.coarse q Z) M)
    (hD : LetterDegree D F) (hE : LetterDegree E H) :
    (gramSum (fun p : Monomial G G' × Monomial G G' =>
      (MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 H) •
        monomialCov I.n I.ops.cov p.1 p.2)).NormLe
      (anchorWeight I.grid I.fine I.coarse a Y)
      (connectedConstant I.n D E B * N * M * Real.exp (-(ρ / 2) *
        I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
          (I.fine.blockBase I.grid I.coarse Z))) := by
  let d := I.fine.dist (I.fine.blockBase I.grid I.coarse Y) (I.fine.blockBase I.grid I.coarse Z)
  let L := connectedConstant I.n D E B * Real.exp (-(ρ / 2) * d)
  let ω := anchorWeight I.grid I.fine I.coarse a Y
  let ωY := anchorWeight I.grid I.fine I.coarse q Y
  let ωZ := anchorWeight I.grid I.fine I.coarse q Z
  let b : Monomial G G' × Monomial G G' → ℝ := fun p =>
    L * (coefficientMajorant ωY F p.1 * coefficientMajorant ωZ H p.2)
  let A : Monomial G G' × Monomial G G' → Gram G G' := fun p =>
    (MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 H) • monomialCov I.n I.ops.cov p.1 p.2
  have hL : 0 ≤ L := mul_nonneg (connectedConstant_nonneg _ _ _ hB) (Real.exp_nonneg _)
  have hq : 0 ≤ q := ha.trans ((le_add_of_nonneg_right hρ).trans haq)
  have hω := anchorWeight_one_le I.grid I.fine I.coarse ha Y
  have hωY : ∀ l, 1 ≤ ωY l := anchorWeight_one_le I.grid I.fine I.coarse hq Y
  have hωZ : ∀ l, 1 ≤ ωZ l := anchorWeight_one_le I.grid I.fine I.coarse hq Z
  obtain ⟨hs, hb⟩ := coefficientMajorant_bound hωY hF
  obtain ⟨ht, he⟩ := coefficientMajorant_bound hωZ hH
  have hprod : Summable (fun p : Monomial G G' × Monomial G G' =>
      coefficientMajorant ωY F p.1 * coefficientMajorant ωZ H p.2) :=
    hs.mul_of_nonneg ht (coefficientMajorant_nonneg hωY F) (coefficientMajorant_nonneg hωZ H)
  have hsB : Summable b := hprod.mul_left L
  have hn : ∀ p, (A p).NormLe ω (b p) := fun p =>
    connected_pair_norm I hg hT hc hB hC ha hρ hρc haq hdec Y Z F H hD hE p.1 p.2
  have hsum := normLe_gramSum (F := A) (b := b) hω hn hsB
  apply normLe_mono hsum
  change (∑' p : Monomial G G' × Monomial G G',
      L * (coefficientMajorant ωY F p.1 * coefficientMajorant ωZ H p.2)) ≤ _
  rw [tsum_mul_left, hprod.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right]
  calc
    _ ≤ L * (N * M) := mul_le_mul_of_nonneg_left (mul_le_mul hb he
      (tsum_nonneg (coefficientMajorant_nonneg hωZ H)) (normLe_nonneg hF)) hL
    _ = _ := by dsimp [L, d]; ring

/-- The connected covariance has a decaying norm bound between the origins. -/
theorem connected_gramCov_bound (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {a q c ρ B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hC : KernelLe I.fine.dist c I.ops.cov B B) (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hρc : ρ ≤ c) (haq : a + ρ ≤ q) {D E : ℕ} (hdec : 2 * E * a ≤ ρ / 2)
    (Y Z : G') {F H : Gram G G'} {N M : ℝ}
    (hF : F.NormLe (anchorWeight I.grid I.fine I.coarse q Y) N)
    (hH : H.NormLe (anchorWeight I.grid I.fine I.coarse q Z) M)
    (hD : LetterDegree D F) (hE : LetterDegree E H) :
    F.HasCov I.n I.ops.cov H ∧
      (gramCov I.n I.ops.cov F H).NormLe (anchorWeight I.grid I.fine I.coarse a Y)
        (connectedConstant I.n D E B * N * M * Real.exp (-(ρ / 2) *
          I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
            (I.fine.blockBase I.grid I.coarse Z))) := by
  have haq' : a ≤ q := (le_add_of_nonneg_right hρ).trans haq
  have hF' := normLe_rate_mono I ha haq' Y hF
  have hH' := normLe_move I hg hT ha haq' Y Z hH hE
  have hω := anchorWeight_one_le I.grid I.fine I.coarse ha Y
  have hC' := covariance_uniform_bound I.fine hc hC
  have h₁ := (gramMean_bound hω hB hC' I.n D hF' hD).1
  have h₂ := (gramMean_bound hω hB hC' I.n E hH' hE).1
  have h₃ := (gramMean_bound hω hB hC' I.n (D + E) (normLe_mul hF' hH') (hD.mul hE)).1
  refine ⟨⟨h₁, h₂, h₃⟩, ?_⟩
  have he := gramCov_monomial_sum hω hB hC' I.n D E hF' hH' hD hE
  rw [he]
  exact connected_sum_norm I hg hT hc hB hC ha hρ hρc haq hdec Y Z hF hH hD hE

end SigmaModel.FormalBoundsEstimates
