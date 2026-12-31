module

public import SigmaModel.Proofs.Exp.MatrixTerms.Degree
public import SigmaModel.Proofs.Exp.MatrixTerms.Tail

/-!
# Geometric site envelopes of the ordinary degrees (L1610–L1634)

The two alternating links supply a small ratio per radial insertion. The
tangent endpoints contribute their own small ratio after the factor b.
The remaining number of possible origins is quadratic in the number of links.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open Classical ObsLoads

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

@[expose] noncomputable def loadFactor (t : ℝ) : ℝ :=
  Real.exp (t * (meshCost 100 + 100 + 1 : ℕ))

@[expose] noncomputable def countPrefactor (D t : ℝ) : ℝ :=
  loadFactor t * D * (101 * X.big) ^ 2 * X.g.block.card

@[expose] noncomputable def countRatio (D t : ℝ) : ℝ :=
  loadFactor t * D * (1 + (X.M : ℝ)) ^ 2

@[expose] noncomputable def traceRatio (D t K B : ℝ) : ℝ :=
  (countRatio X D t * jetProductConstant) ^ 2 * (K * radialBudget n K B)

@[expose] noncomputable def tangentRatio (D t K B Z : ℝ) : ℝ :=
  |X.b / 2| * (countRatio X D t * jetProductConstant) ^ 3 * K * endpointBudget n K B Z ^ 2

theorem weighted_count_geometric {D : ℝ} (hD : 0 ≤ D) (hd : IsSiteDist X.T.dist D)
    (hd' : IsSiteDist X.T'.dist D) (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hM' : 0 < X.M')
    (hMM' : (X.M : ℝ) ≤ 2 * X.M') (hMM : X.M' ≤ X.M)
    (hbig : 1 + (X.M : ℝ) ≤ X.big) (k : ℕ) (j : Fin 3) (y : G') (t : ℝ) (ht : 0 ≤ t)
    (Y : Finset (G' × Finset G'))
    (hY : ∀ p ∈ Y, y ∈ X.supp (.term (.mat j) p.1 p.2 0)) :
    (∑ p ∈ Y, Real.exp (t * X.T'.load X.M' (X.supp (.term (.mat j) p.1 p.2 0))) *
      walkCount X k p.1 p.2) ≤
      countPrefactor X D t * ((k : ℝ) + 1) ^ 2 * countRatio X D t ^ k := by
  refine (weighted_site_count X hD hd hd' hg hc hM hM' hMM' k j y t ht Y hY).trans ?_
  have hb : 1 ≤ X.big := by linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hM₁ : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hMM
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrad : 1 + (100 * X.M' * (k + 1) : ℕ) ≤ (101 * X.big) * ((k : ℝ) + 1) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hM₁ (by positivity : 0 ≤ (k : ℝ) + 1),
      mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ (k : ℝ) + 1)]
  have hpow : Real.exp (t * (meshCost 100 + 100 + 1 : ℕ) * (k + 1)) =
      loadFactor t ^ (k + 1) := by
    unfold loadFactor
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow]
  calc
    _ ≤ loadFactor t ^ (k + 1) *
        (D * ((101 * X.big) * ((k : ℝ) + 1)) ^ 2 * X.g.block.card *
          (D * (1 + (X.M : ℝ)) ^ 2) ^ k) := by
      have hload : 0 ≤ loadFactor t := (Real.exp_pos _).le
      gcongr
    _ = _ := by
      unfold countPrefactor countRatio
      simp only [mul_pow, pow_succ]
      ring

/-- The weighted site sum of one degree has the same small ratio as the matrix series. -/
theorem degree_site_geometric {D K B Z q : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hZ : 0 ≤ Z) (hq : 0 ≤ q)
    (hd : IsSiteDist X.T.dist D) (hd' : IsSiteDist X.T'.dist D)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hM' : 0 < X.M')
    (hMM' : (X.M : ℝ) ≤ 2 * X.M') (hMM : X.M' ≤ X.M)
    (hbig : 1 + (X.M : ℝ) ≤ X.big) (l : ℕ) (j : Fin 3) (y : G') (t : ℝ) (ht : 0 ≤ t)
    (ha : traceRatio X D t K B ≤ q) (hb : tangentRatio X D t K B Z ≤ q)
    (Y : Finset (G' × Finset G'))
    (hY : ∀ p ∈ Y, y ∈ X.supp (.term (.mat j) p.1 p.2 0)) :
    (∑ p ∈ Y, Real.exp (t * X.T'.load X.M' (X.supp (.term (.mat j) p.1 p.2 0))) *
      degreeEnvelope X K B Z l p.1 p.2) ≤
      12 * countPrefactor X D t * ((l : ℝ) + 2) ^ 2 * q ^ (l + 1) := by
  let w (p : G' × Finset G') :=
    Real.exp (t * X.T'.load X.M' (X.supp (.term (.mat j) p.1 p.2 0)))
  let c := countPrefactor X D t
  let a := traceRatio X D t K B
  let b := tangentRatio X D t K B Z
  have hJ := jetProductConstant_pos.le
  have hS : 0 ≤ spinLinkConstant n := (spinLinkConstant_ge n).trans' zero_le_one
  have hrad : 0 ≤ radialBudget n K B := by unfold radialBudget; positivity
  have hend : 0 ≤ endpointBudget n K B Z := by unfold endpointBudget; positivity
  have hF : 0 ≤ loadFactor t := (Real.exp_pos _).le
  have hc₀ : 0 ≤ c := by unfold c countPrefactor; positivity
  have ha₀ : 0 ≤ a := by unfold a traceRatio; positivity
  have hb₀ : 0 ≤ b := by unfold b tangentRatio countRatio; positivity
  have htrace : (∑ p ∈ Y, w p * traceEnvelope X K B l p.1 p.2) ≤
      c * (2 * (l + 1) + 1 : ℕ) ^ 2 * a ^ (l + 1) := by
    let k := 2 * (l + 1)
    let F := jetProductConstant ^ k * (K * radialBudget n K B) ^ (l + 1)
    have hF₀ : 0 ≤ F := by dsimp [F]; positivity
    calc
      _ = F * ∑ p ∈ Y, w p * walkCount X k p.1 p.2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        unfold traceEnvelope F k
        ring
      _ ≤ F * (c * ((k : ℝ) + 1) ^ 2 * countRatio X D t ^ k) :=
        mul_le_mul_of_nonneg_left
          (weighted_count_geometric X hD hd hd' hg hc hM hM' hMM' hMM hbig k j y t ht Y hY) hF₀
      _ = _ := by
        unfold F k a traceRatio
        push_cast
        simp only [mul_pow, pow_mul]
        ring
  have htangent : (∑ p ∈ Y, w p * tangentEnvelope X K B Z l p.1 p.2) ≤
      c * (2 * l + 4 : ℕ) ^ 2 * b * a ^ l := by
    let k := 2 * l + 3
    let F := |X.b / 2| * jetProductConstant ^ k *
      ((K * radialBudget n K B) ^ l * (K * endpointBudget n K B Z ^ 2))
    have hF₀ : 0 ≤ F := by dsimp [F]; positivity
    calc
      _ = F * ∑ p ∈ Y, w p * walkCount X k p.1 p.2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        unfold tangentEnvelope F k
        ring
      _ ≤ F * (c * ((k : ℝ) + 1) ^ 2 * countRatio X D t ^ k) :=
        mul_le_mul_of_nonneg_left
          (weighted_count_geometric X hD hd hd' hg hc hM hM' hMM' hMM hbig k j y t ht Y hY) hF₀
      _ = _ := by
        unfold F k a b traceRatio tangentRatio
        push_cast
        simp only [mul_pow, pow_add, pow_mul]
        ring
  have htra' : c * (2 * (l + 1) + 1 : ℕ) ^ 2 * a ^ (l + 1) ≤
      4 * c * ((l : ℝ) + 2) ^ 2 * q ^ (l + 1) := by
    calc
      _ ≤ c * (2 * ((l : ℝ) + 2)) ^ 2 * q ^ (l + 1) := by
        gcongr
        push_cast
        linarith
      _ = _ := by ring
  have htan' : c * (2 * l + 4 : ℕ) ^ 2 * b * a ^ l ≤
      4 * c * ((l : ℝ) + 2) ^ 2 * q ^ (l + 1) := by
    calc
      _ ≤ c * (2 * ((l : ℝ) + 2)) ^ 2 * q * q ^ l := by
        gcongr
        · push_cast
          ring_nf
          exact le_rfl
      _ = _ := by rw [pow_succ']; ring
  calc
    _ = (∑ p ∈ Y, w p * traceEnvelope X K B l p.1 p.2) +
        2 * ∑ p ∈ Y, w p * tangentEnvelope X K B Z l p.1 p.2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      unfold degreeEnvelope w
      ring
    _ ≤ _ := by
      have ht := htrace.trans htra'
      have hu := htangent.trans htan'
      change _ ≤ 12 * c * ((l : ℝ) + 2) ^ 2 * q ^ (l + 1)
      linarith

@[expose] noncomputable def ratioConstant (n : ℕ) (D t K Q : ℝ) : ℝ :=
  let R := loadFactor t * D * jetProductConstant
  let S := spinLinkConstant n
  1 + R ^ 2 * K ^ 2 * S * 64 ^ 2 + R ^ 3 * K * (128 * jetProductConstant * K * S ^ 2 * Q) ^ 2

theorem ratioConstant_ge (n : ℕ) {D t K Q : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K) :
    1 ≤ ratioConstant n D t K Q := by
  have hJ := jetProductConstant_pos.le
  have hS : 0 ≤ spinLinkConstant n := (spinLinkConstant_ge n).trans' zero_le_one
  have hF : 0 ≤ loadFactor t := (Real.exp_pos _).le
  unfold ratioConstant
  dsimp only
  have h₁ : 0 ≤ (loadFactor t * D * jetProductConstant) ^ 2 * K ^ 2 *
      spinLinkConstant n * 64 ^ 2 := by positivity
  have h₂ : 0 ≤ (loadFactor t * D * jetProductConstant) ^ 3 * K *
      (128 * jetProductConstant * K * spinLinkConstant n ^ 2 * Q) ^ 2 := by positivity
  linarith

/-- The trace and tangent ratios are bounded by one common multiple of a power of the
large parameter times the square of the Gaussian scale. -/
theorem ratios_small {D t K Q : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (m : ℕ) (hb : 1 ≤ X.b) (hp : 0 ≤ X.p) (hu : 0 ≤ X.u)
    (hu' : X.u ≤ 2 * (X.eps * X.p)) :
    let B := 32 * X.big * X.u
    let Z := Q * X.big ^ m * X.u
    let q := ratioConstant n D t K Q * X.big ^ (2 * m + 12) * X.eps ^ 2
    traceRatio X D t K B ≤ q ∧ tangentRatio X D t K B Z ≤ q := by
  let B := 32 * X.big * X.u
  let Z := Q * X.big ^ m * X.u
  let R := loadFactor t * D * jetProductConstant
  let S := spinLinkConstant n
  let a := R ^ 2 * K ^ 2 * S * 64 ^ 2
  let c := R ^ 3 * K * (128 * jetProductConstant * K * S ^ 2 * Q) ^ 2
  have hR : 0 ≤ R := by
    unfold R loadFactor
    have hJ := jetProductConstant_pos.le
    positivity
  have hS : 0 ≤ S := (spinLinkConstant_ge n).trans' zero_le_one
  have hJ := jetProductConstant_pos.le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hC : 1 ≤ ratioConstant n D t K Q := ratioConstant_ge n hD hK
  have haC : a ≤ ratioConstant n D t K Q := by unfold ratioConstant; change a ≤ 1 + a + c; linarith
  have hcC : c ≤ ratioConstant n D t K Q := by unfold ratioConstant; change c ≤ 1 + a + c; linarith
  have hbig : 1 ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hMp : 1 + (X.M : ℝ) ≤ X.big := by unfold StepData.big; linarith
  have hp' : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have heps : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have heps' : X.b * X.eps ^ 2 = 1 := by
    unfold StepData.eps
    rw [inv_pow, Real.sq_sqrt (by linarith), mul_inv_cancel₀ (by linarith)]
  have hub : X.u ≤ 2 * (X.eps * X.big) := hu'.trans (by gcongr)
  have hB : B ≤ 64 * X.big ^ 2 * X.eps := by
    unfold B
    calc
      _ ≤ 32 * X.big * (2 * (X.eps * X.big)) := by gcongr
      _ = _ := by ring
  have hZ : Z ≤ 2 * Q * X.big ^ (m + 1) * X.eps := by
    unfold Z
    calc
      _ ≤ Q * X.big ^ m * (2 * (X.eps * X.big)) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  have hcount : countRatio X D t * jetProductConstant ≤ R * X.big ^ 2 := by
    unfold countRatio R
    have hF : 0 ≤ loadFactor t := (Real.exp_pos _).le
    calc
      _ ≤ loadFactor t * D * X.big ^ 2 * jetProductConstant := by gcongr
      _ = _ := by ring
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hZ₀ : 0 ≤ Z := by dsimp [Z]; positivity
  have hcount₀ : 0 ≤ countRatio X D t * jetProductConstant := by
    unfold countRatio loadFactor; positivity
  have htrace : traceRatio X D t K B ≤ a * X.big ^ 8 * X.eps ^ 2 := by
    unfold traceRatio radialBudget
    calc
      _ ≤ (R * X.big ^ 2) ^ 2 * (K * (K * S * (64 * X.big ^ 2 * X.eps) ^ 2)) := by
        gcongr
      _ = _ := by unfold a; ring
  have htangent : tangentRatio X D t K B Z ≤ c * X.big ^ (2 * m + 12) * X.eps ^ 2 := by
    unfold tangentRatio endpointBudget
    have hab : |X.b / 2| ≤ X.b := by rw [abs_of_nonneg (by linarith)]; linarith
    calc
      _ ≤ X.b * (R * X.big ^ 2) ^ 3 * K *
          (jetProductConstant * K * S ^ 2 * (64 * X.big ^ 2 * X.eps) *
            (2 * Q * X.big ^ (m + 1) * X.eps)) ^ 2 := by
        gcongr
      _ = c * X.big ^ (2 * m + 12) * X.eps ^ 2 * (X.b * X.eps ^ 2) := by
        unfold c
        simp only [pow_add, pow_mul]
        ring
      _ = _ := by rw [heps', mul_one]
  refine ⟨htrace.trans ?_, htangent.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul haC (pow_le_pow_right₀ hbig (by omega : 8 ≤ 2 * m + 12))
        (pow_nonneg (by linarith) _) (by linarith)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcC (pow_nonneg (by linarith) _)) (sq_nonneg _)

end SigmaModel.ExpMatrixTerms
