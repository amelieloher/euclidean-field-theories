module

public import SigmaModel.Proofs.Exp.TransferBound.RelativeMoving
public import SigmaModel.Proofs.Exp.TransferBound.Windows

/-!
# Uniform scalar and dimension powers in DensityTransferBound (L1509–L1514)
-/

public section

namespace SigmaModel.DensityTransferBound

open Bg Classical
open scoped Matrix

local notation "PointJet" => LiftFlatScore.JetAt

/-- The common rotation budget, with the positive-order part retaining one factor of u'. -/
theorem inverse_frame_budget (n : ℕ) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ {G : Type} {j : ℕ} (A : Fin j → G → Skew n)
      (x : G) (u : ℝ), 0 ≤ u → u ≤ 1 / 8 → j ≤ 8 →
      (∀ i v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
      let R := fun z => (frameRotation A z x).symm.toContinuousLinearEquiv.toContinuousLinearMap
      PointJet 8 R 0 J ∧ PointJet 8 (fun z => R z - R 0) 0 (8 * J * u) := by
  obtain ⟨J,hJ,h⟩ := inverseFrame_derivative n 8
  refine ⟨J,hJ,?_⟩
  intro G j A x u hu hu' hj hA R
  obtain ⟨hs,hb⟩ := h A x u hu hA
  have hj' : (j : ℝ) ≤ 8 := by exact_mod_cast hj
  have hju : (j : ℝ) * u ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hj' hu]
  refine ⟨⟨hs.contDiffAt, fun k hk =>
    (hb k hk).trans (mul_le_of_le_one_right (zero_le_one.trans hJ)
      (pow_le_one₀ (by positivity) hju))⟩,?_⟩
  refine ⟨hs.contDiffAt.sub contDiffAt_const, fun k hk' => ?_⟩
  by_cases hk₀ : k = 0
  · subst k
    simp only [norm_iteratedFDeriv_zero, sub_self, norm_zero]
    positivity
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk₀
  have hk'' : (k : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hk'
  change ‖iteratedFDeriv ℝ k (R - fun _ => R 0) 0‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hs.contDiffAt.of_le hk'') contDiffAt_const,
    iteratedFDeriv_const_of_ne hk₀, Pi.zero_apply, sub_zero]
  have hp : ((j : ℝ) * u) ^ k ≤ (j : ℝ) * u := by
    calc
      _ ≤ ((j : ℝ) * u) ^ 1 := pow_le_pow_of_le_one (by positivity) hju hk
      _ = _ := pow_one _
  exact (hb k hk').trans (by
    calc
      _ ≤ J * ((j : ℝ) * u) := mul_le_mul_of_nonneg_left hp (zero_le_one.trans hJ)
      _ ≤ 8 * J * u := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hj' hu) (zero_le_one.trans hJ)
        nlinarith only [h])

/-- The local dimension and scaled jet budget is a polynomial in X_* and the read set size. -/
theorem dimension_budget (n m : ℕ) (K J D : ℝ) (hK : 1 ≤ K) (hJ : 1 ≤ J) (hD : 0 ≤ D)
    (b z g u u' p : ℝ) (hb : 1 ≤ b) (hz : 0 ≤ z) (hg : 0 < g) (hu : 0 ≤ u)
    (_hu' : 0 ≤ u') (_hp : 0 ≤ p) (hpb : p ≤ b)
    (hscale : u ≤ 2 * (g * p)) (hscale' : u' ≤ 2 * u) :
    let W := b + z
    let d := (n : ℝ) * z
    let A := 9 * ((2 ^ (48 : ℕ) * J ^ 2 + 2) * K * (1 + d) ^ 4 +
      g⁻¹ * (2 ^ (8 : ℕ) * (8 * J * u') +
        2 * (2 ^ (8 : ℕ) * J * (9 ^ (8 : ℕ) * K * b ^ m * u))) + z * D)
    let C := 1 + n + K + 9 * ((2 ^ (48 : ℕ) * J ^ 2 + 2) * K * (1 + n) ^ 4 +
      2 ^ (8 : ℕ) * 32 * J + 4 * 2 ^ (8 : ℕ) * J * 9 ^ (8 : ℕ) * K + D)
    1 + d + A + K ≤ C * W ^ (m + 4) := by
  intro W d A C
  have hW : 1 ≤ W := by dsimp [W]; linarith
  have hbW : b ≤ W := by dsimp [W]; linarith
  have hzW : z ≤ W := by dsimp [W]; linarith
  have hWm (k : ℕ) (hk : k ≤ m + 4) : W ^ k ≤ W ^ (m + 4) :=
    pow_le_pow_right₀ hW hk
  have hd : 1 + d ≤ (1 + n) * W := by
    dsimp [d]
    nlinarith [mul_le_mul_of_nonneg_left hzW (Nat.cast_nonneg (α := ℝ) n)]
  have hgu : g⁻¹ * u ≤ 2 * p := by
    have h := mul_le_mul_of_nonneg_left hscale (inv_nonneg.mpr hg.le)
    convert h using 1; field_simp
  have hgu' : g⁻¹ * u' ≤ 4 * p := by
    have h := mul_le_mul_of_nonneg_left hscale' (inv_nonneg.mpr hg.le)
    linarith
  have h1 : (1 + d) ^ 4 ≤ (1 + n : ℝ) ^ 4 * W ^ (m + 4) := calc
    _ ≤ ((1 + n : ℝ) * W) ^ 4 := pow_le_pow_left₀ (by dsimp [d]; positivity) hd _
    _ = (1 + n : ℝ) ^ 4 * W ^ 4 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hWm 4 (by omega)) (by positivity)
  have h2 : g⁻¹ * u' ≤ 4 * W ^ (m + 4) :=
    hgu'.trans (mul_le_mul_of_nonneg_left (hpb.trans (hbW.trans (by
      simpa only [pow_one] using hWm 1 (by omega)))) (by norm_num))
  have h3 : b ^ m * (g⁻¹ * u) ≤ 2 * W ^ (m + 4) := calc
    _ ≤ W ^ m * (2 * W) := mul_le_mul (pow_le_pow_left₀ (by linarith) hbW _)
      (hgu.trans (mul_le_mul_of_nonneg_left (hpb.trans hbW) (by norm_num)))
      (by positivity) (by positivity)
    _ = 2 * W ^ (m + 1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hWm _ (by omega)) (by norm_num)
  have h4 : z ≤ W ^ (m + 4) := hzW.trans (by simpa only [pow_one] using hWm 1 (by omega))
  have h5 : 1 + d + K ≤ (1 + n + K) * W ^ (m + 4) := by
    have hW' : W ≤ W ^ (m + 4) := by simpa only [pow_one] using hWm 1 (by omega)
    have hK' : K ≤ K * W ^ (m + 4) := le_mul_of_one_le_right
      (zero_le_one.trans hK) (one_le_pow₀ hW)
    calc
      _ ≤ (1 + n) * W + K := add_le_add hd le_rfl
      _ ≤ (1 + n) * W ^ (m + 4) + K * W ^ (m + 4) :=
        add_le_add (mul_le_mul_of_nonneg_left hW' (by positivity)) hK'
      _ = _ := by ring
  have hA : A ≤ 9 * (((2 ^ (48 : ℕ) * J ^ 2 + 2) * K * (1 + n) ^ 4 +
      2 ^ (8 : ℕ) * 32 * J + 4 * 2 ^ (8 : ℕ) * J * 9 ^ (8 : ℕ) * K + D) *
      W ^ (m + 4)) := by
    dsimp [A]
    have h1' := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ (2 ^ (48 : ℕ) * J ^ 2 + 2) * K by positivity)
    have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2 : ℝ) ^ (8 : ℕ) * 8 * J by positivity)
    have h3' := mul_le_mul_of_nonneg_left h3
      (show 0 ≤ 2 * 2 ^ (8 : ℕ) * J * 9 ^ (8 : ℕ) * K by positivity)
    have h4' := mul_le_mul_of_nonneg_left h4 hD
    linarith only [h1',h2',h3',h4']
  dsimp [C]
  linarith only [hA,h5]

open GaussianCoordinates Matrix

/-- A polynomial bound on the relative density valid for every local read set. -/
theorem uniform_weight_budget (n : ℕ) :
    ∃ a : ℕ, ∃ F : ℝ → ℝ, (∀ K, 1 ≤ K → 0 ≤ F K) ∧
      ∀ {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {𝕜 : Type} [RCLike 𝕜]
        (X : StepOn 𝕜 n G G') (I : Finset G) (S : Finset I)
        (T : I → Sph n) (V : G → G') (j : ℕ) (_hj : j ≤ 8)
        (A : Fin j → G' → Skew n) (b : (Fin j → ℝ) → I → Amb n)
        (Q : Matrix I I ℝ) (m : ℕ) (K : ℝ) (_hK : 1 ≤ K)
        (_hbig : 1 ≤ X.big) (_hp : 0 ≤ X.p) (_hg : 0 < X.eps)
        (_hu : 0 ≤ X.u) (_hu' : 0 ≤ X.u') (_hsmall : X.u' ≤ 1 / 8)
        (_hscale : X.u ≤ 2 * (X.eps * X.p)) (_hscale' : X.u' ≤ 2 * X.u)
        (_hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
        (_hQ : (Q - K⁻¹ • (1 : Matrix I I ℝ)).PosSemidef)
        (_hQb : ∀ i j, |Q i j| ≤ K)
        (_hb : ∀ i, PointJet 8 (fun z => b z i) 0 (9 ^ (8 : ℕ) * K * X.big ^ m * X.u))
        (_hTan : ∀ z (i : I), inner ℝ (frameRotation A z (V i) (T i : Amb n)) (b z i) = 0)
        (v : I → Amb n) (_hv : v ∈ transportDomain T S),
        let R := fun z (i : I) => frameRotation A z (V i)
        let p := movingWeight T S R b X.eps Q v
        jetNorm 8 p 0 ≤ F K * (X.big + I.card) ^ (a * (m + 4)) * p 0 *
          (1 + ∑ i, (flatten (standardizedCoordinate T S R b X.eps v 0) i) ^ 2) ^ 16 := by
  classical
  obtain ⟨J,hJ,hJb⟩ := inverse_frame_budget n
  obtain ⟨C,a,D,hC,hD,hrel⟩ := movingWeight_relative n 8 J (zero_le_one.trans hJ)
  let C₀ (K : ℝ) := 1 + n + K + 9 * ((2 ^ (48 : ℕ) * J ^ 2 + 2) * K * (1 + n) ^ 4 +
    2 ^ (8 : ℕ) * 32 * J + 4 * 2 ^ (8 : ℕ) * J * 9 ^ (8 : ℕ) * K + D)
  let F := fun K => C * C₀ K ^ a
  refine ⟨a,F,fun K hK => by dsimp [F, C₀]; positivity,?_⟩
  intro G G' _ _ 𝕜 _ X I S T V j hj A b Q m K hK hbig hp hg hu hu' hsmall
    hscale hscale' hA hQ hQb hb hTan v hv R p
  have hKinv : 0 < K⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hK)
  have hKinv' : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have hR₀ (i : I) : R 0 i = LinearIsometryEquiv.refl ℝ (Amb n) := by
    ext1 w
    exact frameRotation_zero A _ w
  have hR (i : I) := hJb A (V i) X.u' hu' hsmall hj (fun k => hA k (V i))
  have h := (hrel T S R b X.eps hg Q v 0 K (8 * J * X.u')
    (9 ^ (8 : ℕ) * K * X.big ^ m * X.u) K⁻¹ hK (by positivity) (by positivity)
    hKinv hKinv' hQ hQb hv hR₀ (fun i => (hR i).1) (fun i => (hR i).2) hb hTan).2
  have hp' : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hd : (Fintype.card (AmbientIndex I n) : ℝ) = (n : ℝ) * I.card := by
    simp [AmbientIndex, Fintype.card_prod, mul_comm]
  have hS : (S.card : ℝ) ≤ I.card := by
    exact_mod_cast (show S.card ≤ I.card by simpa using Finset.card_le_univ S)
  have hBudget := dimension_budget n m K J D hK hJ hD.le X.big I.card X.eps X.u X.u' X.p
    hbig (Nat.cast_nonneg _) hg hu hu' hp hp' hscale hscale'
  have hpow : 1 + (Fintype.card (AmbientIndex I n) : ℝ) +
      (8 + 1 : ℝ) * ((2 ^ (6 * 8 : ℕ) * J ^ 2 + 2) * K *
        (1 + Fintype.card (AmbientIndex I n) : ℝ) ^ 4 +
        X.eps⁻¹ * (2 ^ (8 : ℕ) * (8 * J * X.u') +
          2 * (2 ^ (8 : ℕ) * J * (9 ^ (8 : ℕ) * K * X.big ^ m * X.u))) +
        S.card * D) + (K⁻¹)⁻¹ ≤ C₀ K * (X.big + I.card) ^ (m + 4) := by
    rw [hd, inv_inv]
    refine le_trans ?_ hBudget
    gcongr; norm_num
  refine h.trans ?_
  have hp₀ : 0 ≤ p 0 := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hW : 1 ≤ X.big + I.card := by linarith [Nat.cast_nonneg (α := ℝ) I.card]
  calc
    _ ≤ C * p 0 * (C₀ K * (X.big + I.card) ^ (m + 4)) ^ a *
        (1 + ∑ i, (flatten (standardizedCoordinate T S R b X.eps v 0) i) ^ 2) ^ 16 := by
      gcongr
      exact hpow
    _ = _ := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm (m + 4) a]
      dsimp [F]
      ring

end SigmaModel.DensityTransferBound

