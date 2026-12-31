module

public import SigmaModel.Proofs.Step.Tail.SampleEnvelope
public import SigmaModel.Proofs.Step.Tail.Pointwise
public import SigmaModel.Proofs.Tools.StepScale.Scales

/-! The polynomial derivative majorant for MovedTail, L1818–L1823. -/

public section

namespace SigmaModel.StepTail

open LiftFlatScore OrbitDomination
open scoped Matrix

/-- The power of the window scale in the exceptional integrand envelope. -/
def tailWindowPower (m : ℕ) : ℕ := 96 + 2 * (m + 64) * 3136

/-- The common integrand envelope. Only the exceptional estimate is needed here,
so all inverse-threshold losses may be paid by a fixed strength power. -/
theorem derivative_envelope (n : ℕ) : ∃ Cb : ℝ → ℝ, ∃ Cd : ℝ,
    (∀ K ≥ 1, 0 ≤ Cb K) ∧ 1 ≤ Cd ∧
    ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (f : Config G n → 𝕜) (N : ℝ) (m r s : ℕ) (K J : ℝ),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → 1 ≤ X.M →
      X.g.side ≤ X.M → 1 ≤ X.Kc → 3 * X.Kc * X.u ≤ 1 / 8 →
      X.u' ≤ 1 / 8 → 1 ≤ K → r ≤ 8 →
      X.toStepData.IsLarge s J → X.T.IsTermAt r X.u x Q E f N →
      (∀ (s : StepState n G G') (o : G'),
        wide X.g X.T' X.M 1 {o} ⊆ s.B →
        X.IsGood s (wide X.g X.T' X.M 1 {o}) →
        ∀ y ∈ X.free s.B s.m, X.T.blockOf X.g X.T' y = o →
          SigmaModel.JetAt 8 X.u' (fun U => X.mu {s with V := U} y) s.V (K * X.big ^ m * X.u)) →
      let H := 1 + (X.T.load X.M Q : ℝ)
      1 + (Fintype.card (X.free (X.regionOf x Q) ∅ × Fin n) : ℝ) ≤
        Cd * X.big ^ 4 * H ^ 2 ∧
      ∀ (V : Config G' n),
        (∀ e ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V e‖ < 4 * X.u') →
        ∀ j ≤ r, ∀ A : Fin j → G' → Skew n,
          (∀ i Y v, ‖Matrix.toEuclideanLin (A i Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
            X.u' * (1 + (X.T'.graphDist Y (X.T.blockOf X.g X.T' x) : ℝ)) ^ 8 * ‖v‖) →
          ∀ Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ,
            ‖iteratedFDeriv ℝ j (fun z => X.movedIntegrand x Q E f (rotateSpins A z V) Z) 0‖ ≤
              Cb K * X.big ^ tailWindowPower m * X.b ^ 196 * H ^ 401456 *
                (1 + ‖Z‖) ^ 3136 * N := by
  obtain ⟨P, hP, hsamp⟩ := sample_envelope n
  obtain ⟨Cpoint, hCpoint, hpoint⟩ := pointwise_budget n
  obtain ⟨Cd, hCd, hcount⟩ := region_counts n
  let Cb (K : ℝ) := Cpoint * Cd ^ 24 * 4 ^ 196 * (P K) ^ 3136
  have hCb (K : ℝ) (hK : 1 ≤ K) : 0 ≤ Cb K := by
    have hPK := hP K hK
    dsimp [Cb]
    positivity
  refine ⟨Cb, Cd, hCb, hCd, ?_⟩
  intro 𝕜 G G' _ _ _ X x Q E f N m r s K J hg hc hM hside hKc hcap hu' hK hr
    hlarge hf hcentre H
  have hbig := hlarge.normal.big
  have hb := hlarge.normal.strength
  have hu := hlarge.ratioU.1
  have hu₁ : X.u ≤ 1 / 4 := by linarith [hlarge.ratioU.2.1]
  have heu : 0 ≤ X.u' := hu.le.trans hlarge.ratioU.2.1
  have hMbig : (X.M : ℝ) ≤ X.big := by unfold StepData.big; linarith [hlarge.one_le_p]
  have heps : 0 ≤ X.eps := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have heps' : X.eps ≤ 1 := by
    unfold StepData.eps
    exact inv_le_one_of_one_le₀ (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb)
  have hx : x ∈ Q := hf.supp.2.1 hf.supp.1
  have hsize := hcount X x Q E hg hc hM hside hbig hMbig hx hf.supp.2.1
  refine ⟨hsize.2, ?_⟩
  intro V hV j hj A hA Z
  have hN := (norm_nonneg _).trans
    (Tools.jetLe_value hf.bound.2 hu (fun _ => X.parent V x) (by
      intro e _; simp [Periods.diff, hu]))
  let R := P K * X.big ^ (2 * (m + 64)) * H ^ 128 * (1 + ‖Z‖)
  let S := 1 + ((angleSites X x Q).card : ℝ) + E.card
  have hH : 1 ≤ H := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (hP K hK) (one_le_pow₀ hbig)) (one_le_pow₀ hH))
    (le_add_of_nonneg_right (norm_nonneg _))
  have hs := hsamp X x Q m K hg hc hM (by exact_mod_cast hside) hbig hMbig
    hu (by linarith) heu (by linarith) heps heps' hK hx hcentre V hV j A (hj.trans hr) hA Z
  have h := hpoint X x Q E (fun z => rotateSpins A z V) Z 0 f N R hg hc hu hu₁
    hKc hcap hr hR hf hs
  have huv : X.u⁻¹ ^ 2 ≤ 4 * X.b := by
    have h := (Tools.strength_window_sq hlarge).1
    have hp : 1 ≤ X.p ^ 2 := one_le_pow₀ hlarge.one_le_p
    rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith only [h, hp]
  have hpow : X.u⁻¹ ^ 392 ≤ (4 * X.b) ^ 196 := by
    rw [show (392 : ℕ) = 2 * 196 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) huv _
  calc
    _ ≤ Cpoint * S ^ 24 * X.u⁻¹ ^ 392 * R ^ 3136 * N := h.norm_le j hj
    _ ≤ Cpoint * (Cd * X.big ^ 4 * H ^ 2) ^ 24 * (4 * X.b) ^ 196 * R ^ 3136 * N := by
      have hS := pow_le_pow_left₀ (show 0 ≤ S by dsimp [S]; positivity) hsize.1 24
      have h₁ := mul_le_mul_of_nonneg_left hS hCpoint.le
      have h₂ := mul_le_mul h₁ hpow (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity)) hN
    _ = Cb K * (X.big ^ 96 * X.big ^ (2 * (m + 64) * 3136)) * X.b ^ 196 *
        (H ^ 48 * H ^ 401408) * (1 + ‖Z‖) ^ 3136 * N := by
      dsimp only [Cb, R]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul]
      generalize Cd ^ 24 = d
      generalize (4 : ℝ) ^ 196 = c
      generalize (P K) ^ 3136 = p
      generalize X.big ^ 96 = b₁
      generalize X.big ^ (2 * (m + 64) * 3136) = b₂
      generalize X.b ^ 196 = b₃
      generalize H ^ 48 = h₁
      generalize H ^ 401408 = h₂
      generalize (1 + ‖Z‖) ^ 3136 = z
      ring
    _ = _ := by
      rw [← pow_add, ← pow_add, tailWindowPower, show (48 : ℕ) + 401408 = 401456 by rfl]

end SigmaModel.StepTail
