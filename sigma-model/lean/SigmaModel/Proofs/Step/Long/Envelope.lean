module

public import SigmaModel.Proofs.Step.Long.Pointwise
public import SigmaModel.Proofs.Step.Long.GoodNoise
public import SigmaModel.Proofs.Step.Long.Sizes

/-! Polynomial envelopes for the integrand in MovedLong (L1820–L1823, L1875–L1878).
Only the exceptional estimate contains inverse-strength and window factors. -/

public section

namespace SigmaModel.MovedLongAux

open OrbitDomination
open scoped Matrix

private theorem sample_power (C P J H : ℝ) :
    C * J ^ 9 * (P * H ^ 64) ^ 81 = C * P ^ 81 * J ^ 9 * H ^ 5184 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  generalize P ^ 81 = a₁, J ^ 9 = a₂, H ^ 5184 = a₃
  ac_rfl

private theorem bad_powers (C₀ C₂ C₃ H b g A z N : ℝ) :
    C₂ * (C₃ * g ^ 4 * H ^ 2) ^ 24 * (16 * b) ^ 192 *
      (C₀ * (A * (1 + z)) ^ 9 * H ^ 5184) ^ 392 * N =
      (C₂ * C₃ ^ 24 * 16 ^ 192 * C₀ ^ 392 * A ^ 3528) *
        g ^ 96 * b ^ 192 * H ^ 2032176 * (1 + z) ^ 3528 * N := by
  calc
    _ = (C₂ * C₃ ^ 24 * 16 ^ 192 * C₀ ^ 392 * A ^ 3528) *
        g ^ 96 * b ^ 192 * (H ^ 48 * H ^ 2032128) * (1 + z) ^ 3528 * N := by
      simp only [mul_pow, ← pow_mul, Nat.reduceMul]
      generalize C₃ ^ 24 = a₁, g ^ 96 = a₂, H ^ 48 = a₃, (16 : ℝ) ^ 192 = a₄,
        b ^ 192 = a₅, C₀ ^ 392 = a₆, A ^ 3528 = a₇,
        (1 + z) ^ 3528 = a₈, H ^ 2032128 = a₉
      ac_rfl
    _ = _ := by rw [← pow_add]

private theorem good_powers (C₀ C₂ H N : ℝ) :
    C₂ * (C₀ * 2 ^ 9 * H ^ 5184) ^ 8 * N =
      (C₂ * C₀ ^ 8 * 2 ^ 72) * H ^ 41472 * N := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  generalize C₀ ^ 8 = a₁, (2 : ℝ) ^ 72 = a₂, H ^ 41472 = a₃
  ac_rfl

private theorem bad_bound (C₀ C₂ C₃ H b g A z N S t R : ℝ)
    (hC₂ : 0 ≤ C₂) (hN : 0 ≤ N) (hS : 0 ≤ S) (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hS' : S ≤ C₃ * g ^ 4 * H ^ 2) (ht' : t ≤ 16 * b)
    (hR' : R ≤ C₀ * (A * (1 + z)) ^ 9 * H ^ 5184) :
    C₂ * S ^ 24 * t ^ 192 * R ^ 392 * N ≤
      (C₂ * C₃ ^ 24 * 16 ^ 192 * C₀ ^ 392 * A ^ 3528) *
        g ^ 96 * b ^ 192 * H ^ 2032176 * (1 + z) ^ 3528 * N := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS hS' 24) hC₂
  have h₂ := mul_le_mul h₁ (pow_le_pow_left₀ ht ht' 192) (pow_nonneg ht _)
    (mul_nonneg hC₂ (pow_nonneg (hS.trans hS') _))
  have h₃ := mul_le_mul h₂ (pow_le_pow_left₀ hR hR' 392) (pow_nonneg hR _)
    (mul_nonneg (mul_nonneg hC₂ (pow_nonneg (hS.trans hS') _))
      (pow_nonneg (ht.trans ht') _))
  exact (mul_le_mul_of_nonneg_right h₃ hN).trans_eq (bad_powers C₀ C₂ C₃ H b g A z N)

/-- A path with uniformly weighted parent and predicted-spin derivatives yields the
two envelopes of the long-load estimate. -/
theorem integrand_envelopes (n : ℕ) (P : ℝ) (hP : 1 ≤ P) :
    ∃ Cg Cb : ℝ, 1 ≤ Cg ∧ 1 ≤ Cb ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D]
      {r : ℕ} (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (f : Config G n → 𝕜) (N : ℝ) (V : D → Config G' n) (a : D)
      (K : ℝ) {A₀ : ℕ → ℝ},
      X.g.IsRegular A₀ → X.T.IsCoarse X.g X.T' →
      1 ≤ X.M → X.g.side ≤ X.M → 1 ≤ X.big → (X.M : ℝ) ≤ X.big →
      0 < X.u → X.u ≤ 1 / 4 → 1 ≤ X.Kc → 3 * X.Kc * X.u ≤ 1 / 8 →
      0 < X.eps → X.eps ≤ 1 → X.eps * X.p ≤ 2 * X.u →
      1 ≤ X.p → 1 ≤ X.b → (X.u ^ 2 / 4)⁻¹ ≤ 16 * X.b →
      1 ≤ K → r ≤ 8 → X.T.IsTermAt r X.u x Q E f N →
      let H := 1 + (X.T.load X.M Q : ℝ)
      let B := P * H ^ 64
      let W := fun y => min 1 (X.u * (1 + (X.T.graphDist y x : ℝ)) ^ 8)
      (∀ y, ContDiff ℝ 8 (fun z => (V z y : Amb n))) →
      (∀ y : angleSites X x Q,
        ‖X.mu (meanState X x Q (V a)) y‖ < 1 ∧
        (∀ j ≤ 8, 0 < j →
          ‖iteratedFDeriv ℝ j (fun t => (X.parent (V t) y : Amb n)) a‖ ≤ B * W y) ∧
        ContDiffAt ℝ 8 (fun t => (X.predicted (meanState X x Q (V t)) y : Amb n)) a ∧
        ∀ j ≤ 8, 0 < j →
          ‖iteratedFDeriv ℝ j (fun t => (X.predicted (meanState X x Q (V t)) y : Amb n)) a‖ ≤
            B * W y) →
      let τ := X.p / (K * (n + 1 : ℕ))
      (∀ Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ, ‖Z‖ ≤ τ →
        ∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q),
          (∀ e : EdgeOf G, endWeight X.g X.T X.T' e Y ≠ 0 →
            ‖X.T.diff (movedSample X x Q (V a) Z) e‖ < X.u / 8) ∧
          ∀ y ∈ X.sites {Y}, X.turnSq (V a) (movedSample X x Q (V a) Z) y <
            (X.Kc * X.u / 2) ^ 2) →
      ∀ Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ, ∀ j ≤ r,
        ‖iteratedFDeriv ℝ j (fun z => X.movedIntegrand x Q E f (V z) Z) a‖ ≤
          Cb * X.big ^ 96 * X.b ^ 192 * H ^ 2032176 * (1 + ‖Z‖) ^ 3528 * N ∧
        (‖Z‖ ≤ τ →
          ‖iteratedFDeriv ℝ j (fun z => X.movedIntegrand x Q E f (V z) Z) a‖ ≤
            Cg * H ^ 41472 * N) := by
  classical
  obtain ⟨C₁, hC₁, hsample⟩ := sample_positive n
  obtain ⟨C₂, hC₂, hpoint⟩ := pointwise_budget
  obtain ⟨C₃, hC₃, hsize⟩ := sizes n
  let C₀ := C₁ * P ^ 81
  let Cg := C₂ * C₀ ^ 8 * 2 ^ 72
  let Cb := C₂ * C₃ ^ 24 * 16 ^ 192 * C₀ ^ 392 * ((n : ℝ) + 1) ^ 3528
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hP)
  have hCg : 1 ≤ Cg := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hC₀))
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hCn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hCb : 1 ≤ Cb := by
    dsimp [Cb]
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le
      · exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hC₃))
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16))
      · exact one_le_pow₀ hC₀
    · exact one_le_pow₀ hCn
  refine ⟨Cg, Cb, hCg, hCb, ?_⟩
  intro 𝕜 G G' D _ _ _ _ _ r X x Q E f N V a K A₀ hg hc hM hside hbig hM'
    hu hu' hKc hcap heps heps' hscale hp hb hinv hK hr hf H B W hV hpath τ hmargin Z j hj
  have hx : x ∈ Q := hf.supp.2.1 hf.supp.1
  have hN : 0 ≤ N :=
    (norm_nonneg _).trans (Tools.jetLe_value hf.bound.2 hu (fun _ => V a (X.T.blockOf X.g X.T' x))
      (by intro e _; simp [Periods.diff, hu]))
  have hH : 1 ≤ H := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hH)
  let J := 1 + X.eps * ((n : ℝ) + 1) * ‖Z‖
  have hJ : 1 ≤ J := le_add_of_nonneg_right (by positivity)
  have hz (y : angleSites X x Q) :
      1 + ‖X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)‖ ≤ J := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos heps]
    have h := site_noise_norm Z ⟨y, angleSites_free X x Q y⟩
    dsimp [J]
    push_cast at h
    nlinarith only [mul_le_mul_of_nonneg_left h heps.le]
  let R := C₁ * J ^ 9 * B ^ 81
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hJ)) (one_le_pow₀ hB)
  have hw (y : G) : 0 ≤ W y ∧ W y ≤ 1 :=
    ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hs (y : angleSites X x Q) := hsample X x Q hg hc V hV a y Z (W y) B J
    (hw y).1 (hw y).2 hB hJ (hpath y).1 (hz y) (hpath y).2.1 (hpath y).2.2
  have hBR : B ≤ R := by
    calc
      _ ≤ B ^ 81 := le_self_pow₀ hB (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hB) _)
        (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hJ))
  have hparent (y : angleSites X x Q) :
      LiftFlatScore.JetAt 8 (fun z => (X.parent (V z) y : Amb n)) a R := by
    refine ⟨(hV _).contDiffAt, fun j hj => ?_⟩
    by_cases h₀ : j = 0
    · subst j
      simpa [norm_iteratedFDeriv_zero] using hR
    · refine ((hpath y).2.1 j hj (Nat.pos_of_ne_zero h₀)).trans ?_
      exact (mul_le_of_le_one_right (zero_le_one.trans hB) (hw y).2).trans hBR
  have h := hpoint X x Q E V Z a f N R hg.lawful hc hu hu' hKc hcap hr hR hf
    (fun y => ⟨(hs y).1.1, (hs y).1.2, hparent y, (hs y).2⟩)
  obtain ⟨hS, _⟩ := hsize X x Q E hg.lawful hc hM hside hbig hM' hx hf.supp.2.1
  have hJR : J ≤ ((n : ℝ) + 1) * (1 + ‖Z‖) := by
    dsimp [J]
    nlinarith only [mul_le_mul_of_nonneg_right heps'
      (show 0 ≤ ((n : ℝ) + 1) * ‖Z‖ by positivity), hCn]
  have hR_eq : R = C₀ * J ^ 9 * H ^ 5184 := sample_power C₁ P J H
  constructor
  · refine (h.1.norm_le j hj).trans ?_
    have hb' : R ≤ C₀ * (((n : ℝ) + 1) * (1 + ‖Z‖)) ^ 9 * H ^ 5184 := by
      rw [hR_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hJ) hJR 9) (zero_le_one.trans hC₀)) (by positivity)
    exact bad_bound C₀ C₂ C₃ H X.b X.big ((n : ℝ) + 1) ‖Z‖ N _ _ R
      (zero_le_one.trans hC₂) hN (by positivity) (by positivity) (zero_le_one.trans hR)
      hS hinv hb'
  · intro hZ
    have htests := good_noise_tests X x Q E (V a) Z hg.lawful hc hf.supp.2.1
      hu (zero_lt_one.trans_le hKc) hcap (hmargin Z hZ)
    have hJ₂ : J ≤ 2 := by
      have hτ : 0 < K * ((n : ℝ) + 1) := by positivity
      have hZ' : ‖Z‖ ≤ X.p / (K * ((n : ℝ) + 1)) := by
        simpa only [τ, Nat.cast_add, Nat.cast_one] using hZ
      have h := (le_div_iff₀ hτ).mp hZ'
      have h' : ((n : ℝ) + 1) * ‖Z‖ ≤ X.p := by
        nlinarith only [h, mul_le_mul_of_nonneg_left hK
          (show 0 ≤ ((n : ℝ) + 1) * ‖Z‖ by positivity)]
      dsimp [J]
      nlinarith only [mul_le_mul_of_nonneg_left h' heps.le, hscale, hu']
    have hR' : R ≤ C₀ * 2 ^ 9 * H ^ 5184 := by
      rw [hR_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hJ) hJ₂ 9) (zero_le_one.trans hC₀)) (by positivity)
    refine ((h.2 htests.1 htests.2.1 htests.2.2).norm_le j hj).trans ?_
    calc
      _ ≤ C₂ * (C₀ * 2 ^ 9 * H ^ 5184) ^ 8 * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans hR) hR' 8) (zero_le_one.trans hC₂)) hN
      _ = _ := good_powers C₀ C₂ H N

end SigmaModel.MovedLongAux
