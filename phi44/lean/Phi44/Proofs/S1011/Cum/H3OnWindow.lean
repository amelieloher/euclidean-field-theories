module

public import Phi44.Proofs.S1011.Cum.WindowComparison
public import Phi44.Proofs.S1011.Cum.MatchedAdmissibility
import Phi44.Proofs.S8a.StepA.Bounds

/-!
# The uniform (H3) coefficient for the consecutive-level window

The coordinate and precision estimates of Lemma 11.5 give the scale
of the perturbation in Lemma 11.7, paper lines 3692–3702.
-/

public section

open scoped Matrix

namespace Phi44.Proofs.Cum

theorem h3_coefficient_on_window {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    {M m i : ℕ} (hM : 1 ≤ M) (hi : 1 ≤ i) (hmi : m ≤ i)
    {a : AdmConstants} {L W r r' : ℝ}
    (hA : InWindow D.b i (D.levSide M i) a (schedAt D.b M D.θ i) L W g 0
      (flowEnergy D.b D.Q M (T.lam M) g i) (T.nu M i) r (T.coup M i))
    (hB : InWindow D.b (i - 1) (D.levSide (M - 1) (i - 1)) a
      (schedAt D.b (M - 1) D.θ (i - 1)) L W g 0
      (flowEnergy D.b D.Q (M - 1) (T.lam (M - 1)) g (i - 1)) (primeNu T M i) r' (primeG T M i))
    {c c₁ c₂ K B : ℝ} (hc : 0 < c) (hc₁ : c ≤ c₁) (hc₂ : c ≤ c₂)
    (hK : 0 ≤ K) (hB₁ : 1 ≤ B)
    (hgm : 0 ≤ T.coup M m) (hgm₁ : T.coup M m ≤ 1) (hgi : T.coup M i ≤ B * T.coup M m)
    (hcoord : |T.nu M i - primeNu T M i| + |T.coup M i - primeG T M i| ≤
      B * (T.coup M i ^ 2 + T.coup M m ^ 3))
    (hmat : ∀ x y, |(refCov D.b i (D.levSide M i) (primeNu T M i) (schedAt D.b M D.θ i))⁻¹ x y -
      (refCov D.b (i - 1) (D.levSide M i) (primeNu T M i) (schedAt D.b M D.θ i))⁻¹ x y| ≤
        B * D.ell i ^ (-c₁) * Real.exp (-a.ϱ' * torusDist x y))
    (hwindow : ∀ (HA HB : TorusField (D.levSide M i) → ℝ) (ν ν' r r' gA gB : ℝ),
      InWindow D.b i (D.levSide M i) a (schedAt D.b M D.θ i) L W g 0 HA ν r gA →
      InWindow D.b (i - 1) (D.levSide M i) a (schedAt D.b M D.θ i) L W g 0 HB ν' r' gB →
      ∀ E : ℝ, |ν - ν'| + |gA - gB| ≤ E →
      (∀ x y, |(refCov D.b i (D.levSide M i) ν' (schedAt D.b M D.θ i))⁻¹ x y -
        (refCov D.b (i - 1) (D.levSide M i) ν' (schedAt D.b M D.θ i))⁻¹ x y| ≤
        E * Real.exp (-a.ϱ' * torusDist x y)) →
      let S := K * (gA ^ 2 + gB ^ 2 + E + D.ell m ^ (-c₂))
      DerivBound (a.ϱ' / 4) 1 (fun x => HA x - HB x) S ∧
      DerivBound (a.ϱ' / 4) 2 (fun x => HA x - HB x) S) :
    let H := fun x => flowEnergy D.b D.Q M (T.lam M) g i x - primeEnergy T M i x
    let A := K * (B ^ 2 + (B + B * (B ^ 2 + 1)) ^ 2 + B * (B ^ 2 + 1) + B + 1)
    let S := A * (T.coup M m ^ 2 + D.ell m ^ (-c))
    0 ≤ S ∧ DerivBound (a.ϱ' / 4) 1 H S ∧ DerivBound (a.ϱ' / 4) 2 H S := by
  let x := T.coup M m
  let R := B * (B ^ 2 + 1)
  let s := D.ell m ^ (-c)
  let E := R * x ^ 2 + B * s
  have hb : (1 : ℝ) ≤ D.b := by exact_mod_cast NeZero.pos D.b
  have hs : 0 ≤ s := Real.rpow_nonneg (zero_le_one.trans (one_le_pow₀ hb)) _
  have hBpos : 0 ≤ B := zero_le_one.trans hB₁
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA₀ : 0 ≤ T.coup M i := hA.2.2.2.2.1.le
  have hB₀ : 0 ≤ primeG T M i := hB.2.2.2.2.1.le
  have ha : T.coup M i ^ 2 ≤ B ^ 2 * x ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hA₀ hgi 2
  have hx₃ : x ^ 3 ≤ x ^ 2 := by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hgm₁ (sq_nonneg x)
  have hc' : |T.nu M i - primeNu T M i| + |T.coup M i - primeG T M i| ≤ R * x ^ 2 := by
    apply hcoord.trans
    unfold R
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add ha hx₃) hBpos]
  have hBbig : primeG T M i ≤ (B + R) * x := by
    have hh := neg_abs_le (T.coup M i - primeG T M i)
    have he := (le_add_of_nonneg_left (abs_nonneg (T.nu M i - primeNu T M i))).trans hc'
    have hxx : x ^ 2 ≤ x := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hgm₁ hgm
    nlinarith only [hgi, hh, he, mul_le_mul_of_nonneg_left hxx hR]
  have hb₂ : primeG T M i ^ 2 ≤ (B + R) ^ 2 * x ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hB₀ hBbig 2
  have hs₁ : D.ell i ^ (-c₁) ≤ s := by
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb) (neg_le_neg hc₁)).trans ?_
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (one_le_pow₀ hb))
      (pow_le_pow_right₀ hb hmi) (neg_nonpos.mpr hc.le)
  have hs₂ : D.ell m ^ (-c₂) ≤ s :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb) (neg_le_neg hc₂)
  have hE : R * x ^ 2 ≤ E := le_add_of_nonneg_right (mul_nonneg hBpos hs)
  have hME : B * D.ell i ^ (-c₁) ≤ E :=
    (mul_le_mul_of_nonneg_left hs₁ hBpos).trans (le_add_of_nonneg_left (mul_nonneg hR (sq_nonneg x)))
  obtain ⟨h₁, h₂⟩ := hwindow _ _ _ _ _ _ _ _ hA (prime_window T hM hi hB) E (hc'.trans hE)
    (fun z w => (hmat z w).trans (mul_le_mul_of_nonneg_right hME (Real.exp_nonneg _)))
  let A := K * (B ^ 2 + (B + R) ^ 2 + R + B + 1)
  have hS : 0 ≤ A * (x ^ 2 + s) := by dsimp only [A]; positivity
  have hle : K * (T.coup M i ^ 2 + primeG T M i ^ 2 + E + D.ell m ^ (-c₂)) ≤ A * (x ^ 2 + s) := by
    rw [show A * (x ^ 2 + s) = K * ((B ^ 2 + (B + R) ^ 2 + R + B + 1) * (x ^ 2 + s)) by
      simp only [A, mul_assoc]]
    apply mul_le_mul_of_nonneg_left _ hK
    dsimp only [E]
    nlinarith only [ha, hb₂, hs₂, mul_nonneg (sq_nonneg x) (show 0 ≤ B + 1 by positivity),
      mul_nonneg hs (show 0 ≤ B ^ 2 + (B + R) ^ 2 + R by positivity)]
  exact ⟨hS, stepA_derivBound_mono h₁ hle hS le_rfl, stepA_derivBound_mono h₂ hle hS le_rfl⟩

end Phi44.Proofs.Cum
