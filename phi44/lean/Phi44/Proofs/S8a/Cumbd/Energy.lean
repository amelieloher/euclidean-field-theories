module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S8a.Coordinates
import Phi44.Proofs.S8a.Cumbd.Factors
import Phi44.Proofs.S8a.Expand.Average
import Phi44.Proofs.S8a.Expand.Coordinates
import Phi44.Proofs.S8a.Expand.Envelope
import Phi44.Proofs.S8a.Expand.Jets
import Phi44.Proofs.S8a.Expand.Taylor
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Phi44.Proofs.S8a.Expand.Descent
import Phi44.Proofs.S8a.Expand.Hessian
import Phi44.Proofs.S8a.Expand.Moments
import Phi44.Proofs.S7.Entry.Jets

/-! Derivative estimates for the energy decomposition in lines 1859–1865 and 1946. -/

open Finset MeasureTheory Matrix Filter
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs.Cumbd

open Phi44.Proofs.Expand Phi44.Proofs.Entry

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν r t g ρ : ℝ} {H : TorusField N → ℝ}

private theorem first_from_second {P : TorusField N → ℝ} (hP : ContDiff ℝ 2 P)
    (he : ∀ φ, P (-φ) = P φ) (hρ : 0 < ρ) {B : ℝ} (hB : 0 ≤ B)
    (h₂ : DerivBound ρ 2 P B) : DerivBound ρ 1 P (B * (2 * convexExpMass ρ)) := by
  intro φ ys
  have ht := segment_taylor (n := 0) hP (by decide : 1 + (0 + 1) ≤ 2) ys φ
  have hz : derivEntry 1 P 0 ys = 0 := even_entry_odd_zero hP (by decide) he (by decide) ys
  have hzero : (↑(0 : ℕ).factorial : ℝ)⁻¹ * segmentJet P ys φ 0 0 = 0 := by
    simp only [segmentJet, segmentIndices, Fintype.sum_unique, prod_of_isEmpty, one_mul,
      Nat.factorial_zero, Nat.cast_one, inv_one, Nat.add_zero, zero_smul, hz]
  rw [sum_range_one, hzero, sub_zero] at ht
  rw [ht]
  simpa only [Nat.cast_zero, zero_add, pow_one] using
    segment_remainder_bound (n := 0) hP (by decide : 1 + (0 + 1) ≤ 2) hρ hB h₂ ys φ

private theorem mass_as_siteEnergy :
    massQuad b m N ν t = siteEnergy (refInvDerivT b m N ν t) (fun _ => 0) := by
  funext φ
  simp only [massQuad, siteEnergy, sum_const_zero, add_zero]
  ring

private theorem mass_smooth : ContDiff ℝ ∞ (massQuad b m N ν t) := by
  rw [mass_as_siteEnergy]
  exact siteEnergy_contDiff _ contDiff_const

private theorem mass_even (φ : TorusField N) : massQuad b m N ν t (-φ) = massQuad b m N ν t φ := by
  simp only [massQuad, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

private theorem mass_two (hA : (refInvDerivT b m N ν t).IsSymm) (φ : TorusField N)
    (ys : Fin 2 → TorusSite N) :
    derivEntry 2 (massQuad b m N ν t) φ ys = refInvDerivT b m N ν t (ys 0) (ys 1) := by
  rw [derivEntry, mass_as_siteEnergy, siteEnergy_second _ contDiff_const]
  simp only [iteratedDeriv_const, Nat.succ_ne_zero, ite_false, zero_mul, sum_const_zero, add_zero,
    mulVec_single_one, single_dotProduct, one_mul, col_apply]
  rw [show refInvDerivT b m N ν t (ys 1) (ys 0) = refInvDerivT b m N ν t (ys 0) (ys 1)
    from hA.apply _ _]
  ring

private theorem mass_high {k : ℕ} (hk : 3 ≤ k) (φ : TorusField N) (ys : Fin k → TorusSite N) :
    derivEntry k (massQuad b m N ν t) φ ys = 0 := by
  rw [derivEntry, mass_as_siteEnergy, siteEnergy_iteratedFDeriv _ contDiff_const hk]
  simp

private theorem mass_bound_two {c D : ℝ} (hS : (refInvDerivT b m N ν t).IsSymm)
    (hρ : ρ ≤ c) (hD : 0 ≤ D)
    (hd : ∀ x y, |refInvDerivT b m N ν t x y| ≤ D * Real.exp (-c * torusDist x y)) :
    DerivBound ρ 2 (massQuad b m N ν t) D := by
  intro φ ys
  rw [mass_two hS]
  refine (hd _ _).trans (mul_le_mul_of_nonneg_left ?_ hD)
  have he := envelope_term ρ ys φ (ys 0) (ys 0)
  rw [Fin.sum_univ_two, coercive_dist_self, zero_add, mul_zero, zero_add] at he
  refine le_trans ?_ he
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hρ)
    (coercive_dist_nonneg _ _))).trans (le_mul_of_one_le_right (Real.exp_nonneg _)
      (Real.one_le_exp (abs_nonneg _)))

private theorem entry_sub {P R : TorusField N → ℝ} {k : ℕ} (hP : ContDiff ℝ k P)
    (hR : ContDiff ℝ k R) (φ : TorusField N) (ys : Fin k → TorusSite N) :
    derivEntry k (fun x => P x - R x) φ ys = derivEntry k P φ ys - derivEntry k R φ ys := by
  change derivEntry k (P - R) φ ys = _
  rw [derivEntry, iteratedFDeriv_sub_apply hP.contDiffAt hR.contDiffAt]
  rfl

private theorem entry_mul {P : TorusField N → ℝ} {k : ℕ} (hP : ContDiff ℝ k P)
    (a : ℝ) (φ : TorusField N) (ys : Fin k → TorusSite N) :
    derivEntry k (fun x => a * P x) φ ys = a * derivEntry k P φ ys := by
  change derivEntry k (a • P) φ ys = _
  rw [derivEntry, iteratedFDeriv_const_smul_apply hP.contDiffAt]
  rfl

private theorem vr_identity (φ : TorusField N) :
    stepVr b m N ν t r g H φ =
      expandRemainder b m N ν t g H φ - ν * r * massQuad b m N ν t φ := by
  simp only [stepVr, expandRemainder, massQuad, mulVec_zero, dotProduct_zero, mul_zero, sub_zero]
  ring

private theorem vr_deriv {k : ℕ} (hk₁ : 1 ≤ k) (hk : k ≤ 8) (hH : ContDiff ℝ 8 H) (φ : TorusField N)
    (ys : Fin k → TorusSite N) :
    derivEntry k (stepVr b m N ν t r g H) φ ys =
      derivEntry k H φ ys - derivEntry k (refQuad b m N ν t) φ ys -
        derivEntry k (quarticPart b m N ν t g) φ ys -
        ν * r * derivEntry k (massQuad b m N ν t) φ ys := by
  have hM : ContDiff ℝ k (massQuad b m N ν t) := mass_smooth.of_le (by simp)
  have hU : ContDiff ℝ k (fun x => ν * r * massQuad b m N ν t x) := hM.const_smul (ν * r)
  rw [funext (vr_identity (b := b) (m := m) (ν := ν) (t := t) (r := r) (g := g) (H := H)),
    entry_sub ((remainder_smooth hH).of_le (by exact_mod_cast hk)) hU,
    entry_mul hM, remainder_entry hH hk₁ hk]

private theorem quartic_even (φ : TorusField N) : quarticPart b m N ν t g (-φ) = quarticPart b m N ν t g φ := by
  simp only [quarticPart, mulVec_neg, Pi.neg_apply, even_two.neg_pow, (by decide : Even 4).neg_pow]

private theorem wick_hessian_mean (hS : (refCov b m N ν t).PosDef) (xs : Fin 2 → TorusSite N) :
    Integrable (fun φ => derivEntry 2 (quarticPart b m N ν t g) φ xs) (refLaw b m N ν t) ∧
      (∫ φ, derivEntry 2 (quarticPart b m N ν t g) φ xs ∂refLaw b m N ν t) = 0 := by
  let μ := refLaw b m N ν t
  let _ : IsProbabilityMeasure μ := refLaw_probability
  let J := condMean b 0 m N ν t
  let S := refCov b m N ν t
  let q (x : TorusSite (b ^ (m - 0) * N)) (φ : TorusField N) :=
    (J *ᵥ φ) x ^ 2 - levelZeroCov b m N ν t x x
  have hh (x : TorusSite (b ^ (m - 0) * N)) :
      Integrable (q x) μ ∧ (∫ φ, q x φ ∂μ) = 0 := by
    obtain ⟨hi, ha⟩ := refLaw_linear_square (d := J x) hS.posSemidef
    change Integrable (fun φ => (J *ᵥ φ) x ^ 2) μ at hi
    have hc : levelZeroCov b m N ν t x x = ∑ y, ∑ z, J x y * S y z * J x z := by
      change (J * S * Jᵀ) x x = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
      exact sum_comm
    refine ⟨hi.sub (integrable_const _), ?_⟩
    change (∫ φ, (J *ᵥ φ) x ^ 2 - levelZeroCov b m N ν t x x ∂μ) = _
    rw [integral_sub hi (integrable_const _)]
    change (∫ φ, (∑ y, J x y * φ y) ^ 2 ∂μ) - _ = _
    rw [ha, integral_const, probReal_univ, one_smul, hc, sub_self]
  simp only [quartic_entry_two]
  change Integrable (fun φ => (3 * ν ^ 2 * g) * ∑ x, (J x (xs 0) * J x (xs 1)) * q x φ) μ ∧ _
  have hi (x : TorusSite (b ^ (m - 0) * N)) :
      Integrable (fun φ => (J x (xs 0) * J x (xs 1)) * q x φ) μ := (hh x).1.const_mul _
  refine ⟨(integrable_finsetSum _ fun x _ => hi x).const_mul _, ?_⟩
  change (∫ φ, (3 * ν ^ 2 * g) * ∑ x, (J x (xs 0) * J x (xs 1)) * q x φ ∂μ) = _
  simp only [integral_const_mul, integral_finsetSum _ (fun x _ => hi x), fun x => (hh x).2,
    mul_zero, sum_const_zero]

private theorem vr_averages {θ ε : ℝ} (hrem : RemainderLE b m N ρ θ t H ν r g ε)
    (hε : 0 ≤ ε) (hS : (refCov b m N ν t).PosDef) (hA : (refInvDerivT b m N ν t).IsSymm) :
    ∀ k, 1 ≤ k → k < 8 → Even k → ∀ ys : Fin k → TorusSite N,
      Integrable (fun φ => derivEntry k (stepVr b m N ν t r g H) φ ys) (refLaw b m N ν t) ∧
        |refAvgDeriv b m N ν t k (stepVr b m N ν t r g H) ys| ≤ ε * env ρ 1 ys := by
  obtain ⟨⟨_, _, hH, _, _, h₂⟩, hν, h₄, h₆, _, _, _⟩ := hrem.1.2.2.2.2
  let V := stepVr b m N ν t r g H
  let μ := refLaw b m N ν t
  let _ : IsProbabilityMeasure μ := refLaw_probability
  intro k hk hk8 hkEven ys
  have hs : k = 2 ∨ k = 4 ∨ k = 6 := by obtain ⟨j, hj⟩ := hkEven; omega
  rcases hs with rfl | rfl | rfl
  · have hys : ![ys 0, ys 1] = ys := by funext i; fin_cases i <;> rfl
    let x := ys 0
    let y := ys 1
    let Q := fun φ => derivEntry 2 (quarticPart b m N ν t g) φ ys
    obtain ⟨hiQ, haQ⟩ := wick_hessian_mean (g := g) hS ys
    change Integrable Q μ at hiQ
    change (∫ φ, Q φ ∂μ) = 0 at haQ
    have hiH := h₂ ν hν ys
    let D := (refCov b m N ν t)⁻¹ x y + ν * r * refInvDerivT b m N ν t x y
    have hiD : Integrable (fun _ : TorusField N => D) μ := integrable_const _
    have hs : (fun φ => derivEntry 2 V φ ys) = fun φ => (derivEntry 2 H φ ys - D) - Q φ := by
      funext φ
      rw [vr_deriv (by decide) (by decide) hH, refQuad_entry_two hS, mass_two hA]
      dsimp only [D, Q, x, y]
      ring
    refine ⟨hs ▸ (hiH.sub hiD).sub hiQ, ?_⟩
    unfold refAvgDeriv
    have hiHD : Integrable (fun φ => derivEntry 2 H φ ys - D) μ := hiH.sub hiD
    rw [hs, integral_sub hiHD hiQ, integral_sub hiH hiD, haQ, integral_const,
      probReal_univ, one_smul, sub_zero]
    have hmean : (∫ φ, derivEntry 2 H φ ys ∂μ) - D = coordF2 b m N t H ν r x y := by
      simp only [coordF2, coordB, refAvgHessian, hessian, Matrix.of_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, D, x, y, hys]
      ring
    rw [hmean]
    have hb := (single_le_sum (f := fun z => Real.exp (ρ * torusDist x z) * |coordF2 b m N t H ν r x z|)
      (fun _ _ => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) (mem_univ y)).trans (hrem.2.1 x)
    have h' := (le_div_iff₀ (Real.exp_pos (ρ * torusDist x y))).mpr (by rwa [mul_comm] :
      |coordF2 b m N t H ν r x y| * Real.exp (ρ * torusDist x y) ≤ ε)
    rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at h'
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ hε)
    simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_two]
    have he := single_le_sum (f := fun z => Real.exp (-ρ * (torusDist z (ys 0) + torusDist z (ys 1))))
      (fun _ _ => Real.exp_nonneg _) (mem_univ x)
    simpa only [x, y, coercive_dist_self, zero_add] using he
  · have hs : (fun φ => derivEntry 4 V φ ys) = fun φ =>
        derivEntry 4 H φ ys - 6 * ν ^ 2 * g * quarticProfile b m N ν t ys := by
      funext φ
      rw [vr_deriv (by decide) (by decide) hH, refQuad_entry_high (by decide : 3 ≤ 4),
        quartic_entry_four, mass_high (by decide : 3 ≤ 4), sub_zero, mul_zero, sub_zero]
    refine ⟨hs ▸ (h₄ ys).sub (integrable_const _), ?_⟩
    unfold refAvgDeriv
    rw [hs, integral_sub (h₄ ys) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact hrem.2.2.1 ys
  · have hs : (fun φ => derivEntry 6 V φ ys) = fun φ => derivEntry 6 H φ ys := by
      funext φ
      rw [vr_deriv (by decide) (by decide) hH, refQuad_entry_high (by decide : 3 ≤ 6), quartic_entry_high (by decide : 4 < 6),
        mass_high (by decide : 3 ≤ 6), sub_zero, sub_zero, mul_zero, sub_zero]
    refine ⟨hs ▸ h₆ ys, ?_⟩
    unfold refAvgDeriv
    rw [hs]
    exact hrem.2.2.2.1 ys

/-- At the rates of Lemma 8.8 the five sizes are uniform in the volume and the level. -/
public theorem energy_bounds (hG : GaussianReference.Stmt) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ L > (0 : ℝ), ∀ (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N],
      3 ≤ b → Odd b → Even N → ∀ (θ t ν r g K' A a : ℝ) (H : TorusField N → ℝ),
      0 < g → 0 < K' → K' * g ≤ 1 → 0 ≤ A → a ≤ A * g → |r| ≤ K' * g ^ 2 + a →
      RemainderLE b m N ρ θ t H ν r g (K' * g ^ 2) →
      ∀ i ∈ ({1, 2} : Finset ℕ),
        DerivBound ρ i (massQuad b m N ν t) L ∧
        DerivBound ρ i (fun φ => ν * r * massQuad b m N ν t φ) (L * |r|) ∧
        DerivBound ρ i (quarticPart b m N ν t g) (L * g) ∧
        DerivBound ρ i (stepVr b m N ν t r g H) (L * K' * g ^ 2) ∧
        DerivBound ρ i (stepV b m N ν t H) ((L * (A + 3)) * g) := by
  obtain ⟨c, hc, D, hD, href⟩ := hG
  obtain ⟨B, hB, hquartic⟩ := quartic_hessian_bound c D hc hD
  filter_upwards [Ioo_mem_nhdsGT (show 0 < c / 4 by positivity)] with ρ hρ
  let E := 2 * Real.exp (D / 2)
  obtain ⟨V, hV, hdesc⟩ := derivatives_of_averages hρ.1 zero_le_one (show 0 ≤ E by positivity)
  let J := 1 + 2 * convexExpMass ρ
  have hJ : 0 < J := by dsimp [J]; linarith only [convexExpMass_pos hρ.1]
  let L := 2 * D * J + B * J + V
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro b _ m N _ hb ho he θ t ν r g K' A a H hg hK' hsmall hA ha hr hrem
  have hcoord := hrem.1.2.2.2.2
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hcoord.1.1.1, hcoord.1.1.2.trans (hrem.1.2.2.2.1.trans (by norm_num))⟩
  obtain ⟨hpd, _, _, _, _, hdecay, hprofile, hcov, _, hT, _⟩ :=
    (href b hb ho).1 N he m ν hcoord.2.1 t ht
  have hC (x y : TorusSite N) : |refCov b m N ν t x y| ≤ D :=
    (hcov hcoord.1.2.1 x y).trans
      (div_le_self hD.le (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))))
  have hP (x : TorusSite (b ^ (m - 0) * N)) (y : TorusSite N) :
      |condMean b 0 m N ν t x y| ≤ D * ((b : ℝ) ^ (m - 0))⁻¹ *
        Real.exp (-c * torusDist x (scaleSite (b ^ (m - 0)) y) / (b : ℝ) ^ (m - 0)) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => abs_nonneg _))).trans (hprofile 0 (Nat.zero_le m) x y))
  have hmass (x y : TorusSite N) : |refInvDerivT b m N ν t x y| ≤ D * Real.exp (-c * torusDist x y) :=
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (hdecay x y)
  have hS : (refInvDerivT b m N ν t).IsSymm := by
    unfold Matrix.IsSymm
    ext x y
    simp only [Matrix.transpose_apply, refInvDerivT, Matrix.of_apply, (hT x y).deriv, (hT y x).deriv, Matrix.mul_apply,
      Matrix.transpose_apply, mul_comm (condMean b 0 m N ν t _ x) (condMean b 0 m N ν t _ y)]
  have hm₂ := mass_bound_two hS (show ρ ≤ c by linarith only [hc, hρ.2]) hD.le hmass
  have hq₂ : DerivBound ρ 2 (quarticPart b m N ν t g) (B * g) :=
    hquartic b m N ν t g ρ hcoord.2.1 hg.le hρ.1 hρ.2.le hC hP
  have hm₁ := first_from_second (mass_smooth.of_le (by simp)) mass_even hρ.1 hD.le hm₂
  have hq₁ := first_from_second (quartic_smooth.of_le (by simp)) quartic_even hρ.1 (mul_nonneg hB.le hg.le) hq₂
  let μ := refLaw b m N ν t
  let _ : IsProbabilityMeasure μ := refLaw_probability
  have hexp (x : TorusSite N) : Integrable (fun φ => Real.exp |φ x|) μ ∧
      (∫ φ, Real.exp |φ x| ∂μ) ≤ E := by
    simpa only [one_mul, one_pow, mul_one, E] using
      refLaw_exp_abs hpd.posSemidef (fun y => (le_abs_self _).trans (hC y y)) x 1
  have hH := hcoord.1.2.2.1
  let R := stepVr b m N ν t r g H
  let ε := K' * g ^ 2
  have hε : 0 ≤ ε := mul_nonneg hK'.le (sq_nonneg _)
  have hR : ContDiff ℝ 8 R := by
    change ContDiff ℝ 8 (stepVr b m N ν t r g H)
    rw [funext (vr_identity (b := b) (m := m) (ν := ν) (t := t) (r := r) (g := g) (H := H))]
    exact (remainder_smooth hH).sub ((mass_smooth.of_le (by simp)).const_smul (ν * r))
  have hEven (φ : TorusField N) : R (-φ) = R φ := by
    simp only [R, vr_identity, remainder_even hcoord.1.2.2.2.1, mass_even]
  have htop : DerivBound ρ 8 R ε := by
    intro φ ys
    change |derivEntry 8 (stepVr b m N ν t r g H) φ ys| ≤ _
    rw [vr_deriv (by decide) (by decide) hH, refQuad_entry_high (by decide : 3 ≤ 8), quartic_entry_high (by decide : 4 < 8),
      mass_high (by decide : 3 ≤ 8), sub_zero, sub_zero, mul_zero, sub_zero]
    exact hrem.2.2.2.2 φ ys
  have havg k hk hk8 heven ys := vr_averages hrem hε hpd hS k hk hk8 heven ys
  have hrv := hdesc N μ (fun x => (hexp x).1) (fun x => (hexp x).2) R hR hEven ε hε htop
    (fun k hk hk8 heven ys => by simpa only [one_mul, refAvgDeriv, R, μ, ε] using havg k hk hk8 heven ys)
  have hJ1 : 1 ≤ J := by dsimp [J]; linarith only [convexExpMass_pos hρ.1]
  have hBJ : 0 ≤ B * J := mul_nonneg hB.le hJ.le
  have hDJ : 0 ≤ D * J := mul_nonneg hD.le hJ.le
  have h2D : 2 * (D * J) ≤ L := by dsimp [L]; linarith only [hBJ, hV]
  have hBL : B * J ≤ L := by dsimp [L]; linarith only [hDJ, hV]
  have hVL : V ≤ L := by dsimp [L]; linarith only [hDJ, hBJ]
  intro i hi
  have hi' : i = 1 ∨ i = 2 := by simpa using hi
  have hmJ : D * (2 * convexExpMass ρ) ≤ D * J :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hD.le
  have hqJ : B * g * (2 * convexExpMass ρ) ≤ L * g := by
    rw [mul_right_comm B g]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB.le).trans hBL) hg.le
  have hmi : DerivBound ρ i (massQuad b m N ν t) (D * J) := by
    intro φ ys
    rcases hi' with rfl | rfl
    · exact (hm₁ φ ys).trans (mul_le_mul_of_nonneg_right hmJ (envelope_nonneg ρ ys φ))
    · exact (hm₂ φ ys).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD.le hJ1)
        (envelope_nonneg ρ ys φ))
  have hqi : DerivBound ρ i (quarticPart b m N ν t g) (L * g) := by
    intro φ ys
    rcases hi' with rfl | rfl
    · exact (hq₁ φ ys).trans (mul_le_mul_of_nonneg_right hqJ (envelope_nonneg ρ ys φ))
    · exact (hq₂ φ ys).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right hB.le hJ1).trans hBL) hg.le)
        (envelope_nonneg ρ ys φ))
  have hri : DerivBound ρ i R (L * K' * g ^ 2) := by
    intro φ ys
    refine (hrv i (by omega) (by omega) φ ys).trans (mul_le_mul_of_nonneg_right ?_ (envelope_nonneg ρ ys φ))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hVL hε
  have hscaled : DerivBound ρ i (fun φ => ν * r * massQuad b m N ν t φ) (L * |r|) := by
    intro φ ys
    rw [entry_mul (mass_smooth.of_le (by simp)), abs_mul, abs_mul,
      abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hcoord.2.1.1)]
    have hν : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hcoord.2.1.1
    refine (mul_le_mul_of_nonneg_left (hmi φ ys) (mul_nonneg hν (abs_nonneg _))).trans ?_
    rw [← mul_assoc, mul_right_comm ν |r|]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (envelope_nonneg ρ ys φ)
    exact (mul_le_mul_of_nonneg_right hcoord.2.1.2 hDJ).trans h2D
  refine ⟨fun φ ys => (hmi φ ys).trans (mul_le_mul_of_nonneg_right (by linarith only [h2D, hDJ])
    (envelope_nonneg ρ ys φ)), hscaled, hqi, hri, ?_⟩
  intro φ ys
  have hQ : ContDiff ℝ i (quarticPart b m N ν t g) := quartic_smooth.of_le (by simp)
  have hM : ContDiff ℝ i (fun x => ν * r * massQuad b m N ν t x) :=
    (mass_smooth.of_le (by simp)).const_smul (ν * r)
  have hRi : ContDiff ℝ i R := hR.of_le (by exact_mod_cast (show i ≤ 8 by omega))
  have hv : stepV b m N ν t H = fun x => R x + quarticPart b m N ν t g x +
      ν * r * massQuad b m N ν t x := by
    funext x
    simp only [stepV, R, vr_identity, expandRemainder]
    ring
  rw [hv]
  have hentry : derivEntry i (fun x => R x + quarticPart b m N ν t g x +
      ν * r * massQuad b m N ν t x) φ ys =
      derivEntry i R φ ys + derivEntry i (quarticPart b m N ν t g) φ ys +
        derivEntry i (fun x => ν * r * massQuad b m N ν t x) φ ys := by
    unfold derivEntry
    rw [fun_iteratedFDeriv_add_apply (hRi.add hQ).contDiffAt hM.contDiffAt,
      _root_.add_apply, fun_iteratedFDeriv_add_apply hRi.contDiffAt hQ.contDiffAt,
      _root_.add_apply]
  rw [hentry]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add (hri φ ys) (hqi φ ys)))
    (hscaled φ ys)).trans ?_)
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (envelope_nonneg ρ ys φ)
  have hh : K' * g ^ 2 ≤ g := by nlinarith only [mul_le_mul_of_nonneg_right hsmall hg.le]
  have hrr : |r| ≤ (A + 1) * g := by linarith only [hr, ha, hh]
  nlinarith only [mul_le_mul_of_nonneg_left hh hL.le, mul_le_mul_of_nonneg_left hrr hL.le]

end Phi44.Proofs.Cumbd
