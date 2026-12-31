module

public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.ResponseIdentities
import Phi44.Proofs.S1314.TwoGrad.Band
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Comparing corrector means at two lengths

Line 5216 follows by summing susceptibility increments across
the intervening bands, and retaining the finite-depth error.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

/-- The reciprocal response coefficient increases by at most
the sum of the bandwise squared coupling bounds. -/
public theorem response_alpha_telescope (hUp : ResponseUpToWavelength.Stmt)
    (hComp : ResponseComparison.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ (n d : ℕ), n + d ≤ M →
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G →
      let α := fun r => responseCoeff (T.gibbs M) (wave 0) (Z r)
      1 ≤ α (D.ell n) ∧ α (D.ell n) ≤ α (D.ell (n + d)) ∧
        ∀ K : ℝ, (∀ l < d, |T.coup M (n + l)| ≤ K) →
          α (D.ell (n + d)) - α (D.ell n) ≤ C * d * K ^ 2 := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and hUp hComp)
  intro D hData
  obtain ⟨⟨Cu,hCu,hUp⟩, _,_,hComp⟩ := hData
  have hb : (0 : ℝ) < D.b := by exact_mod_cast D.b_pos
  have hb₁ : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
  have hmono : Monotone D.ell := pow_right_mono₀ hb₁
  let C := ((D.b : ℝ) ^ 2 - 1) * Cu ^ 2 + 1
  have hnon : 0 ≤ (D.b : ℝ) ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hb₁)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  filter_upwards [hUp,hComp] with g hUp hComp
  intro T M hM n d hd A Z G hResp α
  have ho : omegaSymbol (torusMomentum (0 : TorusSite (D.side M))) = 0 := by
    simp [omegaSymbol, torusMomentum]
  have hcomp (r s : ℝ) (hs : 0 < s) (hsr : s ≤ r) :=
    hComp T M hM 0 A Z G hResp r s hs hsr
  refine ⟨(hcomp _ _ (pow_pos hb n) le_rfl).2.2.2.2.2.1,
     (hcomp _ _ (pow_pos hb n) (hmono (Nat.le_add_right n d))).2.2.2.1, ?_⟩
  intro K hK
  have hstep (l : ℕ) (hl : l < d) :
      α (D.ell (n + l + 1)) - α (D.ell (n + l)) ≤ ((D.b : ℝ) ^ 2 - 1) * Cu ^ 2 * K ^ 2 := by
    let j := n + l
    have hj : j ≤ M := by dsimp only [j]; omega
    have hω : omegaSymbol (torusMomentum (0 : TorusSite (D.side M))) ≤ (((D.b : ℝ) ^ j) ^ 2)⁻¹ := by
      rw [ho]
      positivity
    have hcb := (hUp T M hM j hj 0 hω A Z G hResp).2.1 _ ⟨le_rfl, hmono (Nat.le_succ j)⟩
    have h := band_increment_le (pow_pos hb j) (hmono (Nat.le_succ j))
      (b := (D.b : ℝ)) (by simp only [TunedSetup.ell, pow_succ, mul_comm (D.b : ℝ)]; exact le_rfl)
      hcb.1 (hcomp _ _ (pow_pos hb j) (hmono (Nat.le_succ j))).2.2.2.2.1
    refine h.trans ?_
    rw [mul_pow, mul_assoc]
    have hsq : T.coup M j ^ 2 ≤ K ^ 2 := (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (hK l hl) 2)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg Cu)) hnon
  let B := ((D.b : ℝ)^2 - 1) * Cu ^ 2 * K ^ 2
  have hs (l : ℕ) (hl : l ≤ d) :
      α (D.ell (n + l)) - α (D.ell n) ≤ (l : ℝ) * B := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hnext := hstep l (by omega)
      have hprev := ih (by omega)
      rw [← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
      linarith only [hnext,hprev]
  refine (hs d le_rfl).trans ?_
  dsimp only [B,C]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg K)]

/-- The means of the correctors are reciprocals of the positive
coefficients (e.Ncolumn). Their difference is bounded by the
difference of those coefficients. -/
public theorem corrector_mean_gap {α β s t n : ℝ}
    (hα : 1 ≤ α) (hβ : α ≤ β) (hn : 0 ≤ n) (hst : s ^ 2 ≤ t ^ 2) :
    0 ≤ (α + s ^ 2 * n)⁻¹ - (β + t ^ 2 * n)⁻¹ ∧
    (α + s ^ 2 * n)⁻¹ - (β + t ^ 2 * n)⁻¹ ≤ β - α + t ^ 2 * n := by
  let A := α + s ^ 2 * n
  let B := β + t ^ 2 * n
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity) |>.trans' hα
  have hAB : A ≤ B := add_le_add hβ (mul_le_mul_of_nonneg_right hst hn)
  have hB := hA.trans hAB
  change 0 ≤ A⁻¹ - B⁻¹ ∧ A⁻¹ - B⁻¹ ≤ _
  refine ⟨sub_nonneg.mpr (inv_anti₀ (zero_lt_one.trans_le hA) hAB), ?_⟩
  have h₀ := zero_lt_one.trans_le hA
  have h₁ := zero_lt_one.trans_le hB
  have hP : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA hB
  have he : A⁻¹ - B⁻¹ = (B - A) / (A * B) := by field_simp
  rw [he]
  refine (div_le_self (sub_nonneg.mpr hAB) hP).trans ?_
  dsimp only [A, B]
  linarith only [mul_nonneg (sq_nonneg s) hn]

end Phi44.Proofs.TwoGrad
