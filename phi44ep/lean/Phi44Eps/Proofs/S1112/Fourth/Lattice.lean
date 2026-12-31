module

public import Phi44Eps.Statements.S1112.ScalingStatements
public import Phi44Eps.Statements.S8.BlockSpin
public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Phi44Eps.Proofs.S1112.Moments.Kernel
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeInequalities.Passage

/-!
# The fourth cumulant of averages of the field, as sums over the lattice

Paper `paper/phi44eps.tex`, lines 3853 and 4224. The fourth cumulant of `Φ_R(q₁),…,Φ_R(q₄)` is minus the sum over four sites of the weights `∏ᵢ qᵢ^R(xᵢ)` and the signed cumulants of the
spins. So it is compared with that of the block spin of side `2aR`: two laws whose signed cumulants are ordered (`cumulant_sub_le`), and a function that is at least one on the unit cube
(`blockQuartic_le_cumulant`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ScalingFour

variable {ε a R : ℝ} {μ ν : Measure Field}

theorem cumulant_linearSum (hμ : HasExpMoments μ) (S : Finset Site) (u : Fin 4 → Site → ℝ) :
    jointCumulant μ (fun i φ => linearSum S (u i) φ) = -∑ c : Fin 4 → S, (∏ i, u i (c i)) * signedCumulant μ fun i => (c i : Site) := by
  have := hμ.1
  have h := (jointCumulantMultilinear Field μ (Fin 4) S (fun i k => u i k) (fun _ k φ => φ k) fun c T => FreeInequalities.integrable_prod hμ T fun i => (c i : Site)).2
  have he : (fun (i : Fin 4) (φ : Field) => ∑ k : S, u i k * φ k) = fun i φ => linearSum S (u i) φ := by
    funext i φ
    exact sum_coe_sort S fun x => u i x * φ x
  rw [he] at h
  rw [h, ← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp [signedCumulant]

/-- `Φ_R(f)` is a sum over the block of side `2aR`. -/
theorem rescaledField_eq_block (hR : 0 < R) {f : Space → ℝ} (hf : SupportedInCube a f) (φ : Field) :
    rescaledField ε R f φ = linearSum (supBall (2 * a * R / 2)) (unitSource ε R f) φ := by
  rw [rescaledField, fieldPairing, linearSum]
  refine tsum_eq_sum fun x hx => ?_
  rw [mem_supBall, not_le, siteSupNorm] at hx
  obtain ⟨k, hk⟩ : ∃ k, a * R < |(x k : ℝ)| := by
    by_contra hn
    push Not at hn
    have h0 : 0 ≤ a * R := (abs_nonneg _).trans (hn 0)
    have h1 : ‖x‖ ≤ a * R := (pi_norm_le_iff_of_nonneg h0).2 fun k => by simpa [Int.norm_eq_abs] using hn k
    linarith
  have e : scaledSite R x k = R⁻¹ * (x k : ℝ) := by simp [scaledSite, siteToSpace]
  rw [unitSource, hf (scaledSite R x) ⟨k, ?_⟩, mul_zero, zero_mul]
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_eq_div, lt_div_iff₀ hR]
  exact hk

theorem cumulant_rescaled (hμ : HasExpMoments μ) (hR : 0 < R) {q : Fin 4 → Space → ℝ} (hq : ∀ i, SupportedInCube a (q i)) :
    jointCumulant μ (fun i φ => rescaledField ε R (q i) φ) =
      -∑ c : Fin 4 → supBall (2 * a * R / 2), (∏ i, unitSource ε R (q i) (c i)) * signedCumulant μ fun i => (c i : Site) := by
  rw [← cumulant_linearSum hμ]
  congr 1
  funext i φ
  exact rescaledField_eq_block hR (hq i) φ

theorem blockQuartic_sum (hμ : HasExpMoments μ) :
    blockQuartic ε R μ = (R ^ (-((3 + alphaExp ε) / 2))) ^ 4 * ∑ c : Fin 4 → supBall (R / 2), signedCumulant μ fun i => (c i : Site) := by
  have h := cumulant_linearSum hμ (supBall (R / 2)) fun _ _ => R ^ (-((3 + alphaExp ε) / 2))
  have he : (fun (_ : Fin 4) (φ : Field) => linearSum (supBall (R / 2)) (fun _ => R ^ (-((3 + alphaExp ε) / 2))) φ) = fun _ => blockSpin ε R := by
    funext _ φ
    rw [linearSum, blockSpin, mul_sum]
  rw [he] at h
  rw [blockQuartic, h, neg_neg, mul_sum]
  simp

/-- The weights of the average against those of the block spin of side `2aR`. -/
private theorem weight_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (ha : 1 ≤ a) (hR : 0 < R) {q : Fin 4 → Space → ℝ} (hM : ∀ i x, |q i x| ≤ a) (c : Fin 4 → Site) :
    |∏ i, unitSource ε R (q i) (c i)| ≤ a ^ 4 * (2 * a) ^ 10 * ((2 * a * R) ^ (-((3 + alphaExp ε) / 2))) ^ 4 := by
  obtain ⟨h1, h2⟩ := ScalingMoments.alphaExp_mem hε
  have h2a : 1 ≤ 2 * a := by linarith
  have h2a0 : 0 < 2 * a := by linarith
  have e : (R ^ (-((3 + alphaExp ε) / 2))) ^ 4 ≤ (2 * a) ^ 10 * ((2 * a * R) ^ (-((3 + alphaExp ε) / 2))) ^ 4 := by
    rw [Real.mul_rpow h2a0.le hR.le, mul_pow ((2 * a) ^ (-((3 + alphaExp ε) / 2))), ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [← Real.rpow_natCast (2 * a) 10, ← Real.rpow_natCast ((2 * a) ^ (-((3 + alphaExp ε) / 2))) 4, ← Real.rpow_mul h2a0.le, ← Real.rpow_add h2a0]
    refine Real.one_le_rpow h2a ?_
    push_cast
    linarith
  rw [abs_prod]
  calc ∏ i, |unitSource ε R (q i) (c i)| ≤ ∏ _i : Fin 4, a * R ^ (-((3 + alphaExp ε) / 2)) := by
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        rw [unitSource, abs_mul, abs_of_nonneg (Real.rpow_nonneg hR.le _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM i _) (Real.rpow_nonneg hR.le _)
    _ = a ^ 4 * (R ^ (-((3 + alphaExp ε) / 2))) ^ 4 := by simp [mul_pow]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left e (by positivity)

/-- Line 4224: the difference of two cumulants of averages is bounded by that of the block spin of side `2aR`. -/
theorem cumulant_sub_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hμ : HasExpMoments μ) (hν : HasExpMoments ν) (hle : ∀ x : Fin 4 → Site, signedCumulant ν x ≤ signedCumulant μ x)
    (ha : 1 ≤ a) (hR : 0 < R) {q : Fin 4 → Space → ℝ} (hq : ∀ i, SupportedInCube a (q i)) (hM : ∀ i x, |q i x| ≤ a) :
    |jointCumulant μ (fun i φ => rescaledField ε R (q i) φ) - jointCumulant ν (fun i φ => rescaledField ε R (q i) φ)| ≤
      a ^ 4 * (2 * a) ^ 10 * (blockQuartic ε (2 * a * R) μ - blockQuartic ε (2 * a * R) ν) := by
  rw [cumulant_rescaled hμ hR hq, cumulant_rescaled hν hR hq, blockQuartic_sum hμ, blockQuartic_sum hν, ← mul_sub, neg_sub_neg, ← sum_sub_distrib, ← sum_sub_distrib]
  rw [← mul_assoc, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle _))]
  exact mul_le_mul_of_nonneg_right (weight_le hε ha hR hM fun i => (c i : Site)) (sub_nonneg.2 (hle _))

/-- Line 3853: a function `f ≥ 0` with `f ≥ 1` on the unit cube has at least the fourth cumulant of the block spin. -/
theorem blockQuartic_le_cumulant (hμ : HasExpMoments μ) (h0 : ∀ x : Fin 4 → Site, 0 ≤ signedCumulant μ x) (ha : 1 ≤ a) (hR : 0 < R) {f : Space → ℝ} (hf : SupportedInCube a f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x : Space, (∀ k, |x k| ≤ 1 / 2) → 1 ≤ f x) :
    blockQuartic ε R μ ≤ -jointCumulant μ fun _ : Fin 4 => rescaledField ε R f := by
  classical
  have hsub : supBall (R / 2) ⊆ supBall (2 * a * R / 2) := fun x hx => by
    rw [mem_supBall] at hx ⊢
    nlinarith
  let w : Site → ℝ := fun x => if x ∈ supBall (R / 2) then R ^ (-((3 + alphaExp ε) / 2)) else 0
  have h1 := cumulant_linearSum hμ (supBall (2 * a * R / 2)) fun _ => w
  have he : (fun (_ : Fin 4) (φ : Field) => linearSum (supBall (2 * a * R / 2)) w φ) = fun _ => blockSpin ε R := by
    funext _ φ
    rw [linearSum, blockSpin, mul_sum, ← sum_subset hsub fun x _ hx => by simp [w, hx]]
    exact sum_congr rfl fun x hx => by simp [w, hx]
  rw [he] at h1
  have h2 := cumulant_rescaled (ε := ε) hμ hR (q := fun _ => f) fun _ => hf
  rw [blockQuartic, h1, show (fun _ : Fin 4 => rescaledField ε R f) = fun (_ : Fin 4) φ => rescaledField ε R f φ from rfl, h2, neg_neg, neg_neg]
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_) (h0 _)
  · dsimp only [w]
    split_ifs
    · exact Real.rpow_nonneg hR.le _
    · exact le_rfl
  · dsimp only [w]
    split_ifs with h
    · refine le_mul_of_one_le_right (Real.rpow_nonneg hR.le _) (hf1 _ fun k => ?_)
      have e : scaledSite R (c i : Site) k = R⁻¹ * ((c i : Site) k : ℝ) := by simp [scaledSite, siteToSpace]
      rw [e, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR]
      have h3 : ‖(c i : Site) k‖ ≤ siteSupNorm (c i : Site) := norm_le_pi_norm (c i : Site) k
      rw [Int.norm_eq_abs] at h3
      have h4 := mem_supBall.1 h
      linarith
    · exact mul_nonneg (Real.rpow_nonneg hR.le _) (hf0 _)

end Phi44Eps.Proofs.ScalingFour
