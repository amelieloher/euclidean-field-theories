module

public import Phi44.Proofs.S8a.JContract2.Fourier
public import Phi44.Proofs.S8a.JContract2.LiftSymbol
public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.Foundations.S7.RefZ4.LinkRows
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Phi44.Proofs.S7.Ref.AliasMass
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.S8a.Symbols.Dispersion
import Phi44.Proofs.S7.RefZ4Kernels.MassLimit

/-!
# The uniform entrywise estimate from the contracted symbol

The two covariance factors are compensated by the fourth-order remainder.
This gives the uniformly small entrywise estimate of lines 1991–1995.
-/

open Matrix Finset Complex
open scoped Matrix

namespace Phi44.Proofs.JContract2

variable {b M N : ℕ} [NeZero b] [NeZero M] [NeZero N]

/-- The multiplier of the two-index contraction, at a real coarse momentum. -/
@[expose] public noncomputable def contractSymbol (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (q : Fin 4 → ℝ) : ℝ :=
  ((b : ℝ)^2)⁻¹ * (refSymbol b (m + 1) ν ((b : ℝ)^2 * t) q)⁻¹ ^ 2 *
    ∑ k : Fin 4 → Fin b, aliasF b q k^2 *
      (refSymbol b m ν t (aliasMomentum b q k)^2 * liftSymbol F (aliasMomentum b q k))

/-- The coarse eigenvalues are the samples of the real multiplier. -/
public theorem contract_symbol_wave (h2 : GaussianReference.alias.Stmt) (h4 : ReferenceChain.Stmt)
    (h6 : TorusFourier.Stmt) (h7 : BlockAverage.adjointPlaneWave.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hM : Even M) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (j : TorusSite M) :
    let J := refJ b m M ν t
    (Jᵀ * liftPeriod (b * M) F * J).map ofRealHom *ᵥ formWave j =
      (contractSymbol b m ν t F (torusMomentum j) : ℂ) • formWave j := by
  dsimp only
  rw [contraction_wave h2 h4 h6 h7 hb ho hM m hν ht _ _ (lift_period_wave F)]
  congr 1
  simp only [contractSymbol, linkAmplitude, ofReal_sum, ofReal_mul, ofReal_pow, ofReal_inv, ofReal_natCast,
    profileAliasIndex_momentum, Finset.mul_sum]
  have hb₀ : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  exact sum_congr rfl fun _ _ => by field_simp

/-- Each real phase in the fundamental positive cube can be moved into the
centered momentum box by an integral multiple of (2π). -/
private theorem center_momentum {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 2 * Real.pi) :
    ∃ (q : Fin 4 → ℝ) (v : Site), q ∈ momentumBox ∧ p = fun i => q i + 2 * Real.pi * (v i : ℝ) := by
  let v : Site := fun i => if p i ≤ Real.pi then 0 else 1
  let q : Fin 4 → ℝ := fun i => p i - 2 * Real.pi * (v i : ℝ)
  refine ⟨q, v, fun i _ => ?_, funext fun i => ?_⟩
  · have H := hp i
    change -Real.pi ≤ q i ∧ q i ≤ Real.pi
    by_cases h : p i ≤ Real.pi
    · simp only [q, v, h, ite_true, Int.cast_zero, mul_zero, sub_zero, and_true]
      linarith only [H.1, Real.pi_pos]
    · simp only [q, v, h, ite_false, Int.cast_one, mul_one]
      constructor <;> linarith only [H.2, lt_of_not_ge h, Real.pi_pos]
  · dsimp [q]
    ring

/-- All fine aliases of a momentum in the positive fundamental cube are in that cube. -/
public theorem alias_in_cube (q : Fin 4 → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 2 * Real.pi)
    (k : Fin 4 → Fin b) (i : Fin 4) :
    0 ≤ aliasMomentum b q k i ∧ aliasMomentum b q k i ≤ 2 * Real.pi := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hk : (k i : ℕ) + 1 ≤ b := (k i).isLt
  have hk' : (k i : ℝ) + 1 ≤ b := by exact_mod_cast hk
  unfold aliasMomentum
  refine ⟨div_nonneg (by obtain ⟨h, _⟩ := hq i; positivity) hb.le, (div_le_iff₀ hb).mpr ?_⟩
  linarith only [(hq i).2, mul_le_mul_of_nonneg_left hk' (show 0 ≤ 2 * Real.pi by positivity)]

/-- A torus momentum lies in the positive fundamental cube. -/
private theorem grid_in_cube (j : TorusSite M) (i : Fin 4) :
    0 ≤ torusMomentum j i ∧ torusMomentum j i ≤ 2 * Real.pi := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  have hj : ((j i).val : ℝ) ≤ M := by exact_mod_cast (j i).val_lt.le
  exact ⟨by unfold torusMomentum; positivity,
    (div_le_iff₀ hM).mpr (mul_le_mul_of_nonneg_left hj (by positivity))⟩

/-- The compensated covariance multiplier, uniformly on the fundamental cube. -/
public theorem compensated_bound (ho : Odd b) (m : ℕ) {ν t C r ε : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (_hC : 0 ≤ C) (hr : 0 < r)
    (hcov : ∀ q ∈ momentumBox, refSymbol b m ν t q ≤ C / ((∑ i, q i ^ 2) + t))
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (hs : MatrixLatticeSymmetric F)
    (h0 : matrixTotal F = 0) (h2 : secondMoment F = 0)
    (hF : ∑ y, Real.exp (r * torusDist 0 y) * |F 0 y| ≤ ε)
    (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 2 * Real.pi) :
    |refSymbol b m ν t p ^ 2 * liftSymbol F p| ≤ (24 / r^4 * C^2) * ε := by
  obtain ⟨q, v, hq, rfl⟩ := center_momentum hp
  rw [referenceChain_refSymbolTranslate b ho, lift_symbol_translate, abs_mul, abs_of_nonneg (sq_nonneg _)]
  let d := ∑ i, q i^2
  have hd : 0 ≤ d := sum_nonneg fun _ _ => sq_nonneg _
  have hcov' : refSymbol b m ν t q ^ 2 ≤ (C / (d + t))^2 :=
    pow_le_pow_left₀ (refZ4_cov_pos m hν ht q).le (hcov q hq) _
  calc
    _ ≤ (C / (d + t))^2 * ((24 / r^4) * ε * d^2) :=
      mul_le_mul hcov' ((lift_min F hs h0 h2 hr hF q).trans (min_le_right _ _)) (abs_nonneg _) (sq_nonneg _)
    _ = (24 / r^4 * C^2 * ε) * (d / (d + t))^2 := by ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right (mul_nonneg (by positivity) (show 0 ≤ ε from
        (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans hF))
      exact pow_le_one₀ (div_nonneg hd (add_pos_of_nonneg_of_pos hd ht).le)
        ((div_le_iff₀ (add_pos_of_nonneg_of_pos hd ht)).mpr (by linarith only [ht]))

/-- A completed Gaussian averaging step adds a unit covariance. -/
private theorem coarse_precision_le_one (ho : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (q : Fin 4 → ℝ) :
    (refSymbol b (m + 1) ν ((b : ℝ)^2 * t) q)⁻¹ ≤ 1 := by
  have hb : (0 : ℝ) < (b : ℝ)^2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
  have h : (b : ℝ)^2 ≤ linkDenom b m ν t q := by
    unfold linkDenom
    exact le_add_of_nonneg_right (sum_nonneg fun k _ =>
      mul_nonneg (sq_nonneg _) (refZ4_cov_pos m hν ht _).le)
  rw [referenceChain_linkDenom b ho] at h
  exact inv_le_one_of_one_le₀ (le_of_mul_le_mul_left (by simpa only [mul_one] using h) hb)

/-- The entrywise (b^{-2}) estimate of line 1995. -/
public theorem spectral_entry_bound
    (h2 : GaussianReference.alias.Stmt) (h4 : ReferenceChain.Stmt)
    (h6 : TorusFourier.Stmt) (h7 : BlockAverage.adjointPlaneWave.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hM : Even M) (m : ℕ) {ν t C r ε : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (hC : 0 ≤ C) (hr : 0 < r)
    (hcov : ∀ q ∈ momentumBox, refSymbol b m ν t q ≤ C / ((∑ i, q i ^ 2) + t))
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (hs : MatrixLatticeSymmetric F)
    (h0 : matrixTotal F = 0) (h2' : secondMoment F = 0)
    (hF : ∑ y, Real.exp (r * torusDist 0 y) * |F 0 y| ≤ ε) (x y : TorusSite M) :
    let J := refJ b m M ν t
    |(Jᵀ * liftPeriod (b * M) F * J) x y| ≤
      (24 / r^4 * C^2) * ((b : ℝ)^2)⁻¹ * ε := by
  intro J
  let L := 24 / r^4 * C^2
  let G := Jᵀ * liftPeriod (b * M) F * J
  have hν' : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hε := (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans hF
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB (j : TorusSite M) : |contractSymbol b m ν t F (torusMomentum j)| ≤
      L * ((b : ℝ)^2)⁻¹ * ε := by
    let q := torusMomentum j
    let D := (refSymbol b (m + 1) ν ((b : ℝ)^2 * t) q)⁻¹ ^ 2
    have hD : D ≤ 1 := by
      dsimp only [D]
      exact pow_le_one₀ (inv_nonneg.mpr (refZ4_cov_pos _ hν' (by positivity) q).le)
        (coarse_precision_le_one ho m hν' ht q)
    have hA := aliasF_sq_sum_le_one (gaussianReferencePlaneWave_of h6 h7) h6 ho j
    have hs' :
        |∑ k : Fin 4 → Fin b, aliasF b q k^2 *
          (refSymbol b m ν t (aliasMomentum b q k)^2 * liftSymbol F (aliasMomentum b q k))| ≤ L * ε := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
        (g := fun k : Fin 4 → Fin b => aliasF b q k^2 * (L * ε)) fun k _ => ?_).trans ?_)
      · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (compensated_bound ho m hν' ht hC hr hcov F hs h0 h2' hF _
            (alias_in_cube q (grid_in_cube j) k)) (sq_nonneg _)
      · rw [← sum_mul]
        exact mul_le_of_le_one_left (mul_nonneg hL hε) hA
    rw [contractSymbol, abs_mul, abs_of_nonneg (show 0 ≤ ((b : ℝ)^2)⁻¹ * D by positivity)]
    calc
      _ ≤ ((b : ℝ)^2)⁻¹ * D * (L * ε) := mul_le_mul_of_nonneg_left hs' (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (show 0 ≤ ((b : ℝ)^2)⁻¹ by positivity) hD)
        (mul_nonneg hL hε)).trans_eq (by ring)
  have hG := ((h6 M).2.2.2 G (fun j => (contractSymbol b m ν t F (torusMomentum j) : ℂ))
    (fun j x => congrFun (contract_symbol_wave h2 h4 h6 h7 hb ho hM m hν ht F j) x)).1 x y
  have h := congrArg norm hG
  rw [norm_real, Real.norm_eq_abs, norm_mul, norm_inv, norm_pow, Complex.norm_natCast] at h
  change |G x y| ≤ _
  rw [h]
  calc
    _ ≤ ((M : ℝ)^4)⁻¹ * ∑ _ : TorusSite M, L * ((b : ℝ)^2)⁻¹ * ε := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      simp only [norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
        ← neg_mul, ← ofReal_neg, mul_one]
      exact hB j
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      have hM₀ : (M : ℝ)^4 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
      rw [← mul_assoc, inv_mul_cancel₀ hM₀, one_mul]

end Phi44.Proofs.JContract2
