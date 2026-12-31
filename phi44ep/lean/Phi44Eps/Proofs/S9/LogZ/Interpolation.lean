module

public import Phi44Eps.Statements.S5.FieldStatements
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Derivative
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FieldCovariance.Lipschitz
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S9.LogZ.Bounds
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Decay of the cumulants at an arbitrary source, by interpolation

Paper `paper/phi44eps.tex`, proof of Proposition 9.3, line 2824: the covariance of two linear functions is at most that at zero source; "on every line `sup|f'|² ≤ 2 sup|f| sup|f''|`. We use this `ℓ-2` times".
The law is any finite ferromagnet in any field. With `η = ⟨|q_i|, G(0)|q_j|⟩` for two of the `n+2` entries, a cumulant is at most `C η^{2^{-n}}`, and `C` depends only on `n` and a bound of the numbers
`⟨|q_k|, G(0)|q_k|⟩`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LogZ

open GrowingSource

/-- `⟨|u|, G|v|⟩` on a finite set. -/
@[expose] noncomputable def absForm {X : Type*} [Fintype X] (μ : Measure (X → ℝ)) (u v : X → ℝ) : ℝ := ∑ x, ∑ y, |u x| * pairMoment μ x y * |v y|

/-! ### The inequality on a line -/

private theorem abs_deriv_le {f f' f'' : ℝ → ℝ} {A B δ : ℝ} (h1 : ∀ t, HasDerivAt f (f' t) t) (h2 : ∀ t, HasDerivAt f' (f'' t) t) (hA : ∀ t, |f t| ≤ A)
    (hB : ∀ t, |f'' t| ≤ B) (hδ : 0 < δ) : |f' 0| ≤ 2 * A / δ + B * δ := by
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f f' hδ (fun t _ => (h1 t).continuousAt.continuousWithinAt) fun t _ => h1 t
  have h3 : |f' c| ≤ 2 * A / δ := by
    rw [hs, sub_zero, abs_div, abs_of_pos hδ]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hδ.le
    linarith [hA δ, hA 0]
  have h4 := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (h2 t).hasDerivWithinAt) (fun t _ => hB t)
    (Set.mem_univ c) (Set.mem_univ 0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_pos hc.1] at h4
  have h5 := mul_le_mul_of_nonneg_left hc.2.le ((abs_nonneg _).trans (hB 0))
  have h6 := abs_sub_abs_le_abs_sub (f' 0) (f' c)
  linarith

/-- The choice of the step: from `|f| ≤ C η^θ` to `|f'(0)| ≤ (2C + B) η^{θ/2}`. -/
private theorem abs_deriv_le_rpow {f f' f'' : ℝ → ℝ} {C B η θ : ℝ} (hη : 0 ≤ η) (hθ : 0 < θ) (h1 : ∀ t, HasDerivAt f (f' t) t)
    (h2 : ∀ t, HasDerivAt f' (f'' t) t) (hA : ∀ t, |f t| ≤ C * η ^ θ) (hB : ∀ t, |f'' t| ≤ B) : |f' 0| ≤ (2 * C + B) * η ^ (θ / 2) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rcases hη.eq_or_lt with rfl | hη
  · rw [Real.zero_rpow (half_pos hθ).ne', mul_zero]
    refine le_of_forall_pos_le_add fun e he => ?_
    have h3 := abs_deriv_le h1 h2 hA hB (δ := e / (B + 1)) (by positivity)
    rw [Real.zero_rpow hθ.ne', mul_zero, mul_zero, zero_div, zero_add] at h3
    refine h3.trans ?_
    rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  · have hp : 0 < η ^ (θ / 2) := Real.rpow_pos_of_pos hη _
    refine (abs_deriv_le h1 h2 hA hB hp).trans_eq ?_
    have h3 : η ^ θ = η ^ (θ / 2) * η ^ (θ / 2) := by rw [← Real.rpow_add hη, add_halves]
    rw [h3]
    field_simp

/-! ### Cumulants as functions of the source -/

section Ferro

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ}

private theorem pairing_univ (q : X → ℝ) : fieldPairing q = linearSum univ q := funext fun φ => fieldPairing_eq_linearSum (by simp) φ

private theorem pairing_local (q : X → ℝ) : IsLocal (fieldPairing q) := pairing_univ q ▸ isLocal_linearSum _ _

/-- The derivative of a cumulant in the source is the cumulant with one more entry. -/
private theorem hasDerivAt_source (hgb : IsFerroParam g b) (J : Matrix X X ℝ) (h r : X → ℝ) {n : ℕ} (hn : 0 < n) (q : Fin n → X → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => logZDeriv (ferroLaw g b J (h + t • r)) q)
      (logZDeriv (ferroLaw g b J (h + t₀ • r)) (Fin.snoc (α := fun _ => X → ℝ) q r)) t₀ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have e : ferroExponent (0 : Matrix X X ℝ) r = fieldPairing r := by
    rw [pairing_univ]
    funext φ
    simp [ferroExponent, linearSum]
  have key := jointCumulantFamilyDerivative (X → ℝ) (fun t => ferroLaw g b J (h + t • r)) (Fin n) (fun i => fieldPairing (q i)) (fieldPairing r) Set.univ t₀
    fun Q _ => by
      have hF := isLocal_prod Q fun i => pairing_local (q i)
      have h1 := ferroLawDerivative X g b (fun _ => J) (fun t => h + t • r) 0 r t₀ hgb (fun x y => hasDerivAt_const _ _)
        (fun x => by simpa using ((hasDerivAt_id t₀).mul_const (r x)).const_add (h x)) _ hF.continuous hF.expBounded
      rw [e, covariance_ferroLaw hgb.1 b _ _ hF.continuous hF.expBounded (pairing_local r).continuous (pairing_local r).expBounded] at h1
      exact h1.hasDerivWithinAt
  rw [logZDeriv_snoc]
  exact hasDerivWithinAt_univ.1 key

theorem absForm_nonneg (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (u v : X → ℝ) : 0 ≤ absForm (ferroLaw g b J 0) u v :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by
    have h := (arbitraryFieldCovariance X g b J 0 hgb hJ).2.2 x y
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (h.1.trans h.2)) (abs_nonneg _)

/-- The covariance of two linear functions at any source is at most that at zero source. -/
private theorem abs_pair_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (h : X → ℝ) (q : Fin 2 → X → ℝ) :
    |logZDeriv (ferroLaw g b J h) q| ≤ absForm (ferroLaw g b J 0) (q 0) (q 1) := by
  obtain ⟨hE, hL⟩ := arbitraryFieldLipschitz X g b J h hgb hJ
  have hP := hE.1
  obtain ⟨m0, m1, h1⟩ := hL univ _ _ (fun x => |q 0 x|) (fun x => |q 1 x|) (lipschitz_linearSum univ (q 0)) (lipschitz_linearSum univ (q 1))
  have e : logZDeriv (ferroLaw g b J h) q = cov[linearSum univ (q 0), linearSum univ (q 1); ferroLaw g b J h] := by
    rw [logZDeriv, jointCumulant_fin_two, covariance_eq_sub m0 m1]
    simp only [pairing_univ, Pi.mul_apply]
  rw [e]
  refine h1.trans (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((arbitraryFieldCovariance X g b J h hgb hJ).2.2 x y).2 (abs_nonneg _)) (abs_nonneg _)

end Ferro

/-! ### Interpolation -/

private theorem exists_bound_first (M : ℝ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ),
    IsFerroParam g b → IsFerromagnetic J → ∀ q : Fin (n + 2) → X → ℝ, (∀ i, absQuadratic (ferroLaw g b J 0) univ (q i) ≤ M) →
      |logZDeriv (ferroLaw g b J h) q| ≤ C * absForm (ferroLaw g b J 0) (q 0) (q 1) ^ ((1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun X _ g b J h hgb hJ q _ => ?_⟩
    rw [pow_zero, Real.rpow_one, one_mul]
    exact abs_pair_le hgb hJ h q
  | succ n ih =>
    obtain ⟨C, hC, H⟩ := ih
    refine ⟨2 * C + cumulantBound (n + 4) M, add_nonneg (by positivity) (cumulantBound_nonneg _ _), fun X _ g b J h hgb hJ q hq => ?_⟩
    let q₀ : Fin (n + 2) → X → ℝ := Fin.init (α := fun _ => X → ℝ) q
    let r : X → ℝ := q (Fin.last (n + 2))
    let q₁ : Fin (n + 3) → X → ℝ := Fin.snoc (α := fun _ => X → ℝ) q₀ r
    have e : q₁ = q := Fin.snoc_init_self (α := fun _ => X → ℝ) q
    have hq₂ : ∀ i, absQuadratic (ferroLaw g b J 0) univ ((Fin.snoc (α := fun _ => X → ℝ) q₁ r : Fin (n + 4) → X → ℝ) i) ≤ M := fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
        exact hq _
      · rw [Fin.snoc_castSucc, e]
        exact hq _
    have key := abs_deriv_le_rpow (f := fun t => logZDeriv (ferroLaw g b J (h + t • r)) q₀) (absForm_nonneg hgb hJ (q 0) (q 1))
      (θ := (1 / 2 : ℝ) ^ n) (by positivity) (hasDerivAt_source hgb J h r (by omega) q₀) (hasDerivAt_source hgb J h r (by omega) q₁)
      (fun t => H X g b J _ hgb hJ q₀ fun i => hq _) fun t => abs_logZDeriv_le hgb hJ _ (by omega) hq₂
    have e2 : (1 / 2 : ℝ) ^ n / 2 = (1 / 2) ^ (n + 1) := by ring
    simp only [zero_smul, add_zero, e2] at key
    rwa [show Fin.snoc (α := fun _ => X → ℝ) q₀ r = q from e] at key

private theorem exists_perm {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) : ∃ σ : Equiv.Perm (Fin (n + 2)), σ 0 = i ∧ σ 1 = j := by
  have h1 : Equiv.swap 0 i 1 ≠ i := fun h => by
    have := (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
    simp at this
  refine ⟨(Equiv.swap 0 i).trans (Equiv.swap (Equiv.swap 0 i 1) j), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1.symm hij]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- **Decay of the cumulants at an arbitrary source** (line 2824): with `η = ⟨|q_i|, G(0)|q_j|⟩` for two entries, a cumulant of `n+2` linear functions is at most `C η^{2^{-n}}`. -/
theorem exists_bound (M : ℝ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ),
    IsFerroParam g b → IsFerromagnetic J → ∀ q : Fin (n + 2) → X → ℝ, (∀ i, absQuadratic (ferroLaw g b J 0) univ (q i) ≤ M) → ∀ i j, i ≠ j →
      |logZDeriv (ferroLaw g b J h) q| ≤ C * absForm (ferroLaw g b J 0) (q i) (q j) ^ ((1 / 2 : ℝ) ^ n) := by
  obtain ⟨C, hC, H⟩ := exists_bound_first M n
  refine ⟨C, hC, fun X _ g b J h hgb hJ q hq i j hij => ?_⟩
  obtain ⟨σ, rfl, rfl⟩ := exists_perm hij
  have key := H X g b J h hgb hJ (fun k => q (σ k)) fun k => hq _
  have e : logZDeriv (ferroLaw g b J h) (fun k => q (σ k)) = logZDeriv (ferroLaw g b J h) q :=
    LogLaplace.jointCumulant_equiv _ σ fun k => fieldPairing (q k)
  rwa [e] at key

end Phi44Eps.Proofs.LogZ
