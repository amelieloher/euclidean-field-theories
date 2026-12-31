module

public import Phi44.Defs.S7b.LocalFactor
public import Phi44.Proofs.S7b.Fresh.LocalKernel
import Phi44.Proofs.S7b.Fresh.EnvelopeMoment
import Phi44.Proofs.S7b.Fresh.ExpData
import Phi44.Proofs.S7b.Fresh.Observable
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Ord5.Taylor

/-!
# Moment data for the form and the mode increment

Read the first and second partial derivatives as coordinate entries.
Convert the envelopes of paper lines 1597 and 1606 to their centred
conditional moments.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Fresh

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

private theorem partial_entry (i : TorusSite N) (F : TorusField N → ℝ) (φ : TorusField N) :
    sitePartial i F φ = derivEntry 1 F φ ![i] := by
  rw [derivEntry, iteratedFDeriv_one_apply]
  rfl

private theorem second_entry {F : TorusField N → ℝ} (hF : ContDiff ℝ 2 F)
    (i j : TorusSite N) (φ : TorusField N) :
    sitePartial i (sitePartial j F) φ = derivEntry 2 F φ ![i, j] := by
  rw [gibbs_secondPartial hF, derivEntry, iteratedFDeriv_two_apply]
  rfl

private theorem append_empty {X : Type*} {k : ℕ} (u : Fin k → X) (v : Fin 0 → X) :
    Fin.append u v = u := by
  funext i
  induction i using Fin.addCases with
  | left i => exact Fin.append_left _ _ i
  | right i => exact i.elim0

private theorem local_bound {r d B : ℝ} {w : TorusField N} {G : TorusField N → ℝ}
    (h : IsLocalFactor r d B w (fun z (_ : Fin 0 → TorusSite N) => G z))
    (i : ℕ) (hi : i = 1 ∨ i = 2) (z : TorusField N) (I : Fin i → TorusSite N) :
    |derivEntry i G z I| ≤ B * envGrowth r w I (d • z) := by
  have hh := h.bound i (by simpa only [ite_true] using hi) z I (fun i => i.elim0)
  rw [append_empty] at hh
  exact hh

/-- An increment of the mode path has a gradient of at most exponential
growth under the weighted Taylor estimate. -/
public theorem increment_expGradient {r d B : ℝ} {w : TorusField N} {G : TorusField N → ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hw : IsWeight w)
    (h : IsLocalFactor r d B w (fun z (_ : Fin 0 → TorusSite N) => G z)) : HasExpGradient G := by
  have hdiff : Differentiable ℝ G := h.differentiable (fun i => i.elim0)
  refine expGradient_of_site hdiff (C := B * (Fintype.card (TorusSite N) : ℝ) ^ 2)
    (a := d) (mul_nonneg h.nonneg (sq_nonneg _)) ?_
  intro z i
  rw [partial_entry]
  exact ((local_bound h 1 (Or.inl rfl) z ![i]).trans
    (mul_le_mul_of_nonneg_left (env_global hr hd hw ![i] z) h.nonneg)).trans_eq (by ring)

/-- First and second conditional moments of the mode increment. -/
public theorem increment_moments {r d B t : ℝ} {w : TorusField N} {G : TorusField N → ℝ}
    (hG : ContDiff ℝ ∞ G) (hd : 0 ≤ d) (hrt : t < r) (hw : ∀ i, 0 ≤ w i)
    (h : IsLocalFactor r d B w (fun z (_ : Fin 0 → TorusSite N) => G z))
    (M : TorusSite N → ℝ) (hM : ∀ v, 0 ≤ M v)
    (hmove : ∀ v x, M v ≤ Real.exp (t * torusDist x v) * M x)
    (hLp : ∀ v, eLpNorm (fun φ => Real.exp (d * |φ v|)) 2 μ ≤ ENNReal.ofReal (M v)) :
    let W := fun x => w x * M x
    (∀ i, eLpNorm (sitePartial i G) 2 μ ≤
      ENNReal.ofReal (B * coerciveExpMass (r - t) * localOne r W i)) ∧
    ∀ i j, eLpNorm (sitePartial i (sitePartial j G)) 2 μ ≤
      ENNReal.ofReal (B * coerciveExpMass (r - t) * localTwo r W i j) := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hc {F : TorusField N → ℝ} (hF : ContDiff ℝ ∞ F) (i : TorusSite N) :
      ContDiff ℝ ∞ (sitePartial i F) :=
    ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  constructor
  · intro i
    have hpt (φ : TorusField N) : |sitePartial i G φ| ≤ B * envGrowth r w ![i] (d • φ) := by
      rw [partial_entry]
      exact local_bound h 1 (Or.inl rfl) φ ![i]
    refine (env_lp_center hp (hc hG i).continuous.aestronglyMeasurable hd h.nonneg hrt hw ![i] hpt M hM hmove hLp).trans_eq ?_
    congr 1
    unfold localOne
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
    congr 1
    exact sum_congr rfl fun x _ => by ring
  · intro i j
    have hpt (φ : TorusField N) : |sitePartial i (sitePartial j G) φ| ≤ B * envGrowth r w ![i, j] (d • φ) := by
      rw [second_entry (hG.of_le (by decide))]
      exact local_bound h 2 (Or.inr rfl) φ ![i, j]
    refine (env_lp_center hp (hc (hc hG j) i).continuous.aestronglyMeasurable hd h.nonneg hrt hw ![i, j] hpt M hM hmove hLp).trans_eq ?_
    congr 1
    unfold localTwo
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    exact sum_congr rfl fun x _ => by ring

/-- The order zero and order one form moments on the same conditional law. -/
public theorem form_moments {r t C : ℝ} (hrt : t < r) (hC : 0 ≤ C)
    {Q : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ}
    (hQ : ∀ x u, ContDiff ℝ 1 (fun φ => Q φ x u))
    (hQ₀ : ∀ φ x u, |Q φ x u| ≤ C * envGrowth r 1 ![x, u] φ)
    (hQ₁ : ∀ φ i x u, |sitePartial i (fun ψ => Q ψ x u) φ| ≤ C * envGrowth r 1 ![i, x, u] φ)
    (M : TorusSite N → ℝ) (hM : ∀ v, 0 ≤ M v)
    (hmove : ∀ v x, M v ≤ Real.exp (t * torusDist x v) * M x)
    (hLp : ∀ v, eLpNorm (fun φ => Real.exp |φ v|) 2 μ ≤ ENNReal.ofReal (M v)) :
    (∀ x u, eLpNorm (fun φ => Q φ x u) 2 μ ≤
      ENNReal.ofReal (C * coerciveExpMass (r - t) * localTwo r M x u)) ∧
    ∀ i x u, eLpNorm (sitePartial i (fun φ => Q φ x u)) 2 μ ≤
      ENNReal.ofReal (C * coerciveExpMass (r - t) * localThree r M i x u) := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hw (i : TorusSite N) : 0 ≤ (1 : TorusField N) i := zero_le_one
  have hLp' (v : TorusSite N) : eLpNorm (fun φ => Real.exp (1 * |φ v|)) 2 μ ≤ ENNReal.ofReal (M v) := by
    simpa only [one_mul] using hLp v
  constructor
  · intro x u
    refine (env_lp_center hp (hQ x u).continuous.aestronglyMeasurable zero_le_one hC hrt hw ![x, u]
      (by simpa only [one_smul] using (fun φ => hQ₀ φ x u)) M hM hmove hLp').trans_eq ?_
    congr 1
    unfold localTwo
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply, one_mul]
    congr 1
    exact sum_congr rfl fun e _ => by ring
  · intro i x u
    have hc : Continuous (sitePartial i fun φ => Q φ x u) :=
      (((hQ x u).fderiv_right (m := 0) (by decide)).continuous.clm_apply continuous_const)
    refine (env_lp_center hp hc.aestronglyMeasurable zero_le_one hC hrt hw ![i, x, u]
      (by simpa only [one_smul] using (fun φ => hQ₁ φ i x u)) M hM hmove hLp').trans_eq ?_
    congr 1
    unfold localThree
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Pi.one_apply, one_mul]
    congr 1
    exact sum_congr rfl fun e _ => by
      rw [show Matrix.vecHead (Matrix.vecTail ![x, u]) = u from rfl]
      ring

end Phi44.Proofs.Fresh
