module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7b.Fresh.Kernel
public import Phi44.Proofs.S12.OneLink.Inv
public import Phi44.Proofs.S12.OneLink.First
import Phi44.Proofs.S12.OneLink.Hess
import Mathlib.Tactic.Linarith

/-!
# Pointwise bounds on the transfer and its fine-field derivative

Paper lines 1588–1591. The right-hand sides of the column and the
differentiated column equations are bounded pointwise, so (e.inverse)
is applied with (p=\infty). Full support then gives pointwise bounds.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Fresh

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The first transfer estimate at a conditional law. -/
public theorem transferColumn_bound {V : TorusField (b * n) → ℝ} {p : TorusField n}
    {J : TorusField n → TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ}
    {C c₀ : ℝ} (hC : 0 ≤ C) (hc₀ : 0 < c₀)
    (hJ : IsLink b V J) (hD : HasGibbsDensity (conditionalPotential b V p))
    (hInv : OneLinkInv V p C c₀) (x : TorusSite (b * n)) (y : TorusSite n)
    (φ : TorusField (b * n)) :
    |J p φ x y| ≤ oneLinkFirstConst b C c₀ * kernel (c₀ / b) x (scaleSite b y) :=
  oneLink_first hC hc₀ hJ hD hD.isProbabilityMeasure hInv y x φ

private theorem partial_contDiff {X : Type*} [Fintype X] [DecidableEq X] (i : X)
    {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sitePartial i f) :=
  oneLinkDir_contDiff hf _

/-- The second transfer estimate at a single conditional law. The equation
for the differentiated column is the two-index Helffer–Sjöstrand equation. -/
public theorem transferFieldDerivative_bound {V : TorusField (b * n) → ℝ} {p : TorusField n}
    {J : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ}
    {C c₀ r ε B : ℝ} (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hr : 2 * (c₀ / b) ≤ r)
    (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hJ : IsTransfer b V p J) (hD : HasGibbsDensity (conditionalPotential b V p))
    (hInv : OneLinkInv V p C c₀)
    (hV : ContDiff ℝ ∞ V)
    (hS2 : ∀ φ I, |derivEntry 3 V φ I| ≤ ε * env r 1 I)
    (hJbd : ∀ φ x y, |J φ x y| ≤ B * kernel (c₀ / b) x (scaleSite b y))
    (y : TorusSite n)
    (hderLp : ∀ i j, MemLp (sitePartial i fun φ => J φ j y) 2 (conditionalLaw b V p))
    (heq : ∀ φ (I : Fin 2 → TorusSite (b * n)),
      hsOperator (conditionalPotential b V p)
        (fun ψ (I' : Fin 2 → TorusSite (b * n)) => sitePartial (I' 0) (fun χ => J χ (I' 1) y) ψ) φ I =
        -∑ z, derivEntry 3 V φ ![I 0, I 1, z] * J φ z y)
    (x u : TorusSite (b * n)) (φ : TorusField (b * n)) :
    |sitePartial x (fun ψ => J ψ u y) φ| ≤
      C * (b : ℝ) ^ 2 * (ε * B) * coerciveExpMass ((c₀ / b) / 2) ^ 4 *
        (kernel ((c₀ / b) / 2) x (scaleSite b y) * kernel ((c₀ / b) / 2) u (scaleSite b y)) := by
  let : IsProbabilityMeasure (conditionalLaw b V p) := hD.isProbabilityMeasure
  let a := c₀ / (b : ℝ)
  have ha : 0 < a := by
    have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
    exact div_pos hc₀ hb
  let P := scaleSite b y
  let F (ψ : TorusField (b * n)) (I : Fin 2 → TorusSite (b * n)) :=
    -∑ z, derivEntry 3 V ψ ![I 0, I 1, z] * J ψ z y
  let U (ψ : TorusField (b * n)) (I : Fin 2 → TorusSite (b * n)) :=
    sitePartial (I 0) (fun χ => J χ (I 1) y) ψ
  let f (i j : TorusSite (b * n)) :=
    (ε * B) * ∑ z, kernel a z P *
      ∑ w, Real.exp (-r * (torusDist w i + torusDist w j + torusDist w z))
  have hf (i j : TorusSite (b * n)) : 0 ≤ f i j :=
    mul_nonneg (mul_nonneg hε hB) (sum_nonneg fun z _ =>
      mul_nonneg (kernel_nonneg _ _ _) (sum_nonneg fun w _ => Real.exp_nonneg _))
  have hpt (I : Fin 2 → TorusSite (b * n)) (ψ : TorusField (b * n)) : |F ψ I| ≤ f (I 0) (I 1) := by
    rw [show |F ψ I| = |∑ z, derivEntry 3 V ψ ![I 0, I 1, z] * J ψ z y| by simp [F, abs_neg]]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold f
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [abs_mul]
    refine (mul_le_mul (hS2 ψ _) (hJbd ψ z y) (abs_nonneg _)
      (mul_nonneg hε (sum_nonneg fun w _ => mul_nonneg zero_le_one (Real.exp_nonneg _)))).trans_eq ?_
    simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_assoc]
    dsimp only [P, a]
    ring_nf
  have hFc (I : Fin 2 → TorusSite (b * n)) : Continuous (fun ψ => F ψ I) :=
    (continuous_finsetSum _ fun z _ =>
      (oneLink_derivEntry_continuous hV 3 _).mul (hJ.contDiff z y).continuous).neg
  have hFtop (I : Fin 2 → TorusSite (b * n)) :
      MemLp (fun ψ => F ψ I) ⊤ (conditionalLaw b V p) :=
    memLp_top_of_bound (hFc I).aestronglyMeasurable _ (Filter.Eventually.of_forall fun ψ => by
      simpa only [Real.norm_eq_abs] using hpt I ψ)
  have hFn (I : Fin 2 → TorusSite (b * n)) :
      eLpNorm (fun ψ => F ψ I) ⊤ (conditionalLaw b V p) ≤ ENNReal.ofReal (f (I 0) (I 1)) := by
    rw [eLpNorm_exponent_top (hFc I).aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    exact Filter.Eventually.of_forall fun ψ => by simpa only [Real.norm_eq_abs] using hpt I ψ
  have hU (I : Fin 2 → TorusSite (b * n)) : ContDiff ℝ ∞ (fun ψ => U ψ I) :=
    partial_contDiff _ (hJ.contDiff _ _)
  have hmain := oneLink_inv2_real hC hInv ⊤ le_top F U (fun I => (hU I).of_le (by decide))
    (fun I => hderLp (I 0) (I 1)) (fun I => (hFtop I).mono_exponent le_top) hFtop heq f hf hFn x u
  have hnon : 0 ≤ C * (b : ℝ) ^ 2 * ∑ i, ∑ j,
      Real.exp (-(c₀ / b) * (torusDist x i + torusDist u j)) * f i j :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (Real.exp_nonneg _) (hf i j))
  refine (oneLink_pointwise_of_top hD (hU ![x, u]).continuous hnon hmain φ).trans ?_
  change C * (b : ℝ) ^ 2 * ∑ i, ∑ j, Real.exp (-a * (torusDist x i + torusDist u j)) * f i j ≤ _
  calc
    _ = C * (b : ℝ) ^ 2 * (ε * B) * (∑ i, ∑ j, Real.exp (-a * (torusDist x i + torusDist u j)) *
        ∑ z, kernel a z P * ∑ w, Real.exp (-r * (torusDist w i + torusDist w j + torusDist w z))) := by
      simp only [f, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun z _ =>
        sum_congr rfl fun w _ => by ring
    _ ≤ C * (b : ℝ) ^ 2 * (ε * B) *
        (coerciveExpMass (a / 2) ^ 4 * (kernel (a / 2) x P * kernel (a / 2) u P)) :=
      mul_le_mul_of_nonneg_left (fieldDerivative_kernel ha hr x u P) (by positivity)
    _ = _ := by dsimp only [a, P]; ring

end Phi44.Proofs.Fresh
