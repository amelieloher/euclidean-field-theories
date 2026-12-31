module

public import Phi44Eps.Statements.S5.FieldStatements
import Phi44Eps.Statements.S5.Currents
import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.Foundations.DSS.Covariance
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.SignApproximation.Limit
import Phi44Eps.Proofs.S5.Signs.Normalisation

/-!
# Covariances are nonnegative and largest at zero field

Paper `paper/phi44eps.tex`, lines 918 and 925, Lemma 5.5(ii). For signs this is the inequality of Ding, Song and Sun. In the Ising model with a parameter `b` the spins are
`√b` times signs. For `g < ∞` a spin is a limit of sums `η_N ∑_a σ(x,a)` of blocks of signs (e.ferro.block). The covariances of these sums are sums of covariances of
signs, each of which is between zero and its value at zero field, and the first and second moments converge.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

variable {X : Type} [Fintype X]

/-- The Ising model with the parameter `b`. -/
private theorem covarianceDominated_ising {b : ℝ} (hb : 0 < b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h : X → ℝ) :
    CovarianceDominated (ferroLaw ⊤ b J h) (ferroLaw ⊤ b J 0) := by
  intro x y
  have hJ' : IsFerromagnetic (b • J) := ⟨hJ.1.smul b, fun x y hxy => mul_nonneg hb.le (hJ.2 x y hxy)⟩
  have hm : Measurable fun (σ : X → ℝ) (x : X) => √b * σ x := by fun_prop
  have key := dingSongSunCovariance X (b • J) (√b • h) hJ' x y
  have h1 : fieldCov (ferroLaw ⊤ b J h) x y = b * fieldCov (ferroLaw ⊤ 1 (b • J) (√b • h)) x y := by
    rw [(isingNormalisation X b hb J h).2, fieldCov, covariance_map_fun (measurable_pi_apply x).aestronglyMeasurable
      (measurable_pi_apply y).aestronglyMeasurable hm.aemeasurable, covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc,
      Real.mul_self_sqrt hb.le, fieldCov]
  have h2 : pairMoment (ferroLaw ⊤ b J 0) x y = b * pairMoment (ferroLaw ⊤ 1 (b • J) 0) x y := by
    rw [(isingNormalisation X b hb J 0).2, smul_zero, pairMoment, integral_map hm.aemeasurable (by fun_prop), pairMoment, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    linear_combination (σ x * σ y) * Real.mul_self_sqrt hb.le
  rw [h1, h2]
  exact ⟨mul_nonneg hb.le key.1, mul_le_mul_of_nonneg_left key.2 hb.le⟩

section Blocks

variable [DecidableEq X]

/-- The covariance of two block spins. -/
private noncomputable def blockCov (g : ℝ≥0∞) (J : Matrix X X ℝ) (h : X → ℝ) (x y : X) (N : ℕ) : ℝ :=
  ∫ σ, signBlockSpin g N σ x * signBlockSpin g N σ y ∂blockSignLaw g J h N -
    (∫ σ, signBlockSpin g N σ x ∂blockSignLaw g J h N) * ∫ σ, signBlockSpin g N σ y ∂blockSignLaw g J h N

/-- The covariances of the block spins converge (line 766). -/
private theorem tendsto_blockCov {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) (b : ℝ) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h : X → ℝ) (x y : X) :
    Tendsto (blockCov g J h x y) atTop (𝓝 (fieldCov (ferroLaw g b J h) x y)) := by
  have key := (signApproximation X g b hg hg' J hJ).2 h
  have hx := FieldCovariance.expBounded_apply x
  have hy := FieldCovariance.expBounded_apply y
  rw [fieldCov, covariance_ferroLaw hg b J h (continuous_apply x) hx (continuous_apply y) hy]
  exact (key _ ((continuous_apply x).mul (continuous_apply y)) (expBounded_mul hx hy)).2.2.sub
    ((key _ (continuous_apply x) hx).2.2.mul (key _ (continuous_apply y) hy).2.2)

/-- The covariance of two block spins is a sum over pairs of signs. -/
private theorem blockCov_eq (g : ℝ≥0∞) (J : Matrix X X ℝ) (h : X → ℝ) (x y : X) (N : ℕ) :
    blockCov g J h x y N = blockScale g N ^ 2 * ∑ a, ∑ a', fieldCov (blockSignLaw g J h N) (x, a) (y, a') := by
  have hP : IsProbabilityMeasure (blockSignLaw g J h N) := isProbabilityMeasure_ferroLaw ENNReal.zero_lt_top _ _ _
  have hσ (p : X × Fin N) : MemLp (fun σ : X × Fin N → ℝ => σ p) 2 (blockSignLaw g J h N) :=
    FieldCovariance.memLp_apply ENNReal.zero_lt_top _ _ _ p
  have hS (z : X) : MemLp (fun σ : X × Fin N → ℝ => signBlockSpin g N σ z) 2 (blockSignLaw g J h N) :=
    (memLp_finsetSum _ fun a _ => hσ (z, a)).const_mul _
  have e : blockCov g J h x y N = cov[fun σ => signBlockSpin g N σ x, fun σ => signBlockSpin g N σ y; blockSignLaw g J h N] :=
    (covariance_eq_sub (hS x) (hS y)).symm
  rw [e]
  unfold signBlockSpin
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_fun_sum_fun_sum (fun a => hσ (x, a)) fun a => hσ (y, a), ← mul_assoc, ← sq]
  rfl

/-- At zero field the block spins have mean zero in the limit, and the covariance of the limit is its second moment. -/
private theorem fieldCov_zero {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) (b : ℝ) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (x y : X) :
    Tendsto (fun N => blockScale g N ^ 2 * ∑ a, ∑ a', pairMoment (blockSignLaw g J 0 N) (x, a) (y, a')) atTop
      (𝓝 (pairMoment (ferroLaw g b J 0) x y)) := by
  have key := (signApproximation X g b hg hg' J hJ).2 0 _ ((continuous_apply x).mul (continuous_apply y))
    (expBounded_mul (FieldCovariance.expBounded_apply x) (FieldCovariance.expBounded_apply y))
  refine key.2.2.congr fun N => ?_
  have hi (a a' : Fin N) : Integrable (fun σ : X × Fin N → ℝ => σ (x, a) * σ (y, a')) (blockSignLaw g J 0 N) :=
    integrable_ferroLaw ENNReal.zero_lt_top _ _ _ ((continuous_apply _).mul (continuous_apply _))
      (expBounded_mul (FieldCovariance.expBounded_apply _) (FieldCovariance.expBounded_apply _))
  have e (σ : X × Fin N → ℝ) : signBlockSpin g N σ x * signBlockSpin g N σ y = blockScale g N ^ 2 * ∑ a, ∑ a', σ (x, a) * σ (y, a') := by
    rw [← sum_mul_sum, signBlockSpin, signBlockSpin]
    ring
  refine (integral_congr_ae (ae_of_all _ e)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ => hi a a']
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun a' _ => hi a a']
  rfl

end Blocks

/-- Quartic spins, as limits of blocks of signs. -/
private theorem covarianceDominated_quartic {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) (b : ℝ) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h : X → ℝ) :
    CovarianceDominated (ferroLaw g b J h) (ferroLaw g b J 0) := by
  classical
  intro x y
  have hN : ∀ᶠ N : ℕ in atTop, IsFerromagnetic (blockMatrix g J N) := by
    filter_upwards [(signApproximation X g b hg hg' J hJ).1] with N hN
    refine ⟨Matrix.IsSymm.ext fun p q => ?_, fun p q _ => hN p q⟩
    simp only [blockMatrix, hJ.1.apply q.1 p.1, eq_comm (a := q.1)]
  have hlaw (N : ℕ) : blockSignLaw g J 0 N = ferroLaw ⊤ 1 (blockMatrix g J N) 0 := by
    unfold blockSignLaw
    congr 1
    funext p
    simp
  have key := tendsto_blockCov hg hg' b hJ h x y
  refine ⟨ge_of_tendsto key ?_, le_of_tendsto_of_tendsto key (fieldCov_zero hg hg' b hJ x y) ?_⟩
  · filter_upwards [hN] with N hN
    rw [blockCov_eq]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun a _ => sum_nonneg fun a' _ => (dingSongSunCovariance _ _ _ hN _ _).1)
  · filter_upwards [hN] with N hN
    rw [blockCov_eq, hlaw]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun a' _ => (dingSongSunCovariance _ _ _ hN _ _).2) (sq_nonneg _)

/-- **Lemma 5.5(ii)**: `0 ≤ G(h)(x,y) ≤ G(0)(x,y)` for a finite ferromagnet in an arbitrary field. -/
theorem arbitraryFieldCovariance : Phi44Eps.ArbitraryField.partCovariance.Stmt := by
  intro X _ g b J h hgb hJ
  refine ⟨hasExpMoments_ferroLaw hgb.1 b J h, hasExpMoments_ferroLaw hgb.1 b J 0, ?_⟩
  rcases eq_or_ne g ⊤ with rfl | hg
  · exact covarianceDominated_ising (hgb.2 rfl) hJ h
  · exact covarianceDominated_quartic hgb.1 hg.lt_top b hJ h

end Phi44Eps.Proofs
