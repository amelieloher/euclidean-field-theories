module

public import Phi44Eps.Statements.S5.FieldStatements
import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.SignApproximation.Limit
import Phi44Eps.Proofs.S5.ThirdCumulant.Signs

/-!
# The inequality of Griffiths, Hurst and Sherman

Paper `paper/phi44eps.tex`, line 960 (e.ferro.ghs): the covariances of a finite ferromagnet decrease in the field `h ≥ 0`. For the Ising model this is
`fieldCov_antitone_top`. For `g < ∞` a spin is a limit of sums `η_N ∑_a σ(x,a)` of blocks of signs in the field `η_N h` (line 763). The covariance of two such sums is a sum of
covariances of signs, and the first and second moments converge.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The covariances of the block spins, as sums over pairs of signs, converge to the covariances of the quartic spins (line 766). -/
private theorem tendsto_sum_fieldCov {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) (b : ℝ) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h : X → ℝ) (x y : X) :
    Tendsto (fun N => blockScale g N ^ 2 * ∑ a, ∑ a', fieldCov (blockSignLaw g J h N) (x, a) (y, a')) atTop (𝓝 (fieldCov (ferroLaw g b J h) x y)) := by
  have key := (signApproximation X g b hg hg' J hJ).2 h
  have hx := FieldCovariance.expBounded_apply x
  have hy := FieldCovariance.expBounded_apply y
  rw [fieldCov, covariance_ferroLaw hg b J h (continuous_apply x) hx (continuous_apply y) hy]
  refine ((key _ ((continuous_apply x).mul (continuous_apply y)) (expBounded_mul hx hy)).2.2.sub
    ((key _ (continuous_apply x) hx).2.2.mul (key _ (continuous_apply y) hy).2.2)).congr fun N => ?_
  have hP : IsProbabilityMeasure (blockSignLaw g J h N) := isProbabilityMeasure_ferroLaw ENNReal.zero_lt_top _ _ _
  have hσ (p : X × Fin N) : MemLp (fun σ : X × Fin N → ℝ => σ p) 2 (blockSignLaw g J h N) :=
    FieldCovariance.memLp_apply ENNReal.zero_lt_top _ _ _ p
  have hS (z : X) : MemLp (fun σ : X × Fin N → ℝ => signBlockSpin g N σ z) 2 (blockSignLaw g J h N) :=
    (memLp_finsetSum _ fun a _ => hσ (z, a)).const_mul _
  refine (covariance_eq_sub (hS x) (hS y)).symm.trans ?_
  unfold signBlockSpin
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_fun_sum_fun_sum (fun a => hσ (x, a)) fun a => hσ (y, a), ← mul_assoc, ← sq]
  rfl

/-- Quartic spins, as limits of blocks of signs. -/
private theorem fieldCov_antitone_quartic {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) (b : ℝ) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) {h h' : X → ℝ}
    (hh : ∀ x, 0 ≤ h x) (hle : ∀ x, h x ≤ h' x) (x y : X) : fieldCov (ferroLaw g b J h') x y ≤ fieldCov (ferroLaw g b J h) x y := by
  refine le_of_tendsto_of_tendsto (tendsto_sum_fieldCov hg hg' b hJ h' x y) (tendsto_sum_fieldCov hg hg' b hJ h x y) ?_
  filter_upwards [(signApproximation X g b hg hg' J hJ).1] with N hN
  have hB : IsFerromagnetic (blockMatrix g J N) := by
    refine ⟨Matrix.IsSymm.ext fun p q => ?_, fun p q _ => hN p q⟩
    simp only [blockMatrix, hJ.1.apply q.1 p.1, eq_comm (a := q.1)]
  have hs : 0 ≤ blockScale g N := by
    unfold blockScale
    positivity
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun a' _ => ThirdCumulant.fieldCov_antitone_top one_pos hB
    (fun p => mul_nonneg hs (hh p.1)) (fun p => mul_le_mul_of_nonneg_left (hle p.1) hs) (x, a) (y, a')) (sq_nonneg _)

/-- **The inequality of Griffiths, Hurst and Sherman** (e.ferro.ghs): `G(h')(x,y) ≤ G(h)(x,y)` if `0 ≤ h ≤ h'`. -/
theorem griffithsHurstSherman : Phi44Eps.GriffithsHurstSherman.Stmt := by
  classical
  intro X _ g b J h h' hgb hJ hh hle
  refine ⟨hasExpMoments_ferroLaw hgb.1 b J h, hasExpMoments_ferroLaw hgb.1 b J h', fun x y => ?_⟩
  rcases eq_or_ne g ⊤ with rfl | hg
  · exact ThirdCumulant.fieldCov_antitone_top (hgb.2 rfl) hJ hh hle x y
  · exact fieldCov_antitone_quartic hgb.1 hg.lt_top b hJ hh hle x y

end Phi44Eps.Proofs
