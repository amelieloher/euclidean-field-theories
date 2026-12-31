module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Proofs.S8b.Shoot.EntryEnergy
import Phi44.Proofs.S8b.Shoot.EntryReference
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Tactic.Linarith

/-! The fitted form of the first observation energy, paper lines
2291–2295. The scalar averages give explicit coordinate candidates. -/

namespace Phi44.Proofs

open MeasureTheory Finset Entry Matrix
open scoped Matrix ContDiff

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

/-- The order-`k` reference average of the site derivative at the first
observation, with stiffness fixed to one. -/
@[expose] public noncomputable def shootEntryAvg (b N : ℕ) [NeZero b] [NeZero N]
    (t g : ℝ) (k : ℕ) (mass : ℝ) : ℝ :=
  ∫ φ, iteratedDeriv k (singleSitePotential mass g) (φ 0) ∂refLaw b 0 N 1 t

private theorem shooting_total_diagonal {N : ℕ} [NeZero N] (f : TorusField N) :
    matrixTotal (Matrix.diagonal f) = f 0 := by
  classical
  simp [matrixTotal, Matrix.diagonal]

private theorem shooting_moment_diagonal {N : ℕ} [NeZero N] (f : TorusField N) :
    secondMoment (Matrix.diagonal f) = 0 := by
  classical
  unfold secondMoment
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : y = 0
  · subst y
    simp [firstCoordSq]
  · rw [Matrix.diagonal_apply_ne _ (Ne.symm hy), mul_zero]

private theorem shooting_smul_one {N : ℕ} [NeZero N] (r : ℝ) :
    r • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) = diagonal (fun _ => r) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp
  · simp [h]

public theorem shooting_entry_coordB (b N : ℕ) [NeZero b] [NeZero N] {mass g t : ℝ}
    (hmass : -1 ≤ mass) (hg : 0 < g) (hg₁ : g ≤ 1) (ht : 0 < t) :
    coordB b 0 N t (firstEnergy N mass g) 1 =
      diagonal (fun _ => shootEntryAvg b N t g 2 mass - t) := by
  have hC := ((referenceMatricesPosDef N).2 b 0 1 t zero_lt_one ht).2
  rw [coordB, shooting_entry_avgHessian hmass hg hg₁ hC,
    shooting_refPrecision_zero b N zero_lt_one ht, one_smul]
  change entryPrecision N + shootEntryAvg b N t g 2 mass • 1 -
    (entryPrecision N + t • 1) = _
  rw [shooting_smul_one, shooting_smul_one,
    diagonal_sub_eq]

public theorem shooting_entry_quartic_avg (b N : ℕ) [NeZero b] [NeZero N] {mass g t : ℝ}
    (hmass : -1 ≤ mass) (hg : 0 < g) (hg₁ : g ≤ 1) (ht : 0 < t) :
    refAvgDeriv b 0 N 1 t 4 (firstEnergy N mass g) =
      fun xs => shootEntryAvg b N t g 4 mass * quarticProfile b 0 N 1 t xs := by
  have hC := ((referenceMatricesPosDef N).2 b 0 1 t zero_lt_one ht).2
  funext xs
  rw [shooting_entry_avgJet hmass hg hg₁ hC (by decide), shooting_quarticProfile_zero b N zero_lt_one ht]
  simp only [shootEntryAvg, Pi.single_apply]

/-- The level-zero coordinates furnished directly by the averaged
Hessian and quartic jet. -/
public theorem shooting_entry_isCoords
    (havg : FlowGaussianAverages.Stmt) (hb : 3 ≤ b) (hodd : Odd b) (hQ : Even Q)
    {mass g θ t : ℝ} (hmass : -1 ≤ mass) (hg : 0 < g) (hg₁ : g ≤ 1)
    (ht : t ∈ Set.Ioc 0 θ) (ht₁ : t ≤ 1) (hsize : 1 ≤ t * (levelSide Q b M 0 : ℝ) ^ 2)
    (hreg : IsRegularEnergy (flowEnergy b Q M mass g 0)) :
    IsCoords b 0 (levelSide Q b M 0) θ t (flowEnergy b Q M mass g 0) 1
      (shootEntryAvg b (levelSide Q b M 0) t g 2 mass - t)
      (shootEntryAvg b (levelSide Q b M 0) t g 4 mass / 6) := by
  let N := levelSide Q b M 0
  let H := flowEnergy b Q M mass g 0
  have hν : (1 : ℝ) ∈ Set.Icc (1 / 2) 2 := by constructor <;> norm_num
  have hi {k : ℕ} (hk : k ∈ ({2, 4, 6} : Finset ℕ)) (ν : ℝ) (hν : ν ∈ Set.Icc (1 / 2) 2)
      (xs : Fin k → TorusSite N) :
      Integrable (fun φ => derivEntry k H φ xs) (refLaw b 0 N ν t) :=
    (havg b Q M hb hodd hQ mass g hg 0 (Nat.zero_le _) ν hν t ⟨ht.1, ht₁⟩ k hk xs).2.1
  have hR : refInvDerivT b 0 N 1 t = 1 := shooting_refInvDerivT_zero b N zero_lt_one ht.1
  have hB := shooting_entry_coordB b N hmass hg hg₁ ht.1
  have hF := shooting_entry_quartic_avg b N hmass hg hg₁ ht.1
  have hsetting : CoordsSetting b 0 N θ t H :=
    ⟨ht, hsize, hreg.1.of_le (by simp), hreg.2.1, hreg.2.2.1, fun ν hν => hi (by simp) ν hν⟩
  refine ⟨hsetting, hν, hi (by simp) 1 hν, hi (by simp) 1 hν, ?_, ?_, ?_⟩
  · change shapeDefect b 0 N 1 t (coordB b 0 N t (firstEnergy N mass g) 1) = 0
    rw [hB, shapeDefect, hR, ← Matrix.diagonal_one, shooting_moment_diagonal, shooting_moment_diagonal]
    ring
  · change 1 * (shootEntryAvg b N t g 2 mass - t) * matrixTotal (refInvDerivT b 0 N 1 t) =
      matrixTotal (coordB b 0 N t (firstEnergy N mass g) 1)
    rw [hR, hB, ← Matrix.diagonal_one, shooting_total_diagonal, shooting_total_diagonal]
    ring
  · change 6 * (1 : ℝ) ^ 2 * (shootEntryAvg b N t g 4 mass / 6) *
      tensorTotal (quarticProfile b 0 N 1 t) = tensorTotal (refAvgDeriv b 0 N 1 t 4 (firstEnergy N mass g))
    rw [hF]
    change _ = ∑ ys : Fin 3 → TorusSite N,
      shootEntryAvg b N t g 4 mass * quarticProfile b 0 N 1 t (Fin.cons 0 ys)
    rw [← mul_sum]
    change _ = shootEntryAvg b N t g 4 mass * tensorTotal (quarticProfile b 0 N 1 t)
    ring

/-- The coordinate defects of orders two and four vanish exactly for
the level-zero candidates. -/
public theorem shooting_entry_defects_zero (b N : ℕ) [NeZero b] [NeZero N] {mass g t : ℝ}
    (hmass : -1 ≤ mass) (hg : 0 < g) (hg₁ : g ≤ 1) (ht : 0 < t) :
    coordF2 b 0 N t (firstEnergy N mass g) 1 (shootEntryAvg b N t g 2 mass - t) = 0 ∧
    ∀ xs, coordF4 b 0 N t (firstEnergy N mass g) 1 (shootEntryAvg b N t g 4 mass / 6) xs = 0 := by
  constructor
  · rw [coordF2, shooting_entry_coordB b N hmass hg hg₁ ht,
      shooting_refInvDerivT_zero b N zero_lt_one ht, one_mul, shooting_smul_one,
      sub_self]
  · intro xs
    unfold coordF4
    rw [shooting_entry_quartic_avg b N hmass hg hg₁ ht]
    ring

end Phi44.Proofs
