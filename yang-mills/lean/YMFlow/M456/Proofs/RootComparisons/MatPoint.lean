module

public import YMFlow.M456.Proofs.RootComparisons.GapL2
public import YMFlow.M456.Proofs.RootComparisons.KBlock
public import YMFlow.M456.Proofs.RootComparisons.Curl
public import YMFlow.Lib.SUChart.SUChart02

/-!
# x.rootcomparisons: (e.rootmatrix), pointwise

`α⁻¹cgm_m(U^♮) = α⁻¹Hess(H_m - S_m)(U^♮) + α⁻¹(Hess S_m(U^♮) - αK_m[U^♮]) + K_m[U^♮]`: the first block is bounded by
the coordinate derivatives of Statement 5.10 at `U` (gauge invariance), the second by (e.farterms) at `U^♮`, the
third against `K_m(e,e')` by `KBlock`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem blockOf_decomp {L : ℕ+} {α : ℝ} (hα : α ≠ 0) (G S T : Matrix (LinkIdx L N) (LinkIdx L N) ℝ)
    (x y : Link (Torus L)) (k0 : ℝ) :
    blockOf (α⁻¹ • (G + S)) x y - k0 • (1 : Matrix (LieIdx N) (LieIdx N) ℝ) =
      α⁻¹ • blockOf G x y + α⁻¹ • blockOf (S - α • T) x y +
        (blockOf T x y - k0 • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) := by
  ext a b
  simp only [blockOf, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- (e.rootmatrix), pointwise. -/
theorem mat_pointwise (hN : 0 < N) (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V) (F : Flow K) (m : ℕ) (hm : F.Def m) (hH : GaugeInv (F.energyAt m hm))
    (hg : IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ)
    (hcgm : ∀ V B, F.cgm m hm V B = vHess (F.energyAt m hm) V B) {cL CL : ℝ}
    (hLM : ∀ (U : Field (Torus (F.side m)) (SU N)) (e : Link (Torus (F.side m))),
      ∑ f, matOpNorm (blockOf (formMat (vHess (F.S m hm) U) - F.βs m • F.Ktransported m U) e f) ≤
        CL + CL * F.βs m * ∑ p : Plaq (Torus (F.side m)),
          Real.exp (-(cL * (plaqVertDist e.1 p : ℝ))) * absSU (hol U p))
    (hβ : 0 < F.βs m) (z : Pt (Torus (F.side m))) (r : ℕ) (U : Field (Torus (F.side m)) (SU N))
    (x y : Link (Torus (F.side m))) (k0 : ℝ) :
    matOpNorm (blockOf ((F.βs m)⁻¹ • formMat (F.cgm m hm (rootedField z r U))) x y -
        k0 • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) ≤
      (F.βs m)⁻¹ * gapMaj F m hm x y U +
        (F.βs m)⁻¹ * (CL + CL * F.βs m * ∑ p : Plaq (Torus (F.side m)),
          Real.exp (-(cL * (plaqVertDist x.1 p : ℝ))) * absSU (hol U p)) +
        (Fintype.card (LieIdx N) : ℝ) ^ 2 *
          (|perKern (F.side m) (F.side m) (Kseq K.params m) x y - k0| +
            2 * |k0| * ‖Lib.SUChart.mat (transportProd (rootedField z r U) x.1 y.1) - 1‖) := by
  set V := rootedField z r U
  set α := F.βs m
  have hform : formMat (F.cgm m hm V) =
      formMat (vHess (SmoothEnergy.gap F m hm) V) + formMat (vHess (F.S m hm) V) := by
    ext i j
    simp only [formMat, Matrix.add_apply]
    have : F.cgm m hm V = vHess (F.energyAt m hm) V := funext (hcgm V)
    rw [this]
    exact bilinOf_energy F m hm hg V _ _
  rw [hform, blockOf_decomp hβ.ne' _ _ (F.Ktransported m V)]
  have hinv : 0 ≤ α⁻¹ := inv_nonneg.2 hβ.le
  refine (matOpNorm_add_le _ _).trans ?_
  refine add_le_add ((matOpNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · rw [matOpNorm_smul, abs_of_nonneg hinv]
    exact mul_le_mul_of_nonneg_left (gap_block_le F m hm hH hg (torusTreeGauge z r U) U x y) hinv
  · rw [matOpNorm_smul, abs_of_nonneg hinv]
    refine mul_le_mul_of_nonneg_left ?_ hinv
    refine (Finset.single_le_sum (f := fun f => matOpNorm (blockOf (formMat (vHess (F.S m hm) V) -
      α • F.Ktransported m V) x f)) (fun f _ => matOpNorm_nonneg _) (Finset.mem_univ y)).trans ?_
    refine (hLM V x).trans (le_of_eq ?_)
    congr 2
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [absSU_hol_rooted hconj]
  · exact kblock_le hN (Kseq K.params m) V x y k0

end YMFlow.M456.Proofs.RootComparisons
