module

public import SigmaModel.Proofs.Mob.ProjectionGram.GramTelescope
public import SigmaModel.Proofs.Mob.ProjectionGram.MatrixMoment

/-! Initial projection and final Gram at the root cell, L5324–L5333. -/

public section

open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

variable {t w n L : ℕ} [NeZero L]
variable {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
variable {ρ : ℝ → ℝ} {c : ℝ} {B : ℕ → ℝ} {J p : ℕ} {E C : ℝ}
variable (h : PathBounds (L := L) (μ := μ) ρ c B J p E C)

omit [NeZero L] in
private theorem root_measurable (k : ℕ) (a : Site t w) (x : Amb n) :
    Measurable (fun q : Config (Site t w) n =>
      toEuclideanLin (mobProjection (cellDir (L := L) k a q)) x) := by
  have hh : Measurable ((fun z : Matrix (Fin n) (Fin n) ℝ × Amb n =>
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) z.1 z.2) ∘
        fun q : Config (Site t w) n => (mobProjection (cellDir (L := L) k a q), x)) :=
    (Matrix.continuous_uncurry_toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).measurable.comp
      ((measurable_projection.comp (measurable_cellDir k a)).prodMk measurable_const)
  convert hh using 1
  funext q
  exact (congrArg (fun f : Amb n →ₗ[ℝ] Amb n => f x)
    (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _)).symm

include h in
omit [IsProbabilityMeasure μ] in
private theorem root_incoming {k : ℕ} (hk : k ≤ J) (a : Site t w)
    (x : Amb n) (hx : ‖x‖ ≤ 1) :
    Incoming (L := L) (B := B) (E := E) k (fun _ : Unit => a)
      (fun _ q => toEuclideanLin (mobProjection (cellDir (L := L) k a q)) x) := by
  refine ⟨fun _ => root_measurable k a x, ?_, ?_⟩
  · intro i q
    rw [← action_mul, projection_sq _ (cellDir_cases _ _ _)]
  · intro _ i q
    exact ((projection_vector_norm _ _ (cellDir_norm _ _ _)).trans hx).trans
      (Real.one_le_rpow (h.B_large k hk) h.E_nonneg)

private theorem terminal_root (k : ℕ) (a : Site t w) (v : Amb n)
    (i : Unit × MobOffset (L ^ k)) (q : Config (Site t w) n) :
    terminal (L := L) (ρ := ρ) (c := c) (B := B) k (fun _ : Unit => a)
        (fun _ q => toEuclideanLin (mobProjection (cellDir (L := L) k a q)) v) i q =
      toEuclideanLin (cellProduct ρ c B k a q i.2) v := by
  rw [terminal, ← action_mul, product_right_cellDir]

include h in
theorem root_power {k : ℕ} (hk : k ≤ J) (a : Site t w) (x : Amb n) (hx : ‖x‖ ≤ 1) :
    meanPower μ (4*p) (fun i q => ‖toEuclideanLin (cellProduct (L := L) ρ c B k a q i) x‖) ≤
      Real.exp (relativeSum B k) * (1 + C ^ (3*(2*E*(4*p))+3)) := by
  let W := fun (_ : Unit) (q : Config (Site t w) n) =>
    toEuclideanLin (mobProjection (cellDir (L := L) k a q)) x
  have hW := root_incoming h hk a x hx
  have hh := terminal_power h k hk Unit (fun _ => a) W hW
  simp_rw [W, terminal_root] at hh
  have hM : meanPower μ (4*p) (fun i q => ‖W i q‖) ≤ 1 :=
    meanPower_le_one (by positivity) _ (fun i => (hW.measurable i).norm)
      (fun _ _ => norm_nonneg _) (fun _ q => (projection_vector_norm _ _
        (cellDir_norm _ _ _)).trans hx)
  unfold meanPower at hh hM ⊢
  dsimp only [W] at hM
  rw [avg_prod, avg_single ()] at hh
  exact (le_add_of_nonneg_right (Real.rpow_nonneg h.C_nonneg _)).trans
    (hh.trans (mul_le_mul_of_nonneg_left (add_le_add hM le_rfl) (Real.exp_nonneg _)))

/-- Gram error on lifted offsets before comparing the parent direction with the square readout. -/
@[expose] def cellGramError (k : ℕ) (a : Site t w) (q : Config (Site t w) n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Fintype.card (MobOffset (L ^ k)) : ℝ)⁻¹ •
    ∑ i : MobOffset (L ^ k), (cellProduct (L := L) ρ c B k a q i).transpose *
      cellProduct (L := L) ρ c B k a q i -
      mobProjection (cellDir (L := L) k a q)

theorem cellGramError_symm (k : ℕ) (a : Site t w) (q : Config (Site t w) n) :
    (cellGramError (L := L) (ρ := ρ) (c := c) (B := B) k a q).transpose =
      cellGramError (L := L) (ρ := ρ) (c := c) (B := B) k a q := by
  simp [cellGramError, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_sum,
    Matrix.transpose_mul, projection_symm]

theorem cellGramError_quad (k : ℕ) (a : Site t w) (q : Config (Site t w) n) (x : Amb n) :
    inner ℝ x (toEuclideanLin (cellGramError (L := L) (ρ := ρ) (c := c) (B := B) k a q) x) =
      avg (fun i => ‖toEuclideanLin (cellProduct (L := L) ρ c B k a q i) x‖ ^ 2) -
      ‖toEuclideanLin (mobProjection (cellDir (L := L) k a q)) x‖ ^ 2 := by
  unfold cellGramError avg
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, inner_sub_right, real_inner_smul_right, inner_sum, gram_quad,
    projection_quad _ _ (cellDir_cases _ _ _)]

include h in
theorem root_gram {k : ℕ} (hk : k ≤ J) (a : Site t w) (x : Amb n) (hx : ‖x‖ ≤ 1) :
    eLpNorm (fun q => inner ℝ x (toEuclideanLin (cellGramError (L := L) (ρ := ρ)
      (c := c) (B := B) k a q) x)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
      (C * Real.exp (relativeSum B k) * (2 + C ^ (3*(2*E*(4*p))+3)) * gramSum B k) := by
  let W := fun (_ : Unit) (q : Config (Site t w) n) =>
    toEuclideanLin (mobProjection (cellDir (L := L) k a q)) x
  have hW := root_incoming h hk a x hx
  have hh := terminal_gram h k hk Unit (fun _ => a) W hW
  simp_rw [W, terminal_root] at hh
  have hf (q : Config (Site t w) n) :
      avg (fun i : Unit × MobOffset (L ^ k) =>
        ‖toEuclideanLin (cellProduct (L := L) ρ c B k a q i.2) x‖ ^ 2) =
      avg (fun i : MobOffset (L ^ k) =>
        ‖toEuclideanLin (cellProduct (L := L) ρ c B k a q i) x‖ ^ 2) := by
    rw [avg_prod, avg_single ()]
  simp_rw [hf, avg_const, ← cellGramError_quad] at hh
  have hM : meanPower μ (4*p) (fun i q => ‖W i q‖) ≤ 1 :=
    meanPower_le_one (by positivity) _ (fun i => (hW.measurable i).norm)
      (fun _ _ => norm_nonneg _) (fun _ q => (projection_vector_norm _ _
        (cellDir_norm _ _ _)).trans hx)
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hS : 0 ≤ gramSum B k := selected_sum_nonneg B k _ fun l hl =>
    zero_le_one.trans (h.B_large l (hl.trans hk))
  apply mul_le_mul_of_nonneg_right _ hS
  apply mul_le_mul_of_nonneg_left _ (by positivity [h.C_nonneg])
  linarith [hM]

end

end SigmaModel.MobProjectionGramAux
