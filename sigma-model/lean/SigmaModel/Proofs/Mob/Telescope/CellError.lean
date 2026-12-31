module

public import SigmaModel.Proofs.Mob.Telescope.LocalError
public import SigmaModel.Proofs.Mob.Telescope.Spatial
public import SigmaModel.Proofs.Mob.Normalizer.Direction
public import SigmaModel.Proofs.Mob.Nested.CellSums
public import SigmaModel.Proofs.Mass.MeanChord.Geometry

/-! From the direction estimates to the local derivative error, L5308–L5311. -/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobTelescope

noncomputable section

/-- The lifted cell direction agrees with the direction on the embedded square. -/
theorem lifted_dir {t w n s : ℕ} (a : Site t w) (q : Config (Site t w) n)
    (ht : s ≤ t) (hw : s ≤ w) :
    meanDir (mobCellSpins (s := s) a q) Finset.univ = meanDir q (square a s) := by
  unfold meanDir
  rw [MobNested.square_sum a (Or.inr ht) (Or.inr hw)]
  rfl

theorem measurable_cell {t w n s : ℕ} (a : Site t w) :
    Measurable (mobCellSpins (n := n) (s := s) a) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem continuous_ambient {ι : Type*} [Fintype ι] {n : ℕ} :
    Continuous (ambient (ι := ι) (n := n)) := continuous_pi fun x =>
  continuous_subtype_val.comp (continuous_apply x)

theorem measurable_direction {n L : ℕ} [NeZero L] (hL : 2 ≤ L) (ρ : ℝ → ℝ)
    (hρ : IsMobMollifier ρ) {c : ℝ} (hc : 0 < c) (B : ℕ → ℝ) (j : ℕ)
    (hB : ∀ k ≤ j, 1 < B k ∧ 3 * c * mobEpsilon (B k) < 1 / 2) :
    Measurable (fun q : Config (MobOffset (L ^ j)) n =>
      mobDirection (L := L) ρ c B j (ambient q)) :=
  ((MobDirectionSmooth.proof n L hL ρ hρ c hc B j hB).1.continuous.comp
    continuous_ambient).measurable

/-- Data used uniformly by all cells through the terminal level. -/
structure CellData (n L t w : ℕ) [NeZero L] (ρ : ℝ → ℝ) (c : ℝ)
    (B : ℕ → ℝ) (j : ℕ) : Prop where
  side : 2 ≤ L
  mollifier : IsMobMollifier ρ
  cutoff : 0 < c
  scale : ∀ k ≤ j, 1 < B k ∧ 3 * c * mobEpsilon (B k) < 1 / 2
  anti : ∀ i k, i ≤ k → k ≤ j → B k ≤ B i
  width : ∀ k ≤ j, L ^ k ≤ t ∧ L ^ k ≤ w

variable {n L t w : ℕ} [NeZero L] {ρ : ℝ → ℝ} {c : ℝ} {B : ℕ → ℝ} {j : ℕ}

/-- The same direction from the smooth recursion, at a specified cell. -/
@[expose] def cellY (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (i : ℕ) (a : Site t w)
    (q : Config (Site t w) n) : Amb n :=
  mobDirection (L := L) ρ c B i (ambient (mobCellSpins a q))

/-- The lifted microscopic direction at a cell. -/
@[expose] def cellE (L i : ℕ) (a : Site t w) (q : Config (Site t w) n) : Amb n :=
  meanDir (mobCellSpins (s := L ^ i) a q) Finset.univ

@[expose] def cellZ (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (i : ℕ) (a : Site t w)
    (q : Config (Site t w) n) : Amb n :=
  mobDirectionInput (L := L) ρ c B i (ambient (mobCellSpins a q))

@[expose] def cellV (B : ℕ → ℝ) (i : ℕ) (a : Site t w) (q : Config (Site t w) n) : Amb n :=
  mobChildDirections (s := L ^ costNextLevel B i) (d := L ^ (i - costNextLevel B i))
    (mobCellSpins (s := L ^ i) a q)

@[expose] def childCorner (a : Site t w) (s : ℕ) {d : ℕ} (u : MobOffset d) : Site t w :=
  a + (((s * u.1.val : ℕ) : ZMod t), ((s * u.2.val : ℕ) : ZMod w))

omit [NeZero L] in
theorem cellE_measurable (i : ℕ) (a : Site t w) :
    Measurable (cellE (n := n) L i a) :=
  (measurable_meanDir Finset.univ).comp (measurable_cell a)

theorem cellY_measurable (D : CellData n L t w ρ c B j) {i : ℕ} (hi : i ≤ j)
    (a : Site t w) : Measurable (cellY (n := n) (L := L) ρ c B i a) :=
  (measurable_direction D.side ρ D.mollifier D.cutoff B i
    (fun k hk => D.scale k (hk.trans hi))).comp (measurable_cell a)

theorem cellY_norm (D : CellData n L t w ρ c B j) {i : ℕ} (hi : i ≤ j)
    (a : Site t w) (q : Config (Site t w) n) :
    ‖cellY (L := L) ρ c B i a q‖ ≤ 1 :=
  ((MobDirectionSmooth.proof n L D.side ρ D.mollifier c D.cutoff B i
    (fun k hk => D.scale k (hk.trans hi))).2 (mobCellSpins a q)).1

theorem cellY_normalize {i : ℕ} (hi : i ≠ 0) (a : Site t w) (q : Config (Site t w) n) :
    cellY (L := L) ρ c B i a q = mobNormalize ρ c (B i) (cellZ (L := L) ρ c B i a q) := by
  rw [cellY, direction_eq ρ c B hi]
  rfl

theorem cellZ_average {i : ℕ} (hi : i ≠ 0) (a : Site t w) (q : Config (Site t w) n) :
    cellZ (L := L) ρ c B i a q =
      (Fintype.card (MobOffset (L ^ (i - costNextLevel B i))) : ℝ)⁻¹ •
        ∑ u : MobOffset (L ^ (i - costNextLevel B i)),
          cellY (L := L) ρ c B (costNextLevel B i)
            (childCorner a (L ^ costNextLevel B i) u) q := by
  let k := costNextLevel B i
  have hr : L ^ k * L ^ (i - k) = L ^ i := level_factor (next_lt B hi).le
  unfold cellZ mobDirectionInput mobChildAverage
  rw [offset_card]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  unfold cellY childCorner
  congr 1
  funext x
  exact congrArg Subtype.val (child_cell hr a q u x)

theorem cellV_average {i : ℕ} (hi : i ≠ 0) (a : Site t w) (q : Config (Site t w) n) :
    cellV (L := L) B i a q =
      (Fintype.card (MobOffset (L ^ (i - costNextLevel B i))) : ℝ)⁻¹ •
        ∑ u : MobOffset (L ^ (i - costNextLevel B i)),
          cellE L (costNextLevel B i) (childCorner a (L ^ costNextLevel B i) u) q := by
  let k := costNextLevel B i
  have hr : L ^ k * L ^ (i - k) = L ^ i := level_factor (next_lt B hi).le
  unfold cellV mobChildDirections
  rw [offset_card]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  unfold cellE childCorner
  congr 1
  funext x
  exact child_cell hr _ _ _ _

theorem CellData.quarter (D : CellData n L t w ρ c B j) :
    CellData n L t w ρ (c / 4) B j := by
  refine ⟨D.side, D.mollifier, by have := D.cutoff; positivity,
    fun k hk => ⟨(D.scale k hk).1, ?_⟩, D.anti, D.width⟩
  have hs := (D.scale k hk).2
  linarith

theorem cellZ_norm (D : CellData n L t w ρ c B j) {i : ℕ} (hi : i ≤ j) (hi0 : i ≠ 0)
    (a : Site t w) (q : Config (Site t w) n) :
    ‖cellZ (L := L) ρ c B i a q‖ ≤ 1 := by
  rw [cellZ_average hi0]
  exact average_norm_le _ fun u => cellY_norm D ((next_lt B hi0).le.trans hi) _ q

theorem cellV_norm {i : ℕ} (hi0 : i ≠ 0) (a : Site t w) (q : Config (Site t w) n) :
    ‖cellV (L := L) B i a q‖ ≤ 1 := by
  rw [cellV_average hi0]
  exact average_norm_le _ fun _ => meanDir_norm_le _ _

theorem cellZ_measurable (D : CellData n L t w ρ c B j) {i : ℕ}
    (hi : i ≤ j) (hi0 : i ≠ 0) (a : Site t w) :
    Measurable (cellZ (n := n) (L := L) ρ c B i a) := by
  change Measurable (fun q => cellZ (L := L) ρ c B i a q)
  simp_rw [cellZ_average hi0]
  exact (Finset.measurable_sum _ fun u _ =>
    cellY_measurable D ((next_lt B hi0).le.trans hi) (childCorner a _ u)).const_smul
      ((Fintype.card (MobOffset (L ^ (i - costNextLevel B i))) : ℝ)⁻¹)

theorem cellV_measurable {i : ℕ} (hi0 : i ≠ 0) (a : Site t w) :
    Measurable (cellV (n := n) (L := L) B i a) := by
  change Measurable (fun q => cellV (L := L) B i a q)
  simp_rw [cellV_average hi0]
  exact (Finset.measurable_sum _ fun u _ => cellE_measurable (n := n) (L := L) _
    (childCorner a _ u)).const_smul ((Fintype.card (MobOffset (L ^ (i - costNextLevel B i))) : ℝ)⁻¹)

variable {μ : Measure (Config (Site t w) n)} {p : ℝ}

theorem cellZ_moment {i : ℕ} (hi0 : i ≠ 0) (a : Site t w) (hp : 1 ≤ p)
    (K : ℝ≥0∞)
    (h : ∀ a', eLpNorm (fun q => cellY (L := L) ρ c B (costNextLevel B i) a' q -
      cellE L (costNextLevel B i) a' q) (ENNReal.ofReal p) μ ≤ K) :
    eLpNorm (fun q => cellZ (L := L) ρ c B i a q - cellV (L := L) B i a q)
      (ENNReal.ofReal p) μ ≤ K := by
  simp_rw [cellZ_average hi0, cellV_average hi0, ← smul_sub, ← Finset.sum_sub_distrib]
  exact eLpNorm_average_le μ hp _ K fun _ => h _

/-- Local matrix error at a nonzero level of the selected path. -/
@[expose] def cellDelta (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (i : ℕ) (a : Site t w)
    (q : Config (Site t w) n) : Matrix (Fin n) (Fin n) ℝ :=
  localError ρ c (B i) (cellZ (L := L) ρ c B i a q) (cellE L i a q)
    ‖cellV (L := L) B i a q‖

theorem cellDelta_measurable (D : CellData n L t w ρ c B j) {i : ℕ} (hi : i ≤ j)
    (hi0 : i ≠ 0) (a : Site t w) :
    Measurable (cellDelta (n := n) (L := L) ρ c B i a) := by
  unfold cellDelta localError
  apply Measurable.sub
  · have hd := (MobNormalizer.proof.2 n ρ D.mollifier c (B i) D.cutoff
      (D.scale i hi).1 (D.scale i hi).2).1.continuous_fderiv (by simp)
    have hcont : Continuous (adjointMatrix (n := n)) := by
      apply LipschitzWith.continuous (K := 1)
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, dist_eq_norm, ← adjointMatrix_sub, norm_adjointMatrix]
      simp
    exact (hcont.comp hd).measurable.comp (cellZ_measurable D hi hi0 a)
  · have hden : Measurable (fun q : Config (Site t w) n =>
        (mobDenom ρ c (B i) ‖cellV (L := L) B i a q‖)⁻¹) := by
      have hpos : c * mobEpsilon (B i) ≠ 0 := by
        have := D.cutoff
        have := (D.scale i hi).1
        unfold mobEpsilon
        positivity
      exact ((MobNormalizer.denom_smooth D.mollifier hpos).continuous.measurable.comp
        (cellV_measurable hi0 a).norm).inv
    have hproj : Continuous (mobProjection (n := n)) := by
      unfold mobProjection
      fun_prop
    exact hden.smul (hproj.measurable.comp (cellE_measurable (L := L) i a))

theorem cellDelta_moment (D : CellData n L t w ρ c B j) {i : ℕ} (hi : i ≤ j)
    (hi0 : i ≠ 0) (a : Site t w) (hp : 1 ≤ p) (K : ℝ≥0∞)
    (h : ∀ k ≤ j, ∀ a', eLpNorm (fun q => cellY (L := L) ρ c B k a' q -
      cellE L k a' q) (ENNReal.ofReal p) μ ≤ K)
    (h' : ∀ k ≤ j, ∀ a', eLpNorm (fun q => cellY (L := L) ρ (c / 4) B k a' q -
      cellE L k a' q) (ENNReal.ofReal p) μ ≤ K) :
    eLpNorm (cellDelta (L := L) ρ c B i a) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (40 + 32 / (c * mobEpsilon (B i))) * (K + K + K + K) := by
  let f := fun (q : Config (Site t w) n) => ‖cellY (L := L) ρ c B i a q - cellE L i a q‖
  let g := fun (q : Config (Site t w) n) => ‖cellY (L := L) ρ (c / 4) B i a q - cellE L i a q‖
  let u := fun (q : Config (Site t w) n) => ‖cellZ (L := L) ρ c B i a q - cellV (L := L) B i a q‖
  let v := fun (q : Config (Site t w) n) =>
    ‖cellZ (L := L) ρ (c / 4) B i a q - cellV (L := L) B i a q‖
  have hcoef : 0 ≤ 40 + 32 / (c * mobEpsilon (B i)) := by
    have := D.cutoff
    have := (D.scale i hi).1
    unfold mobEpsilon
    positivity
  have hf : Measurable f := ((cellY_measurable D hi a).sub (cellE_measurable _ _)).norm
  have hg : Measurable g :=
    ((cellY_measurable D.quarter hi a).sub (cellE_measurable _ _)).norm
  have hu : Measurable u :=
    ((cellZ_measurable D hi hi0 a).sub (cellV_measurable hi0 a)).norm
  have hv : Measurable v :=
    ((cellZ_measurable D.quarter hi hi0 a).sub (cellV_measurable hi0 a)).norm
  have hff : eLpNorm f (ENNReal.ofReal p) μ ≤ K := by
    rw [show f = fun q => ‖cellY (L := L) ρ c B i a q - cellE L i a q‖ by rfl,
      eLpNorm_norm (fun q => cellY (L := L) ρ c B i a q - cellE L i a q)
        ((cellY_measurable D hi a).sub (cellE_measurable _ _)).aestronglyMeasurable]
    exact h i hi a
  have hgg : eLpNorm g (ENNReal.ofReal p) μ ≤ K := by
    rw [show g = fun q => ‖cellY (L := L) ρ (c / 4) B i a q - cellE L i a q‖ by rfl,
      eLpNorm_norm (fun q => cellY (L := L) ρ (c / 4) B i a q - cellE L i a q)
        ((cellY_measurable D.quarter hi a).sub (cellE_measurable _ _)).aestronglyMeasurable]
    exact h' i hi a
  have huu : eLpNorm u (ENNReal.ofReal p) μ ≤ K := by
    rw [show u = fun q => ‖cellZ (L := L) ρ c B i a q - cellV (L := L) B i a q‖ by rfl,
      eLpNorm_norm (fun q => cellZ (L := L) ρ c B i a q - cellV (L := L) B i a q)
        ((cellZ_measurable D hi hi0 a).sub (cellV_measurable hi0 a)).aestronglyMeasurable]
    exact cellZ_moment hi0 a hp K (h _ ((next_lt B hi0).le.trans hi))
  have hvv : eLpNorm v (ENNReal.ofReal p) μ ≤ K := by
    rw [show v = fun q => ‖cellZ (L := L) ρ (c / 4) B i a q - cellV (L := L) B i a q‖ by rfl,
      eLpNorm_norm (fun q => cellZ (L := L) ρ (c / 4) B i a q - cellV (L := L) B i a q)
        ((cellZ_measurable D.quarter hi hi0 a).sub (cellV_measurable hi0 a)).aestronglyMeasurable]
    exact cellZ_moment hi0 a hp K (h' _ ((next_lt B hi0).le.trans hi))
  have hdom q : ‖cellDelta (L := L) ρ c B i a q‖ ≤
      (40 + 32 / (c * mobEpsilon (B i))) * (f q + g q + u q + v q) := by
    unfold cellDelta
    have hh := localError_two_normalizations D.mollifier D.cutoff
      (D.scale i hi).1 (D.scale i hi).2
      (cellZ (L := L) ρ c B i a q) (cellZ (L := L) ρ (c / 4) B i a q)
      (cellV (L := L) B i a q) (cellE L i a q) (cellZ_norm D hi hi0 a q)
      (cellV_norm hi0 a q) (meanDir_cases _ _)
    rw [← cellY_normalize hi0, ← cellY_normalize hi0] at hh
    exact hh
  have hmeas := cellDelta_measurable D hi hi0 a
  calc
    _ ≤ eLpNorm ((40 + 32 / (c * mobEpsilon (B i))) • (f + g + u + v))
        (ENNReal.ofReal p) μ := by
      apply eLpNorm_mono hmeas.aestronglyMeasurable
      intro q
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg
        (by dsimp [f, g, u, v]; positivity)]
      exact hdom q
    _ ≤ _ := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hcoef]
      gcongr
      exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans
        (add_le_add ((eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans
          (add_le_add ((eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans
            (add_le_add hff hgg)) huu)) hvv)

end

end SigmaModel.MobTelescope




