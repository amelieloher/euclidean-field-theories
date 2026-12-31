module

public import SigmaModel.Proofs.Mob.Matrix.Gram
public import SigmaModel.Proofs.Mob.Matrix.Conditional
public import SigmaModel.Proofs.Mob.Matrix.TraceComparison
public import SigmaModel.Proofs.Cost.Tuples.Relabel
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Model.Literal.SquareGeometry
public import SigmaModel.Proofs.Mass.MeanChord.Geometry

/-! The conditional square and trace estimates for MobMatrix, L5364–L5377. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobMatrix

open FormCalc Bg CostTuples

/-- The adjacent direction is unaffected by changes inside the square. -/
theorem rightDir_glue {R n s : ℕ} [NeZero R] (hs : 2 * s ≤ R) (a : Site R R)
    (η : Config (Site R R) n) (q : Config (square a s) n) :
    mobRightDir a s (glue (square a s) q η) = mobRightDir a s η := by
  have hd := (SquareGeometry.proof R s a (by omega)).2 hs
  have hsum : (∑ x ∈ square (a + ((s : ZMod R), 0)) s,
      (glue (square a s) q η x : Amb n)) =
      ∑ x ∈ square (a + ((s : ZMod R), 0)) s, (η x : Amb n) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hout : x ∉ square a s := fun h => Finset.disjoint_left.mp hd h hx
    simp [glue, hout]
  simp only [mobRightDir, meanDir, hsum]

/-- The discrepancy as a function on the microscopic configuration. -/
@[expose] noncomputable def directionError {R n s : ℕ} (a : Site R R)
    (y : (MobOffset s → Amb n) → Amb n) (t : ℝ) (q : Config (Site R R) n) : ℝ :=
  2 * ‖y (ambient (mobCellSpins a q)) - mobRightDir a s q‖ +
    ‖mobGram t y (mobCellSpins a q) - mobProjection (mobRightDir a s q)‖

/-- The conditional gradient comparison, with the freeze of the adjacent spin. -/
theorem square_direction_lower {R n s : ℕ} [NeZero R] (hn : 0 < n)
    (hs : 0 < s) (hfit : 2 * s ≤ R) (β : ℝ) (a : Site R R)
    (y : (MobOffset s → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (heq : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q,
      y (ambient (rotConfig g q)) = g (y (ambient q)))
    (η : Config (Site R R) n) (he : ‖mobRightDir a s η‖ = 1)
    {t w : ℝ} (ht : 0 < t) (hw : 0 ≤ w)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    ‖Matrix.toEuclideanLin A (mobRightDir a s η)‖ ^ 2 -
      (∫ q, directionError a y t (glue (square a s) q η) ∂condLaw β (square a s) η) *
        soNormSq A ≤ squareCost β η a s w A / t := by
  classical
  let Q := square a s
  let e := squareEquiv a (show s ≤ R by omega)
  let read (q : Config Q n) : Config (MobOffset s) n := fun x => q (e x)
  let ν := (condLaw β Q η).map read
  have hm : Measurable read := Measurable.of_eval fun x => measurable_pi_apply (e x)
  have := isProbabilityMeasure_condLaw hn β Q η
  have : IsProbabilityMeasure ν := by
    constructor
    change (Measure.map read (condLaw β Q η)) Set.univ = 1
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp
  have hc : 0 < Fintype.card (MobOffset s) := by
    simp [Nat.mul_pos hs hs]
  have h := direction_cost_lower ν hc y hy heq (mobRightDir a s η) he ht hw A hA
  have hr := rotCost_relabel e.symm (ν := ν) (μ := condLaw β Q η)
    (show MeasurePreserving read (condLaw β Q η) ν from ⟨hm, rfl⟩) w A
  rw [← hr] at h
  have hread (q : Config Q n) : mobCellSpins a (glue Q q η) = read q := by
    funext x
    change glue Q q η (e x) = q (e x)
    simp [glue]
  have hc' : Continuous (fun q : Config (MobOffset s) n =>
      2 * ‖y (ambient q) - mobRightDir a s η‖ +
        ‖mobGram t y q - mobProjection (mobRightDir a s η)‖) :=
    (continuous_const.mul ((hy.continuous.comp (continuous_pi fun x =>
      continuous_subtype_val.comp (continuous_apply x))).sub continuous_const).norm).add
        (((continuous_gram y hy t).sub continuous_const).norm)
  rw [show (∫ q, 2 * ‖y (ambient q) - mobRightDir a s η‖ +
      ‖mobGram t y q - mobProjection (mobRightDir a s η)‖ ∂ν) =
      ∫ q, directionError a y t (glue Q q η) ∂condLaw β Q η by
    rw [integral_map hm.aemeasurable hc'.aestronglyMeasurable]
    have hright (q : Config Q n) : mobRightDir a s (glue Q q η) =
        mobRightDir a s η := rightDir_glue hfit a η q
    simp only [directionError, hread, hright]] at h
  exact h

private theorem rotation_cost_mono {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (hc : 0 < Fintype.card ι)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    {w w' : ℝ} (hw : 0 ≤ w) (hle : w ≤ w') :
    rotCost ν w A ≤ rotCost ν w' A := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hc
  have h := ((LinkCosts.proof ι n ν hc).1 A hA).2
  apply (mul_le_mul_iff_right₀ hcard).mp
  rw [h w hw, h w' (hw.trans hle)]
  exact (ResidualPenaltyLimit.proof ℝ _ _ (extGraph ℝ ν (fun _ => 1) 1)).1
    (oneCls ℝ ν (rotField A)) w w' hw hle

/-- The trace envelope at the largest penalty controls every smaller penalty. -/
theorem square_trace_bound {R n s : ℕ} [NeZero R] (hn : 3 ≤ n) (hs : 0 < s)
    (hfit : s ≤ R) (β : ℝ) (a : Site R R) (η : Config (Site R R) n)
    {t w w' G : ℝ} (ht : 0 < t) (hw : 0 ≤ w) (hww' : w ≤ w')
    (hG : traceCost (condLaw β (square a s) η) w' / (((n : ℝ) - 1) * t) - 1 ≤ G) :
    traceCost (condLaw β (square a s) η) w / t - ((n : ℝ) - 1) ≤ ((n : ℝ) - 1) * G := by
  have hc : 0 < Fintype.card (square a s) := by
    rw [Fintype.card_coe, (SquareGeometry.proof R s a hfit).1]
    positivity
  have := isProbabilityMeasure_condLaw (show 0 < n by omega) β (square a s) η
  have hmono : traceCost (condLaw β (square a s) η) w ≤
      traceCost (condLaw β (square a s) η) w' := by
    unfold traceCost
    exact Finset.sum_le_sum fun p _ => rotation_cost_mono _ hc _
      (CostPathLength.plane_skew _ _) hw hww'
  have hd : 0 < (n : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hb : traceCost (condLaw β (square a s) η) w' ≤ (G + 1) * (((n : ℝ) - 1) * t) :=
    (div_le_iff₀ (mul_pos hd ht)).mp (by linarith)
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ ht).2
  nlinarith only [hmono, hb]

/-- The two discrepancy moments combine with weights two and one. -/
theorem directionError_bound {R n s : ℕ} [NeZero R] (a : Site R R)
    (y : (MobOffset s → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (t β p δ : ℝ) (hp : 1 ≤ p) (hδ : 0 ≤ δ)
    (h1 : eLpNorm (fun q => y (ambient (mobCellSpins a q)) - mobRightDir a s q)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal δ)
    (h2 : eLpNorm (fun q => mobGram t y (mobCellSpins a q) -
      mobProjection (mobRightDir a s q)) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal δ) :
    Measurable (directionError a y t) ∧ (∀ q, 0 ≤ directionError a y t q) ∧
    eLpNorm (directionError a y t) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (3 * δ) := by
  let μ := torusLaw β R R n
  let f := fun q : Config (Site R R) n =>
    y (ambient (mobCellSpins a q)) - mobRightDir a s q
  let g := fun q : Config (Site R R) n =>
    mobGram t y (mobCellSpins a q) - mobProjection (mobRightDir a s q)
  have hcell : Continuous (mobCellSpins (s := s) (n := n) a) :=
    continuous_pi fun x => continuous_apply (mobSite a x)
  have hm : Measurable (mobRightDir (n := n) a s) := measurable_meanDir _
  have hf : Measurable f := (hy.continuous.comp ((continuous_pi fun x =>
    continuous_subtype_val.comp (continuous_apply x)).comp hcell)).measurable.sub hm
  have hproj : Continuous (mobProjection (n := n)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_const.sub ((EuclideanSpace.proj i).continuous.mul
      (EuclideanSpace.proj j).continuous)
  have hg : Measurable g := ((continuous_gram y hy t).comp hcell).measurable.sub
    (hproj.measurable.comp hm)
  refine ⟨(measurable_const.mul hf.norm).add hg.norm,
    fun q => add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _), ?_⟩
  change eLpNorm ((2 : ℝ) • (fun q => ‖f q‖) + fun q => ‖g q‖)
    (ENNReal.ofReal p) μ ≤ _
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
    eLpNorm_norm _ hf.aestronglyMeasurable, eLpNorm_norm _ hg.aestronglyMeasurable]
  calc
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal δ + ENNReal.ofReal δ := by
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ← ENNReal.ofReal_add (by positivity) hδ]
      congr 1
      ring

end SigmaModel.MobMatrix
