module

public import SigmaModel.Proofs.Spin.Prediction.Transfer
public import SigmaModel.Proofs.Spin.Prediction.Paths
public import SigmaModel.Proofs.Cost.FixedPrediction.ChordBounds
public import SigmaModel.Proofs.Spin.Grouped.Lp
public import SigmaModel.Proofs.Tools.Place.Stencil

/-!
# Input, parent and output chords under the actual two-level law (L3572, L3582).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory ProbabilityTheory SpinPredictionBounds
open scoped ENNReal NNReal

theorem adjacent_preserving {n j : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {A : ℕ → ℝ}
    (hn : 3 ≤ n) (hX : X.IsCompatible g j)
    (hr : ∀ i < j, (g i).IsRegular A ∧ 0 < b i) (i : Fin j) :
    MeasurePreserving (fun q : X.LocHistory j n => (q i.castSucc,q i.succ))
      (X.locHistoryLaw g b β j) (X.spinJoint g b β i) :=
  (joint_swap (i := i.val) hn (fun k hk => hX k (by omega))
    (fun k hk => hr k (by omega))).comp (Tools.history_adjacent_measurePreserving
      (β := β) hn hX hr i)

/-- A bound for a lifted chord in the actual joint law follows from its spatial
bond bounds and one parent bond. -/
theorem input_to_parent_moment {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    [Fintype G] [Fintype G'] {n : ℕ} (T : Periods G) (T' : Periods G') (g : StepGrid)
    (μ : Measure (Config G n × Config G' n)) (p : ℝ≥0) (hp : 1 ≤ p)
    (D : ℝ) (hD : 0 ≤ D)
    (hsp : ∀ x (d : Fin 2), eLpNorm (fun q : Config G n × Config G' n =>
      (q.1 (T.proj (x+unitStep d)) : Amb n)-q.1 (T.proj x)) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal D)
    (hpch : ∀ o : Lattice, SpinLpLe μ p (fun q : Config G n × Config G' n =>
      (q.1 (T.proj o) : Amb n)-q.2 (T'.proj (g.index o))) D)
    (x o : Lattice) :
    SpinLpLe μ p (fun q => (q.1 (T.proj x) : Amb n)-q.2 (T'.proj (g.index o)))
      (D * (1+2*euclNorm (x-o))) := by
  let f := fun x : Lattice => fun q : Config G n × Config G' n => (q.1 (T.proj x) : Amb n)
  have hf (x : Lattice) : StronglyMeasurable (f x) := by
    dsimp [f]
    fun_prop
  have hpath : SpinLpLe μ p (f x - f o) (2*D*euclNorm (x-o)) :=
    ⟨(hf x).sub (hf o), spatial_path_moment μ p hp f hf D hD hsp o x⟩
  have hsum := lp_sub_triangle hp (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hD
    hpath (hpch o)
  have he : (f x - f o) + (fun q : Config G n × Config G' n =>
      (q.1 (T.proj o) : Amb n) - q.2 (T'.proj (g.index o))) =
      fun q => (q.1 (T.proj x) : Amb n)-q.2 (T'.proj (g.index o)) := by
    ext q
    simp only [f,Pi.add_apply,Pi.sub_apply]
    abel
  rw [he] at hsum
  convert hsum using 1
  unfold euclNorm
  ring

/-- Move parent moments from an enclosing history to the adjacent marginal. -/
theorem parent_joint_moment {n j : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ} (hn : 3 ≤ n)
    (hX : X.IsCompatible g j) (hr : ∀ i < j, (g i).IsRegular Ag ∧ 0 < b i)
    (i : Fin j) (p : ℝ≥0) (D : ℝ)
    (h : ∀ x : X.Grp i, eLpNorm (CostFixedPrediction.chordVector (n := n) g i (.inr x))
      (p:ℝ≥0∞) (X.locHistoryLaw g b β j) ≤ ENNReal.ofReal D) (o : Lattice) :
    SpinLpLe (X.spinJoint (n := n) g b β i) p
      (fun q => (q.1 ((X.per i).proj o) : Amb n) - q.2 ((X.per (i+1)).proj ((g i).index o)))
      D := by
  let f := fun q : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
    (q.1 ((X.per i).proj o) : Amb n) - q.2 ((X.per (i+1)).proj ((g i).index o))
  have hf : Continuous f := by dsimp [f]; fun_prop
  refine ⟨hf.stronglyMeasurable, ?_⟩
  have hpres := adjacent_preserving (β := β) hn hX hr i
  rw [← eLpNorm_comp_measurePreserving hf.stronglyMeasurable.aestronglyMeasurable hpres]
  have he : f ∘ (fun q : X.LocHistory j n => (q i.castSucc,q i.succ)) =
      CostFixedPrediction.chordVector g i (.inr ((X.per i).proj o)) := by
    funext q
    simp only [f, CostFixedPrediction.chordVector, Function.comp_apply]
    rw [Tools.blockOf_proj (hr i i.isLt).1.lawful (hX i i.isLt)]
  rw [he]
  exact h _

/-- The projections of the literal adjacent law have their level marginals. -/
theorem joint_marginals {n i : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {A : ℕ → ℝ} (hn : 3 ≤ n)
    (hX : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular A ∧ 0 < b k) :
    MeasurePreserving (Prod.fst : Config (X.Grp i) n × Config (X.Grp (i+1)) n → _)
      (X.spinJoint g b β i) (X.locMarginal g b β i) ∧
    MeasurePreserving (Prod.snd : Config (X.Grp i) n × Config (X.Grp (i+1)) n → _)
      (X.spinJoint g b β i) (X.locMarginal g b β (i+1)) := by
  let μ := X.locHistoryLaw (n := n) g b β (i+1)
  let f : X.LocHistory (i+1) n → Config (X.Grp i) n × Config (X.Grp (i+1)) n :=
    fun q => (q ⟨i,by omega⟩,q ⟨i+1,by omega⟩)
  have hf : Measurable f := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  constructor
  · refine ⟨measurable_fst,?_⟩
    change (μ.map f).map Prod.fst = _
    rw [Measure.map_map measurable_fst hf]
    exact (Tools.history_level_measurePreserving hn hX hr ⟨i,by omega⟩).map_eq
  · refine ⟨measurable_snd,?_⟩
    change (μ.map f).map Prod.snd = _
    rw [Measure.map_map measurable_snd hf]
    exact (Tools.history_level_measurePreserving hn hX hr ⟨i+1,by omega⟩).map_eq

end SigmaModel.SpinErrorFieldsBounds
