module

public import SigmaModel.Proofs.Moves.NoiseCandidate.Formula
public import SigmaModel.Statements.Moves.Candidates
public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# CompactNoiseCandidate: the rule and its selector clauses (P2:L1708–1722)

One mark. The map flows the observation of one block `Y` towards its unit block mean for the
time `t₀ = 1/2`; the path is the same flow, and the flow for the opposite time is the inverse.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.CompactNoiseCandidate

open SigmaModel.MovesInitialSelectors SigmaModel.MovesMixture

variable {n : ℕ} (hn : 3 ≤ n) (g : Grid) (φ : ℝ → ℝ)

/-- The duration of the flow. -/
@[expose] noncomputable def t₀ : ℝ := 1 / 2

theorem t₀_pos : 0 < t₀ := by norm_num [t₀]

theorem t₀_le_log : t₀ ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  unfold t₀
  linarith

/-- The time of the flow at block `Z` when the block `Y` moves. -/
@[expose] def timeAt (Y : g.Y) (η : ℝ) (Z : g.Y) : ℝ := if Z = Y then η else 0

/-- The observation map over one fine field. -/
@[expose] noncomputable def obsMap (Y : g.Y) (η : ℝ) (q : Config g.X n) :
    Config g.Y n ≃ Config g.Y n :=
  Equiv.piCongrRight fun Z => spinMap hn (timeAt g Y η Z) (g.mean φ q Z)

/-- The flow as a triangular map of both fields. -/
@[expose] noncomputable def tri (Y : g.Y) (η : ℝ) :
    Config g.X n × Config g.Y n ≃ Config g.X n × Config g.Y n :=
  triangular (Equiv.refl _) (obsMap hn g φ Y η)

theorem tri_fst (Y : g.Y) (η : ℝ) (r : Config g.X n × Config g.Y n) :
    (tri hn g φ Y η r).1 = r.1 := rfl

theorem tri_snd (Y : g.Y) (η : ℝ) (r : Config g.X n × Config g.Y n) (Z : g.Y) :
    (tri hn g φ Y η r).2 Z = spinMap hn (timeAt g Y η Z) (g.mean φ r.1 Z) (r.2 Z) := rfl

theorem tri_symm (Y : g.Y) (η : ℝ) : (tri hn g φ Y η).symm = tri hn g φ Y (-η) := by
  refine Equiv.ext fun r => Prod.ext rfl (funext fun Z => ?_)
  change (spinMap hn (timeAt g Y η Z) (g.mean φ r.1 Z)).symm (r.2 Z) =
    spinMap hn (timeAt g Y (-η) Z) (g.mean φ r.1 Z) (r.2 Z)
  rw [spinMap_symm]
  congr 2
  unfold timeAt
  split_ifs <;> simp

theorem tri_zero (Y : g.Y) (r : Config g.X n × Config g.Y n) : tri hn g φ Y 0 r = r := by
  refine Prod.ext rfl (funext fun Z => ?_)
  rw [tri_snd]
  simp [timeAt, spinMap_zero]

theorem tri_other {Y Z : g.Y} (h : Z ≠ Y) (η : ℝ) (r : Config g.X n × Config g.Y n) :
    (tri hn g φ Y η r).2 Z = r.2 Z := by
  rw [tri_snd]
  simp [timeAt, h, spinMap_zero]

theorem continuous_mean (Z : g.Y) : Continuous fun q : Config g.X n => g.mean φ q Z :=
  continuous_finsetSum _ fun x _ => by
    have h : Continuous fun q : Config g.X n => (q x : Amb n) :=
      continuous_subtype_val.comp (continuous_apply x)
    exact h.const_smul (g.Q φ Z x)

theorem continuous_tri {α : Type*} [TopologicalSpace α] (Y : g.Y) {η : α → ℝ}
    {r : α → Config g.X n × Config g.Y n} (hη : Continuous η) (hr : Continuous r) :
    Continuous fun a => tri hn g φ Y (η a) (r a) := by
  have h1 : Continuous fun a => (r a).1 := continuous_fst.comp hr
  refine h1.prodMk (continuous_pi fun Z => ?_)
  refine continuous_spinMap hn ?_ ((continuous_mean g φ Z).comp h1)
    ((continuous_apply Z).comp (continuous_snd.comp hr))
  unfold timeAt
  split_ifs
  · exact hη
  · exact continuous_const

/-- The selection weight of the block `Y`. -/
@[expose] noncomputable def weight (δ ν : ℝ) (Y : g.Y) (r : Config g.X n × Config g.Y n) : ℝ :=
  weightForm δ ν (g.mean φ r.1 Y) (r.2 Y)

theorem continuous_weight (δ ν : ℝ) (Y : g.Y) :
    Continuous (weight (n := n) g φ δ ν Y) :=
  (contDiff_weightForm δ ν).continuous.comp (f := fun r : Config g.X n × Config g.Y n =>
      (g.mean φ r.1 Y, (r.2 Y : Amb n)))
    (((continuous_mean g φ Y).comp continuous_fst).prodMk
      (continuous_subtype_val.comp ((continuous_apply Y).comp continuous_snd)))

/-- The noise candidate of the block `Y`. -/
@[expose] noncomputable def rule (δ ν : ℝ) (Y : g.Y) : MoveRule g.X g.Y g.Y g.index id n where
  Mark := Unit
  markTopology := inferInstance
  markMeasurable := inferInstance
  reference := Measure.dirac ()
  kind _ := .noise
  centre := Y
  moving := {Y}
  patch := {Y}
  pass _ := 1
  fail w := weight g φ δ ν Y w.1
  fineMap _ := Equiv.refl _
  fibreMap _ q := obsMap hn g φ Y t₀ q
  path _ t r := tri hn g φ Y (t₀ * t) r

variable {δ ν : ℝ} {Y : g.Y}

theorem rule_map (mark : (rule hn g φ δ ν Y).Mark) :
    (rule hn g φ δ ν Y).map mark = tri hn g φ Y t₀ := rfl

theorem rule_map_symm (mark : (rule hn g φ δ ν Y).Mark) :
    ((rule hn g φ δ ν Y).map mark).symm = tri hn g φ Y (-t₀) := by
  rw [rule_map, tri_symm]

theorem rule_path (mark : (rule hn g φ δ ν Y).Mark) (t : ℝ) (r : Config g.X n × Config g.Y n) :
    (rule hn g φ δ ν Y).path mark t r = tri hn g φ Y (t₀ * t) r := rfl

theorem isSelector_rule : (rule hn g φ δ ν Y).IsSelector := by
  have hsymm : Continuous fun w : Unit × (Config g.X n × Config g.Y n) =>
      tri hn g φ Y (-t₀) w.2 :=
    continuous_tri hn g φ Y continuous_const continuous_snd
  have hmap : Continuous fun w : Unit × (Config g.X n × Config g.Y n) => tri hn g φ Y t₀ w.2 :=
    continuous_tri hn g φ Y continuous_const continuous_snd
  have hpath : Continuous fun w : Unit × ℝ × (Config g.X n × Config g.Y n) =>
      tri hn g φ Y (t₀ * w.2.1) w.2.2 :=
    continuous_tri hn g φ Y (continuous_const.mul (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd)
  have hfail : Continuous fun w : (Config g.X n × Config g.Y n) × Unit =>
      weight g φ δ ν Y w.1 :=
    (continuous_weight g φ δ ν Y).comp continuous_fst
  have hreg : (rule hn g φ δ ν Y).MarkRegular := by
    refine ⟨inferInstanceAs (CompactSpace Unit), ?_, fun _ h => MoveKind.noConfusion h⟩
    have he : (fun w : Unit × (Config g.X n × Config g.Y n) =>
        ((rule hn g φ δ ν Y).map w.1).symm w.2) = fun w => tri hn g φ Y (-t₀) w.2 :=
      funext fun w => DFunLike.congr_fun (tri_symm hn g φ Y t₀) w.2
    change Continuous fun w : Unit × (Config g.X n × Config g.Y n) =>
        ((rule hn g φ δ ν Y).map w.1).symm w.2
    rw [he]
    exact hsymm
  refine ⟨fun _ => rfl, inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())),
    inferInstanceAs (BorelSpace Unit), hreg, ?_, ?_, ?_, ?_, fun w => ?_⟩
  · exact hfail.measurable
  · exact hmap.measurable
  · have he : (fun w : Unit × (Config g.X n × Config g.Y n) =>
        ((rule hn g φ δ ν Y).map w.1).symm w.2) = fun w => tri hn g φ Y (-t₀) w.2 :=
      funext fun w => DFunLike.congr_fun (tri_symm hn g φ Y t₀) w.2
    change Measurable fun w : Unit × (Config g.X n × Config g.Y n) =>
        ((rule hn g φ δ ν Y).map w.1).symm w.2
    rw [he]
    exact hsymm.measurable
  · exact hpath.measurable
  · exact weightForm_nonneg _ _ _ _

theorem mean_eq_of_block {q q' : Config g.X n} {Z : g.Y}
    (h : ∀ x, g.index x = Z → q x = q' x) : g.mean φ q Z = g.mean φ q' Z := by
  unfold Grid.mean
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : g.index x = Z
  · rw [h x hx]
  · rw [CompactMargins.Q_zero_of_outside g φ Z x hx, zero_smul, zero_smul]

theorem tri_snd_congr {Z : g.Y} {r r' : Config g.X n × Config g.Y n} (η : ℝ)
    (hq : ∀ x, g.index x = Z → r.1 x = r'.1 x) (hV : r.2 Z = r'.2 Z) :
    (tri hn g φ Y η r).2 Z = (tri hn g φ Y η r').2 Z := by
  rw [tri_snd, tri_snd, mean_eq_of_block g φ hq, hV]

theorem local_rule : (rule hn g φ δ ν Y).Local := by
  refine ⟨Finset.Subset.refl _, fun r mark x _ => rfl, fun r mark Z hZ => ?_,
    fun r r' hq hV => ?_⟩
  · have h : Z ≠ Y := fun h => hZ (Finset.mem_singleton.mpr h)
    exact tri_other hn g φ h t₀ r
  · have hm : g.mean φ r.1 Y = g.mean φ r'.1 Y :=
      mean_eq_of_block g φ fun x hx => hq x (Finset.mem_singleton.mpr hx)
    have hv : r.2 Y = r'.2 Y := hV Y (Finset.mem_singleton_self Y)
    refine ⟨rfl, fun _ => ?_, fun mark x hx => ?_, fun mark Z hZ => ?_⟩
    · change weightForm δ ν (g.mean φ r.1 Y) (r.2 Y) =
        weightForm δ ν (g.mean φ r'.1 Y) (r'.2 Y)
      rw [hm, hv]
    · exact hq x hx
    · have h : Z = Y := Finset.mem_singleton.mp hZ
      subst h
      exact tri_snd_congr hn g φ t₀ (fun x hx => hq x (Finset.mem_singleton.mpr hx)) hv

theorem blockwise_tri (η : ℝ) : Blockwise g.index id (tri hn g φ Y η) := by
  intro o r r' hq hV
  refine ⟨fun x hx => hq x hx, fun Z hZ => ?_⟩
  change Z = o at hZ
  subst hZ
  exact tri_snd_congr hn g φ η hq (hV Z rfl)

theorem blockMaps_rule : (rule hn g φ δ ν Y).BlockMaps := by
  intro mark
  rw [rule_map_symm, rule_map]
  exact ⟨blockwise_tri hn g φ t₀, blockwise_tri hn g φ (-t₀)⟩

theorem mean_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config g.X n) (Z : g.Y) :
    g.mean φ (rotConfig a q) Z = a (g.mean φ q Z) := by
  simp only [Grid.mean, map_sum, map_smul, rotConfig, rotSpin]

theorem rotationEquivariant_rule : (rule hn g φ δ ν Y).RotationEquivariant := by
  intro a
  refine ⟨Homeomorph.refl Unit, MeasurePreserving.id _, fun r mark => ⟨rfl, rfl, ?_, ?_⟩⟩
  · change weightForm δ ν (g.mean φ (rotConfig a r.1) Y) (a (r.2 Y)) =
      weightForm δ ν (g.mean φ r.1 Y) (r.2 Y)
    rw [mean_rot, weightForm, weightForm, meanCut_map]
    have hh : hat (a (g.mean φ r.1 Y)) = a (hat (g.mean φ r.1 Y)) := by simp [hat]
    rw [hh, ← map_sub, a.norm_map]
  · change tri hn g φ Y t₀ (rotConfig a r.1, rotConfig a r.2) =
      (rotConfig a r.1, rotConfig a (tri hn g φ Y t₀ r).2)
    refine Prod.ext rfl (funext fun Z => ?_)
    change spinMap hn (timeAt g Y t₀ Z) (g.mean φ (rotConfig a r.1) Z) (rotSpin a (r.2 Z)) =
      rotSpin a (spinMap hn (timeAt g Y t₀ Z) (g.mean φ r.1 Z) (r.2 Z))
    rw [mean_rot, spinMap_rot]

theorem mem_ball_self (Z : g.Y) (k : ℕ) : Z ∈ ball Z k := by
  rw [CompactPass.mem_ball_iff, siteMaxDist_self]
  exact Nat.zero_le _

end SigmaModel.CompactNoiseCandidate
