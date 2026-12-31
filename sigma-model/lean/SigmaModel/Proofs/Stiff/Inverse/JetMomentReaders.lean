module

public import SigmaModel.Proofs.Stiff.Inverse.FlatMomentTransfer
public import SigmaModel.Proofs.Stiff.Inverse.GaugeMoments

/-!
# ConditionalInverse: read the few jet orders used by the two coupled responses
P2:L2570–2579.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory RegularWallFreeEnergy
open scoped NNReal ENNReal

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
  {V : Config g.Y (d+1)} {E : Frame d g.X} {m : ℕ} {γ : ℝ}
local notation "Z" => EuclidCoords g.X d
local notation "K" => g.Y × Fin (d+1)

/-- The chart-jet moment bounds needed here, shared across all spatial labels. -/
abbrev ChartMoments {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ≥0)
    (q : List K → List (EuclidCoord g.X d) → Ω → ℝ) (A r : ℝ) : Prop :=
  let _ := CompactMinimumTools.siteMetric g.coarse
  ∀ J C, 0 < J.length + C.length → J.length + C.length ≤ 2 →
    ScalarMoment μ p (q J C) (A * Real.exp (-r * euclidDiameter (jetBlocks J C)))

/-- A single coarse and a single fine label retain the distance for the coarse-field sum. -/
theorem coarseFine_moment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0} {q : List K → List (EuclidCoord g.X d) → Ω → ℝ}
    {A r r' : ℝ} (hr : 0 ≤ r') (hrr : r' ≤ r) (hA : 0 ≤ A)
    (h : ChartMoments μ p q A r) (k : K) (x : g.X) (i : Fin d) :
    ScalarMoment μ p (q [k] [(x,i)]) (A * Real.exp (-r' * siteDist (g.index x) k.1)) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  have hm := h [k] [(x,i)] (by simp) (by simp)
  refine hm.of_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
  have hd : (siteDist (g.index x) k.1 : ℝ) ≤ euclidDiameter (jetBlocks [k] [(x,i)]) :=
    show dist (g.index x) k.1 ≤ _ from
      EuclidTreeSums.dist_le_diameter (xs := jetBlocks [k] [(x,i)])
        (by simp [jetBlocks]) (by simp [jetBlocks])
  have hD := EuclidTreeSums.diameter_nonneg (jetBlocks [k] [(x,i)])
  nlinarith [mul_le_mul_of_nonneg_left hd hr, mul_le_mul_of_nonneg_right hrr hD]

/-- Moment of a pure first jet. -/
theorem fineOne_moment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0} {q : List K → List (EuclidCoord g.X d) → Ω → ℝ}
    {A r : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (h : ChartMoments μ p q A r)
    (c : EuclidCoord g.X d) : ScalarMoment μ p (q [] [c]) A := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  refine (h [] [c] (by simp) (by simp)).of_le (mul_le_of_le_one_right hA ?_)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
    (EuclidTreeSums.diameter_nonneg _))

/-- Moment of a pure Hessian entry, in the block distance. -/
theorem fineTwo_moment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0} {q : List K → List (EuclidCoord g.X d) → Ω → ℝ}
    {A r : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (h : ChartMoments μ p q A r)
    (x y : g.X) (i j : Fin d) :
    ScalarMoment μ p (q [] [(x,i), (y,j)])
      (A * Real.exp (-r*siteDist (g.index x) (g.index y))) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  have hd : (siteDist (g.index x) (g.index y) : ℝ) ≤
      euclidDiameter (jetBlocks ([] : List K) [(x,i), (y,j)]) :=
    show dist (g.index x) (g.index y) ≤ _ from
      EuclidTreeSums.dist_le_diameter (xs := jetBlocks ([] : List K) [(x,i), (y,j)])
        (by simp [jetBlocks]) (by simp [jetBlocks])
  exact (h [] [(x,i),(y,j)] (by simp) (by simp)).of_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hr))) hA)

/-- Moment of the fixed-field regular affine response in its canonical part. -/
theorem canonical_regular_moment (F : Families D V E m γ) {p : ℝ≥0} (hp : 1 ≤ p)
    (w : g.Y → Amb (d+1)) {A r r' : ℝ} (hr : 0 ≤ r') (hrr : r' ≤ r) (hA : 0 ≤ A)
    (hj : ChartMoments (euclidLaw D.b (D.W V E)) p
      (fun J C => euclidJet (D.ambientFamily V E none) J C (fieldCoord V)) A r)
    (x : g.X) :
    let f := fun z => euclidSite (euclidGrad (coarseVariation (D.family V E none) V w) z) x
    MemLp f (p : ℝ≥0∞) (euclidLaw D.b (D.W V E)) ∧
      euclidLp (euclidLaw D.b (D.W V E)) p f ≤ (d : ℝ)*(d+1)*A*D.H r' w x := by
  have hs := flat_source_sum (D := D) hp w hA x
    (fun k i => euclidJet (D.ambientFamily V E none) [k] [(x,i)] (fieldCoord V))
    (fun k i => coarseFine_moment hr hrr hA hj k x i)
  have he : (fun z => euclidSite (euclidGrad (coarseVariation (D.family V E none) V w) z) x) =
      fun z => WithLp.toLp 2 (fun i : Fin d =>
        ∑ k : K, w k.1 k.2 *
          euclidJet (D.ambientFamily V E none) [k] [(x,i)] (fieldCoord V) z) := by
    funext z
    ext i
    exact canonical_source_flat w F.regular.1 (F.base_mem none) z (x,i)
  simpa only [he] using hs

/-- Moment comparison of the canonical part of the two response sources. -/
theorem canonical_pair_moment (F : Families D V E m γ) {ν : Measure (Z × Z)}
    {p : ℝ≥0} (hp : 1 ≤ p) (w : g.Y → Amb (d+1))
    {A r r' : ℝ} (hr : 0 ≤ r') (hrr : r' ≤ r) (hA : 0 ≤ A)
    (hj : ChartMoments ν p (fun J C z =>
      euclidJet (D.ambientFamily V E (some m)) J C (fieldCoord V) z.2 -
      euclidJet (D.ambientFamily V E none) J C (fieldCoord V) z.1) A r)
    (x : g.X) :
    let f := fun z => euclidSite (euclidGrad (coarseVariation (D.family V E (some m)) V w) z.2 -
      euclidGrad (coarseVariation (D.family V E none) V w) z.1) x
    MemLp f (p : ℝ≥0∞) ν ∧ euclidLp ν p f ≤ (d : ℝ)*(d+1)*A*D.H r' w x := by
  let q := fun k i (z : Z × Z) =>
    euclidJet (D.ambientFamily V E (some m)) [k] [(x,i)] (fieldCoord V) z.2 -
    euclidJet (D.ambientFamily V E none) [k] [(x,i)] (fieldCoord V) z.1
  have hs := flat_source_sum (D := D) hp w hA x q
    (fun k i => coarseFine_moment hr hrr hA hj k x i)
  have he : (fun z : Z × Z =>
      euclidSite (euclidGrad (coarseVariation (D.family V E (some m)) V w) z.2 -
        euclidGrad (coarseVariation (D.family V E none) V w) z.1) x) =
        fun z => WithLp.toLp 2 (fun i : Fin d => ∑ k : K, w k.1 k.2 * q k i z) := by
    funext z
    ext i
    change euclidGrad (coarseVariation (D.family V E (some m)) V w) z.2 (x,i) -
      euclidGrad (coarseVariation (D.family V E none) V w) z.1 (x,i) = _
    rw [canonical_source_flat w F.modified.1 (F.base_mem (some m)),
      canonical_source_flat w F.regular.1 (F.base_mem none)]
    simp only [q, mul_sub, Finset.sum_sub_distrib]
  simpa only [he] using hs

end

end SigmaModel.ConditionalInverse
