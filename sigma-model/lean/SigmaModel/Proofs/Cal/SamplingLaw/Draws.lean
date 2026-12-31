module

public import SigmaModel.Proofs.Cal.SamplingLaw.Seeds
public import SigmaModel.Proofs.Cal.SamplingLaw.Product

/-!
# The side and face draws as maps of corners and seeds, P2:L4564–4567

Measurability of the vertex sampling maps.
-/

public section

open MeasureTheory

namespace SigmaModel.CalSamplingLaw

open Compact Cal

variable {K R n : ℕ} {a₂ cK : ℝ} {cut : PassProfile 1 2} {S : Samplers n}

theorem measurable_read {α : Type*} [MeasurableSpace α] {a b : ℕ}
    {q : α → Config (Box a b) n} {v : α → Sph n} (hq : Measurable q) (hv : Measurable v)
    (x y : ℕ) : Measurable (fun w => boxRead (q w) x y (v w)) := by
  unfold boxRead
  split_ifs
  · exact (measurable_pi_apply _).comp hq
  all_goals exact hv

theorem measurable_sideBd (y : Site (R / K) (R / K)) (i : Fin 2) :
    Measurable fun c : Site (R / K) (R / K) → Sph n => sideBd c y i := by
  refine Measurable.of_eval fun z => ?_
  unfold sideBd
  split_ifs <;> exact measurable_pi_apply _

theorem measurable_faceBd (y : Site (R / K) (R / K)) :
    Measurable fun p : (Site (R / K) (R / K) → Sph n) × Sides R K n => faceBd p.1 p.2 y := by
  have mc (v : Site (R / K) (R / K)) :
      Measurable fun p : (Site (R / K) (R / K) → Sph n) × Sides R K n => p.1 v :=
    (measurable_pi_apply v).comp measurable_fst
  have ms (v : Site (R / K) (R / K)) (i : Fin 2) :
      Measurable fun p : (Site (R / K) (R / K) → Sph n) × Sides R K n => p.2 v i :=
    (measurable_pi_apply i).comp ((measurable_pi_apply v).comp measurable_snd)
  refine Measurable.of_eval fun z => ?_
  unfold faceBd
  split_ifs <;> exact measurable_read (ms _ _) (mc _) _ _

theorem measurable_outF :
    Measurable fun p : (Site (R / K) (R / K) → Sph n) × Faces R K n =>
      (outF p.1 p.2 : Config (Site R R) n) :=
  Measurable.of_eval fun x => measurable_read
    ((measurable_pi_apply (owner R K x)).comp measurable_snd)
    ((measurable_pi_apply (owner R K x)).comp measurable_fst) _ _

/-- The side values sampled from the corners and the side seeds. -/
@[expose] def sideDraw (S : Samplers n) (c : Site (R / K) (R / K) → Sph n)
    (σ : Site (R / K) (R / K) → Fin 2 → unitInterval) : Sides R K n :=
  fun y i => S.sample _ _ (sideBd c y i, σ y i)

theorem measurable_sideDraw (hK : 0 < K) (hS : S.PiecesValid K a₂ cut cK) :
    Measurable fun p : (Site (R / K) (R / K) → Sph n) ×
      (Site (R / K) (R / K) → Fin 2 → unitInterval) => sideDraw S p.1 p.2 := by
  refine Measurable.of_eval fun y => Measurable.of_eval fun i => ?_
  have hl := width_bounds hK y i
  exact (hS _ 0 hl.1 hl.2 (Or.inl rfl)).1.comp
    (((measurable_sideBd y i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp ((measurable_pi_apply y).comp measurable_snd)))

/-- The face values sampled from the corners, the sides and the face seeds. -/
@[expose] def faceDraw (S : Samplers n) (c : Site (R / K) (R / K) → Sph n) (a : Sides R K n)
    (τ : Site (R / K) (R / K) → unitInterval) : Faces R K n :=
  fun y => S.sample _ _ (faceBd c a y, τ y)

theorem measurable_faceDraw (hK : 0 < K) (hS : S.PiecesValid K a₂ cut cK) :
    Measurable fun p : ((Site (R / K) (R / K) → Sph n) × Sides R K n) ×
      (Site (R / K) (R / K) → unitInterval) => faceDraw S p.1.1 p.1.2 p.2 := by
  refine Measurable.of_eval fun y => ?_
  have hw := width_bounds hK y 0
  have hh := width_bounds hK y 1
  exact (hS _ _ hw.1 hw.2 (Or.inr hh)).1.comp
    (((measurable_faceBd y).comp measurable_fst).prodMk
      ((measurable_pi_apply y).comp measurable_snd))

theorem measurable_corners : Measurable (corners : Vertices R K n → _) :=
  Measurable.of_eval fun y => (measurable_pi_apply y).fst

theorem measurable_sideOutput (hK : 0 < K) (hS : S.PiecesValid K a₂ cut cK) :
    Measurable fun ω : Vertices R K n => (sideOutput S ω : Sides R K n) :=
  (measurable_sideDraw hK hS).comp (measurable_corners.prodMk (Measurable.of_eval fun y =>
    Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp
      (measurable_pi_apply y).snd))

theorem measurable_vertexOutput (hK : 0 < K) (hS : S.PiecesValid K a₂ cut cK) :
    Measurable (output S : Vertices R K n → Config (Site R R) n) := by
  have mf : Measurable fun ω : Vertices R K n => (faceOutput S ω : Faces R K n) :=
    (measurable_faceDraw hK hS).comp
      ((measurable_corners.prodMk (measurable_sideOutput hK hS)).prodMk
        (Measurable.of_eval fun y => (measurable_pi_apply 2).comp (measurable_pi_apply y).snd))
  exact measurable_outF.comp (measurable_corners.prodMk mf)

theorem measurable_sideZ [IsProbabilityMeasure (sphUnif n)]
    (y : Site (R / K) (R / K)) (i : Fin 2) :
    Measurable fun ω : Vertices R K n => pieceZ K a₂ cut (sideBoundary ω y i) :=
  measurable_pieceZ.comp ((measurable_sideBd y i).comp measurable_corners)

theorem measurable_faceZ [IsProbabilityMeasure (sphUnif n)] (hK : 0 < K)
    (hS : S.PiecesValid K a₂ cut cK) (y : Site (R / K) (R / K)) :
    Measurable fun ω : Vertices R K n => pieceZ K a₂ cut (faceBoundary S ω y) :=
  measurable_pieceZ.comp ((measurable_faceBd y).comp
    (measurable_corners.prodMk (measurable_sideOutput hK hS)))

end SigmaModel.CalSamplingLaw
