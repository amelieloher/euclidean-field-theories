module

public import SigmaModel.Proofs.Cal.SamplingPosterior.Independent
public import SigmaModel.Proofs.Cal.SamplingPosterior.Seeds

/-!
# The two terminal sampling stages, P2:L4565–4567, P2:L4604

At fixed corners the side draws are independent. At fixed corners and sides the
face draws are independent. The observations of both stages can be read from the
terminal field.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalSamplingPosterior

open Cal Compact GapOutputInterior

variable {R K n : ℕ} [NeZero (R/K)]

structure Data (R K n : ℕ) where
  mesh : 2 ≤ K
  grid : 2 ≤ R / K
  a₂ : ℝ
  cK : ℝ
  cut : PassProfile 1 2
  samplers : Samplers n
  valid : samplers.PiecesValid K a₂ cut cK

omit [NeZero (R/K)] in
theorem Data.mesh_pos (D : Data R K n) : 0 < K := by have := D.mesh; omega

variable (D : Data R K n)

abbrev SideValues (R K n : ℕ) := (y : Grid R K) → SideData n y
abbrev FaceValues (R K n : ℕ) := (y : Grid R K) → FaceData n y

@[expose] def sideParam (c : Corners R K n) (y : Grid R K) : SideBd n y :=
  fun i z => if z.val.1.val = 0 then c y else c (y + step (R/K) (R/K) i)

@[expose] def faceParam (c : Corners R K n) (a : SideValues R K n)
    (y : Grid R K) : FaceBd n y :=
  fun z =>
    let read := fun t i k => boxRead (a t i) k 0 (c t)
    if z.val.2.val = 0 then read y 0 z.val.1.val
    else if z.val.2.val = sideLen y 1 then read (y + step (R/K) (R/K) 1) 0 z.val.1.val
    else if z.val.1.val = 0 then read y 1 z.val.2.val
    else read (y + step (R/K) (R/K) 0) 1 z.val.2.val

omit [NeZero (R/K)] in
theorem measurable_faceParam (c : Corners R K n) (y : Grid R K) :
    Measurable (fun a : SideValues R K n => faceParam c a y) := by
  have hm t i k : Measurable (fun a : SideValues R K n => boxRead (a t i) k 0 (c t)) := by
    unfold boxRead
    split_ifs
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp (measurable_pi_apply t))
    · exact measurable_const
    · exact measurable_const
  refine Measurable.of_eval fun z => ?_
  unfold faceParam
  dsimp only
  split_ifs <;> apply hm

@[expose] def Data.sideSampler (y : Grid R K) (z : SideBd n y × SideSeed) : SideData n y :=
  fun i => D.samplers.sample _ _ (z.1 i,z.2 i)

omit [NeZero (R/K)] in
theorem Data.measurable_sideSampler (y : Grid R K) : Measurable (D.sideSampler y) := by
  apply Measurable.of_eval
  intro i
  have hl := side_len_bounds D.mesh_pos y i
  exact ((D.valid _ _ hl.1 hl.2.le (Or.inl rfl)).1).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

@[expose] def Data.faceSampler (y : Grid R K) (z : FaceBd n y × unitInterval) : FaceData n y :=
  restrictFace y (D.samplers.sample _ _ z)

omit [NeZero (R/K)] in
theorem Data.measurable_faceSampler (y : Grid R K) : Measurable (D.faceSampler y) := by
  have hl := side_len_bounds D.mesh_pos y 0
  have hr := side_len_bounds D.mesh_pos y 1
  have hm : Measurable (restrictFace (n := n) y) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  exact hm.comp ((D.valid _ _ hl.1 hl.2.le (Or.inr ⟨hr.1,hr.2.le⟩)).1)

@[expose] def Data.sides (c : Corners R K n) (u : SideSeeds R K) : SideValues R K n :=
  fun y => D.sideSampler y (sideParam c y,u y)

@[expose] def Data.faces (c : Corners R K n) (z : SideValues R K n × FaceSeeds R K) :
    FaceValues R K n :=
  fun y => D.faceSampler y (faceParam c z.1 y,z.2 y)

omit [NeZero (R/K)] in
theorem Data.measurable_faces (c : Corners R K n) : Measurable (D.faces c) :=
  Measurable.of_eval fun y => (D.measurable_faceSampler y).comp
    (((measurable_faceParam c y).comp measurable_fst).prodMk
      ((measurable_pi_apply y).comp measurable_snd))

omit [NeZero (R/K)] in
theorem sideBoundary_pack (c : Corners R K n) (u : SideSeeds R K) (v : FaceSeeds R K)
    (y : Grid R K) : sideBoundary (pack c (u,v)) y = sideParam c y := rfl

omit [NeZero (R/K)] in
theorem Data.sideOutput_pack (c : Corners R K n) (u : SideSeeds R K) (v : FaceSeeds R K)
    (y : Grid R K) : sideOutput D.samplers (pack c (u,v)) y = D.sides c u y := by
  funext i
  simp only [sideOutput, sideBoundary_pack, Data.sides, Data.sideSampler, pack, joinSeed]
  exact congrArg (fun seed => D.samplers.sample _ _ (sideParam c y i,seed))
    (Fin.snoc_castSucc (α := fun _ => unitInterval) (v y) (u y) i)

omit [NeZero (R/K)] in
theorem Data.faceBoundary_pack (c : Corners R K n) (u : SideSeeds R K) (v : FaceSeeds R K)
    (y : Grid R K) : faceBoundary D.samplers (pack c (u,v)) y = faceParam c (D.sides c u) y := by
  funext z
  simp only [faceBoundary, sideRead, Data.sideOutput_pack D, corner, pack, faceParam]

omit [NeZero (R/K)] in
theorem Data.faceOutput_pack (c : Corners R K n) (u : SideSeeds R K) (v : FaceSeeds R K)
    (y : Grid R K) :
    restrictFace y (faceOutput D.samplers (pack c (u,v)) y) = D.faces c (D.sides c u,v) y := by
  simp only [faceOutput, Data.faceBoundary_pack D, Data.faceSampler, Data.faces, pack, joinSeed]
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]

variable [NeZero R]

theorem Data.output_pack (c : Corners R K n) (u : SideSeeds R K) (v : FaceSeeds R K) :
    output D.samplers (pack c (u,v)) =
      paint D.mesh_pos (D.faces c (D.sides c u,v)) := by
  rw [← paint_output D.mesh_pos]
  exact congrArg (paint D.mesh_pos) (funext (D.faceOutput_pack c u v))

noncomputable def Data.sideGraph (y : Grid R K) : Kernel (SideBd n y) (SideData n y × SideSeed) :=
  sampleGraph sideUniform (D.sideSampler y) (D.measurable_sideSampler y)

noncomputable def Data.faceGraph (y : Grid R K) :
    Kernel (FaceBd n y) (FaceData n y × unitInterval) :=
  sampleGraph volume (D.faceSampler y) (D.measurable_faceSampler y)

instance (y : Grid R K) : IsMarkovKernel (D.sideGraph y) := by unfold Data.sideGraph; infer_instance
instance (y : Grid R K) : IsMarkovKernel (D.faceGraph y) := by unfold Data.faceGraph; infer_instance

@[expose] noncomputable def Data.sidePost (c : Corners R K n) :
    Kernel (SideValues R K n) (SideSeeds R K) :=
  piMarkov fun y => (D.sideGraph y).condKernel.comap (fun a => (sideParam c y,a y))
    (measurable_const.prodMk (measurable_pi_apply y))

@[expose] noncomputable def Data.facePost (c : Corners R K n) :
    Kernel (SideValues R K n × FaceValues R K n) (FaceSeeds R K) :=
  piMarkov fun y => (D.faceGraph y).condKernel.comap (fun z => (faceParam c z.1 y,z.2 y))
    (((measurable_faceParam c y).comp measurable_fst).prodMk
      ((measurable_pi_apply y).comp measurable_snd))

instance (c : Corners R K n) : IsMarkovKernel (D.sidePost c) := by
  unfold Data.sidePost
  infer_instance
instance (c : Corners R K n) : IsMarkovKernel (D.facePost c) := by
  unfold Data.facePost
  infer_instance

omit [NeZero R] in
theorem Data.redraw_sides (c : Corners R K n) (g : SideValues R K n × SideSeeds R K → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ u, g (D.sides c u,u) ∂Measure.pi (fun _ => sideUniform)) =
      ∫⁻ u, ∫⁻ u', g (D.sides c u,u') ∂D.sidePost c (D.sides c u)
        ∂Measure.pi (fun _ => sideUniform) :=
  lintegral_redraw_independent (fun _ => sideUniform) D.sideSampler D.measurable_sideSampler
    (sideParam c) hg

omit [NeZero R] in
theorem Data.redraw_faces (c : Corners R K n) (a : SideValues R K n)
    (g : FaceValues R K n × FaceSeeds R K → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ v, g (D.faces c (a,v),v) ∂Measure.pi (fun _ => volume)) =
      ∫⁻ v, ∫⁻ v', g (D.faces c (a,v),v') ∂D.facePost c (a,D.faces c (a,v))
        ∂Measure.pi (fun _ => volume) :=
  lintegral_redraw_independent (fun _ => volume) D.faceSampler D.measurable_faceSampler
    (faceParam c a) hg

end SigmaModel.CalSamplingPosterior
