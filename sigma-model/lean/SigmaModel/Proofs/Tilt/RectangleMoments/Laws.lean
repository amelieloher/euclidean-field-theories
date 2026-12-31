module

public import SigmaModel.Statements.Tilt.RectangleMoments
public import SigmaModel.Proofs.Gap.Annulus.Vertex
public import SigmaModel.Proofs.Cal.RestrictedCoupling.AppendLaw

/-! The prescribed vertex laws for TiltRectangleMoments, P2:L5303,L5314–5324,L5342. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.TiltRectangleMoments

open Compact Stiff Cal Tilt Gap

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

theorem measurable_omegaApp (i : Fin (s.J + 1)) :
    Measurable (Run.ωApp (s := s) (ref := true) i) :=
  (measurable_pi_apply i).comp measurable_snd.snd

theorem map_omegaApp (r : Rules) (E : Reference D true) (hE : E.Valid r)
    (k : Fin (s.J + 1)) [NeZero (s.sideAt true k / s.mesh)] :
    E.P.map (Run.ωApp k) = vertexLaw (K := s.mesh) E.samplers (E.W r.t k) r.a₂ r.cut := by
  obtain ⟨-, -, -, hM, -, hL, -, hV, -⟩ := hE
  have h := CalRestrictedCoupling.level_draw_law E hM hL k (fun d => d.2 k)
    ((measurable_pi_apply k).comp measurable_snd)
    (fun c => (CalRestrictedCoupling.draws_marginals E hM hL c).1 k)
  have := hM.1
  have := hM.2.2.2.2.2.1 k
  have := s.levelNeZero hs true k
  have hv : Measurable (Run.v (s := s) (ref := true) k) :=
    (measurable_pi_apply k).comp measurable_fst.snd
  have hp : IsProbabilityMeasure ((D.laws true).LevelLaw r.t D.b k) := by
    rw [← hL.2.1 k]
    exact (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr hM.1
  have hpairs : Measurable (fun z : Run s true => (z.v k, z.2.2 k)) :=
    hv.prodMk ((measurable_pi_apply k).comp measurable_snd.snd)
  have h' := congrArg Measure.snd h
  rw [Measure.snd, Measure.map_map measurable_snd hpairs, Measure.snd_compProd] at h'
  exact h'.trans (hV k).1

noncomputable abbrev vertexData (r : Rules) (E : Reference D true) (k : Fin (s.J + 1))
    [NeZero (s.sideAt true k / s.mesh)]
    (hm : Measurable (energy (K := s.mesh) E.samplers (E.W r.t k) r.a₂ r.cut)) :
    Gap.VertexLaw (Vertex s.n) where
  w := s.sideAt true k / s.mesh
  w_pos := inferInstance
  base := (sphUnif s.n).prod (Measure.pi fun _ : Fin 3 => (volume : Measure unitInterval))
  base_prob := by
    have : IsProbabilityMeasure (sphUnif s.n) := isProbabilityMeasure_sphUnif
      (by have := hs.1; omega)
    infer_instance
  energy := energy E.samplers (E.W r.t k) r.a₂ r.cut
  measurable_energy := hm

theorem vertexData_law (r : Rules) (E : Reference D true) (k : Fin (s.J + 1))
    [NeZero (s.sideAt true k / s.mesh)] (hm) :
    (vertexData r E k hm).law = vertexLaw (K := s.mesh) E.samplers (E.W r.t k) r.a₂ r.cut := by
  unfold Gap.VertexLaw.law Gap.VertexLaw.weight vertexData vertexLaw vertexProduct
  rfl

theorem vertexData_given (r : Rules) (E : Reference D true) (k : Fin (s.J + 1))
    [NeZero (s.sideAt true k / s.mesh)] (hm) (A : _) (q : VArray s true k) :
    (vertexData r E k hm).given A q = vertexGiven E r k A q := by
  unfold Gap.VertexLaw.given Gap.VertexLaw.weight vertexData vertexGiven vertexWeight
  rfl

variable {X : Type*} [MeasurableSpace X] {v : Gap.VertexLaw X}

/-- Fill the unread coordinates with a fixed array. -/
@[expose] noncomputable def complete (S : v.Sites) (q : v.Array) (x : S → X) : v.Array :=
  fun a => if h : a ∈ S then x ⟨a, h⟩ else q a

theorem measurable_read (S : v.Sites) : Measurable (S.restrict : v.Array → _) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurable_complete (S : v.Sites) (q : v.Array) :
    Measurable (complete S q) := by
  refine Measurable.of_eval fun x => ?_
  by_cases hx : x ∈ S
  · simpa only [complete, dite_eq_left hx] using
      (measurable_pi_apply (⟨x, hx⟩ : S) : Measurable fun w : S → X => w ⟨x, hx⟩)
  · simpa only [complete, dite_eq_right hx] using
      (measurable_const : Measurable fun _ : S → X => q x)

theorem complete_restrict (S : v.Sites) (q w : v.Array) :
    complete S q (S.restrict w) = probPatch S w q := by
  funext x
  by_cases hx : x ∈ S <;> simp [complete, probPatch, hx, Finset.restrict]

/-- A fibre average is measurable, and is a function of the prescribed coordinates. -/
theorem integral_given_factors [MeasurableSingletonClass X] (hB : GapAnnulus.Bounded v)
    (S : v.Sites) (q : v.Array) {f : v.Array → ℝ} (hf : Measurable f) :
    ∃ g : (S → X) → ℝ, Measurable g ∧
      (∀ w, (∫ y, f y ∂v.given S w) = g (S.restrict w)) ∧
      (∀ x, (∫ y, f y ∂v.given S (complete S q x)) = g x) := by
  let K : Kernel v.Array v.Array := ⟨v.given S, hB.measurable_given S⟩
  let g (x : S → X) := ∫ y, f y ∂K (complete S q x)
  refine ⟨g, hf.stronglyMeasurable.integral_kernel.measurable.comp (measurable_complete S q),
    fun w => ?_, fun _ => rfl⟩
  change (∫ y, f y ∂v.given S w) = ∫ y, f y ∂v.given S (complete S q (S.restrict w))
  rw [hB.given_congr (s := S) (x := w) (y := complete S q (S.restrict w))
    (fun i hi => by simp [complete, hi, Finset.restrict])]

/-- Under the reference array law, the literal prescription disintegrates any joint read
consisting of the exterior and a measurable read of the whole array. -/
theorem map_pair_given [MeasurableSingletonClass X] {Y : Type*} [MeasurableSpace Y]
    (hB : GapAnnulus.Bounded v) (W : v.Sites) (q : v.Array)
    (f : v.Array → Y) (hf : Measurable f) :
    let K : Kernel (W → X) v.Array :=
      ⟨fun w => v.given W (complete W q w),
        (hB.measurable_given W).comp (measurable_complete W q)⟩
    v.law.map (fun w => (W.restrict w, f w)) = (v.law.map W.restrict) ⊗ₘ K.map f := by
  intro K
  have hK (w : v.Array) : K (W.restrict w) = v.given W w := by
    change v.given W (complete W q (W.restrict w)) = _
    exact hB.given_congr (fun i hi => by simp [complete, hi, Finset.restrict])
  have : IsProbabilityMeasure v.law := hB.isProbability_law
  have : IsMarkovKernel K := ⟨fun w => hB.isProbability_given W (complete W q w)⟩
  have : IsMarkovKernel (K.map f) := Kernel.IsMarkovKernel.map K hf
  have hW := measurable_read (v := v) W
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (hW.prodMk hf), Measure.lintegral_compProd hg,
    lintegral_map (hg.lintegral_kernel_prod_right') hW]
  have e (w : v.Array) :
      (∫⁻ t, g (W.restrict w, t) ∂(K.map f) (W.restrict w)) =
        ∫⁻ z, g (W.restrict z, f z) ∂v.given W w := by
    rw [Kernel.map_apply _ hf, hK]
    have hgw : Measurable (fun t : Y => g (W.restrict w, t)) :=
      hg.comp (measurable_prodMk_left (x := W.restrict w))
    rw [lintegral_map hgw hf]
    refine lintegral_congr_ae ((hB.ae_given W w).mono fun z hz => ?_)
    have he : W.restrict z = W.restrict w := funext fun a => hz a a.2
    simp only [he]
  simp_rw [e]
  have ht := hB.given_bind (Finset.empty_subset W) q
  rw [GapAnnulus.given_empty] at ht
  conv_lhs => rw [← ht]
  exact Measure.lintegral_bind (hB.measurable_given W).aemeasurable
    (hg.comp (hW.prodMk hf)).aemeasurable

end SigmaModel.TiltRectangleMoments
