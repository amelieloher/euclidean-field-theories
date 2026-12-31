module

public import YMFlow.M1.Proofs.CondLaw.Cond
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc13

/-!
# CondLaw, helper: part (a) of Statement 6.7
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.CondLaw

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem condTriple_ae (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) (g : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ)
    (hg : Measurable g) (hb : ∃ C, ∀ p, |g p| ≤ C) :
    F.condTriple m hm1 g =ᵐ[F.fullJoint m hm1]
      fun p => ∫ q, g (q, p.2) ∂(F.condLaw m hm1 p.2) := by
  haveI := isProbabilityMeasure_fullJoint F m hm1
  obtain ⟨C, hC⟩ := hb
  exact condExp_snd_ae (F.fullJoint m hm1) g _
    (Integrable.of_bound hg.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC _))
    (Lib.Misc.measurable_integral_condLaw F m hm1 g hg)
    ⟨C, abs_integral_condLaw_le F m hm1 g C hC⟩
    (fun T hT => setIntegral_triple hl hr F m hm1 g hg ⟨C, hC⟩ T hT)

theorem jointLaw_eq_map (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    F.jointLaw m hm1 = (F.fullJoint m hm1).map
      (fun x : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => (x.1.1, x.2)) := by
  have hπm : Measurable fun x : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => (x.1.1, x.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  rw [Flow.jointLaw, Flow.fullJoint, Measure.map_map hπm (Lib.Misc.measurable_phi F m hm1)]
  rfl

theorem condPair_ae (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) (f : F.Fine m × F.Coarse m → ℝ) (hf : Measurable f)
    (hb : ∃ C, ∀ p, |f p| ≤ C) :
    F.condPair m hm1 f =ᵐ[F.jointLaw m hm1]
      fun p => ∫ q, f (q.1, p.2) ∂(F.condLaw m hm1 p.2) := by
  haveI := isProbabilityMeasure_fullJoint F m hm1
  obtain ⟨C, hC⟩ := hb
  set π : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → F.Fine m × F.Coarse m :=
    fun x => (x.1.1, x.2) with hπ
  have hπm : Measurable π := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  haveI : IsProbabilityMeasure (F.jointLaw m hm1) := by
    rw [jointLaw_eq_map]; exact Measure.isProbabilityMeasure_map hπm.aemeasurable
  set g : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ := fun x => f (π x) with hg
  have hgm : Measurable g := hf.comp hπm
  have hgb : ∃ C, ∀ p, |g p| ≤ C := ⟨C, fun p => hC _⟩
  set h : F.Coarse m → ℝ := fun V => ∫ q, g (q, V) ∂(F.condLaw m hm1 V) with hh
  have hhm : Measurable h := Lib.Misc.measurable_integral_condLaw F m hm1 g hgm
  unfold Flow.condPair
  refine condExp_snd_ae (F.jointLaw m hm1) f h
    (Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC _))
    hhm ⟨C, abs_integral_condLaw_le F m hm1 g C (fun p => hC _)⟩ ?_
  intro T hT
  have hTs : MeasurableSet (Prod.snd ⁻¹' T : Set (F.Fine m × F.Coarse m)) := measurable_snd hT
  have hhs : Measurable fun x : F.Fine m × F.Coarse m => h x.2 := hhm.comp measurable_snd
  have e1 : ∫ x in Prod.snd ⁻¹' T, f x ∂((F.fullJoint m hm1).map π) =
      ∫ x in π ⁻¹' (Prod.snd ⁻¹' T), f (π x) ∂(F.fullJoint m hm1) :=
    setIntegral_map hTs hf.aestronglyMeasurable hπm.aemeasurable
  have e2 : ∫ x in Prod.snd ⁻¹' T, h x.2 ∂((F.fullJoint m hm1).map π) =
      ∫ x in π ⁻¹' (Prod.snd ⁻¹' T), h (π x).2 ∂(F.fullJoint m hm1) :=
    setIntegral_map hTs hhs.aestronglyMeasurable hπm.aemeasurable
  rw [jointLaw_eq_map, e1, e2]
  exact setIntegral_triple hl hr F m hm1 g hgm hgb T hT

theorem partA (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    (hP : _root_.YMFlow.Facts.Haar.PosStmt N) : _root_.YMFlow.CondLaw.PartA N ε K := by
  intro F m hm1
  refine ⟨fullJoint_eq hl hr F m hm1, fun V => ⟨Lib.Misc.isProbabilityMeasure_condLaw F m hm1 V,
    energy_identity hl hr hP F m hm1 V⟩, Lib.Misc.measurable_condLaw_apply F m hm1,
    fun g hg => ⟨Lib.Misc.measurable_lintegral_condLaw F m hm1 g hg, disint_lintegral hl hr F m hm1 g hg⟩,
    fun g hg hb => ⟨Lib.Misc.measurable_integral_condLaw F m hm1 g hg, integral_disint hl hr F m hm1 g hg hb,
      condTriple_ae hl hr F m hm1 g hg hb⟩, fun f hf hb => condPair_ae hl hr F m hm1 f hf hb⟩

end YMFlow.M1.CondLaw
