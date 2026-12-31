module

public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.Taylor.RL1

/-!
# LocalFn, helper: the tower property for the left side of Statement 8.7

`|E[P(B_{m'})] - E[Q'(B_{m'+1})]| ≤ lhs` when `Q'` is `𝒥_{m',1}P` on the bounded fields `B`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- A function of a bounded field is integrable if it is bounded and measurable. -/
theorem integrable_of_bdd {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by simpa using hC x)

theorem tower (F : Flow K) (β c₁ : ℝ) (X₀ : Lie N) (m' : ℕ) (hm1 : F.Def (m' + 1))
    (P Q' : Poly N 4) (hP : P.wnorm 0 ≠ ⊤) (hQ' : Q'.wnorm 0 ≠ ⊤)
    (hJ : ∀ B : Field ℤ (Lie N), GrowsPoly B → Jexp K.params m' 1 P B = Q'.eval B)
    (hm : Measurable (Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) :
      Field (Torus (F.side m')) (SU N) → Field ℤ (Lie N)))
    (hm' : Measurable (Bfield (F.βs (m' + 1)) c₁ X₀ (Backstep.radiusY F β) :
      Field (Torus (F.side (m' + 1))) (SU N) → Field ℤ (Lie N)))
    {C₁ C₂ : ℝ} (hb : ∀ (U : Field (Torus (F.side m')) (SU N)) (e : Link ℤ),
      ‖Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U e‖ ≤ C₁)
    (hb' : ∀ (U : Field (Torus (F.side (m' + 1))) (SU N)) (e : Link ℤ),
      ‖Bfield (F.βs (m' + 1)) c₁ X₀ (Backstep.radiusY F β) U e‖ ≤ C₂) :
    |(∫ U, P.eval (Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U) ∂(F.law m' hm1.prev)) -
        ∫ V, Q'.eval (Bfield (F.βs (m' + 1)) c₁ X₀ (Backstep.radiusY F β) V) ∂(F.law (m' + 1) hm1)| ≤
      (Backstep.lhs F β c₁ X₀ m' hm1 P).toReal := by
  haveI := Lib.Misc.isProbabilityMeasure_law F m' hm1.prev
  haveI := Lib.Misc.isProbabilityMeasure_law F (m' + 1) hm1
  haveI := Lib.Misc.isProb_joint F m' hm1
  set J := F.jointLaw m' hm1 with hJdef
  set f : Field (Torus (F.side m')) (SU N) → ℝ :=
    fun U => P.eval (Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U) with hf
  set g : Field (Torus (F.side (m' + 1))) (SU N) → ℝ :=
    fun V => Q'.eval (Bfield (F.βs (m' + 1)) c₁ X₀ (Backstep.radiusY F β) V) with hg
  have hfm : Measurable f := (Lib.Misc.measurable_eval P).comp hm
  have hgm : Measurable g := (Lib.Misc.measurable_eval Q').comp hm'
  have hfb : ∀ U, |f U| ≤ (P.wnorm 0).toReal * (1 + C₁) ^ 4 := fun U => Lib.Poly.abs_eval_le hP (hb U)
  have hgb : ∀ V, |g V| ≤ (Q'.wnorm 0).toReal * (1 + C₂) ^ 4 := fun V => Lib.Poly.abs_eval_le hQ' (hb' V)
  have hfi : Integrable (fun p : Field (Torus (F.side m')) (SU N) ×
      Field (Torus (F.side (m' + 1))) (SU N) => f p.1) J :=
    integrable_of_bdd (hfm.comp measurable_fst) fun p => hfb _
  have hgi : Integrable (fun p : Field (Torus (F.side m')) (SU N) ×
      Field (Torus (F.side (m' + 1))) (SU N) => g p.2) J :=
    integrable_of_bdd (hgm.comp measurable_snd) fun p => hgb _
  have hcond : Integrable (F.condNext m' hm1 f) J := integrable_condExp
  -- the two integrals as integrals against the joint law
  have e1 : ∫ U, f U ∂(F.law m' hm1.prev) = ∫ p, f p.1 ∂J := by
    rw [← Lib.Taylor.jointLaw_fst F m' hm1, integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable]
  have e2 : ∫ V, g V ∂(F.law (m' + 1) hm1) = ∫ p, g p.2 ∂J := by
    rw [← Flow.jointLaw_snd F m' hm1, integral_map measurable_snd.aemeasurable hgm.aestronglyMeasurable]
  have e3 : ∫ p, F.condNext m' hm1 f p ∂J = ∫ p, f p.1 ∂J := by
    have := F.condNext_setIntegral m' hm1 f hfi (T := Set.univ) MeasurableSet.univ
    simpa using this
  have hgJ : ∀ p : Field (Torus (F.side m')) (SU N) × Field (Torus (F.side (m' + 1))) (SU N),
      Jexp K.params m' 1 P (Bfield (F.βs (m' + 1)) c₁ X₀ (Backstep.radiusY F β) p.2) = g p.2 :=
    fun p => hJ _ (Lib.Poly.growsPoly_of_bound (hb' p.2))
  have hlhs : Backstep.lhs F β c₁ X₀ m' hm1 P =
      ∫⁻ p, ‖F.condNext m' hm1 f p - g p.2‖ₑ ∂J := by
    unfold Backstep.lhs
    refine lintegral_congr fun p => ?_
    rw [hgJ p]
  rw [hlhs, e1, e2, ← e3, ← integral_sub hcond hgi, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  exact integral_norm_eq_lintegral_enorm (hcond.sub hgi).aestronglyMeasurable

end YMFlow.M1.LocalFn
