module

public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Proofs.Pin.Identity.FibreMean
public import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Core
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Conditional square integrability and tangency of the microscopic fields, L4710. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace SigmaModel.PinIdentity

open FormCalc Bg

variable {n t w p : ℕ} [NeZero t] [NeZero w]
variable (β : ℝ) (Q : Finset (Site t w))

local notation "Ω" => Config (Site t w) n
local notation "μ" => torusLaw β t w n

/-- Almost-everywhere assertions in the Gibbs law hold almost surely in almost every box fibre. -/
theorem ae_glue (hn : 0 < n) {P : Ω → Prop} (h : ∀ᵐ η ∂μ, P η) :
    ∀ᵐ η ∂μ, ∀ᵐ q ∂condLaw β Q η, P (glue Q q η) := by
  obtain ⟨κ, _, hκ⟩ := CondUpdateKernel.proof n t w hn β Q
  have hb : Measure.bind μ κ = μ := by
    rw [show (⇑κ) = condUpdate β Q from funext hκ]
    exact (TorusDisintegration.proof n hn β t w).2 Q
  have h' : ∀ᵐ q ∂Measure.bind μ κ, P q := by rwa [hb]
  filter_upwards [Measure.ae_ae_of_ae_comp h'] with η hη
  rw [hκ, condUpdate] at hη
  exact ae_of_ae_map (continuous_glue Q η).measurable.aemeasurable hη

/-- Restricting a tangential alternating array to a box preserves its fibre constraints. -/
theorem box_fibre (W : Ω → Idx (Site t w) n p → ℝ) (η : Ω) (q : Config Q n)
    (hW : arr (W (glue Q q η)) ∈ fibre ℝ (glue Q q η) p) :
    arr (boxArr Q W η q) ∈ fibre ℝ q p := by
  classical
  let e (a : Q × Fin n) : Site t w × Fin n := (a.1.val, a.2)
  obtain ⟨ha, ht⟩ := hW
  constructor
  · intro I k l hkl
    exact ha (e ∘ I) k l hkl
  · intro I k x
    have h := ht (e ∘ I) k x.val
    rw [glue_of_mem q η x.property] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    have he : e ∘ Function.update I k (x, i) =
        Function.update (e ∘ I) k (e (x, i)) := by
      funext l
      by_cases hl : l = k <;> simp [hl, Function.comp_def]
    change (q x : Amb n) i * arr (W (glue Q q η)) (e ∘ Function.update I k (x, i)) =
      (q x : Amb n) i * arr (W (glue Q q η)) (Function.update (e ∘ I) k (e (x, i)))
    rw [he]

/-- Square integrability of the global components gives square integrable, tangential
conditional classes on almost every exterior. -/
theorem box_class_ae (hn : 0 < n) (W : Ω → Idx (Site t w) n p → ℝ)
    (hW : ∀ I, MemLp (fun q => W q I) 2 μ)
    (hf : ∀ᵐ q ∂μ, arr (W q) ∈ fibre ℝ q p) :
    ∀ᵐ η ∂μ, IsClass (boxCls β Q W η) (boxArr Q W η) := by
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β t w
  have hbind := (TorusDisintegration.proof n hn β t w).2 Q
  have hmem (I : Idx Q n p) :
      ∀ᵐ η ∂μ, MemLp (fun q => boxArr Q W η q I) 2 (condLaw β Q η) := by
    let f (q : Ω) := W q (fun j => ((I j).1, (I j).2))
    have hm : MemLp f 2 μ := hW _
    have hi : Integrable f μ := hm.integrable (by norm_num)
    have hs := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    have h1 := (CondLawFubini.proof n t w hn β μ Q hbind ℝ f hi).1
    have h2 := (CondLawFubini.proof n t w hn β μ Q hbind ℝ _ hs).1
    filter_upwards [h1, h2] with η hη hη'
    exact (memLp_two_iff_integrable_sq_norm hη.aestronglyMeasurable).mpr hη'
  filter_upwards [ae_all_iff.mpr hmem, ae_glue β Q hn hf] with η hη hfη
  have hm : MemLp (fun q => arr (boxArr Q W η q)) 2 (condLaw β Q η) := by
    apply MemLp.of_eval_piLp
    intro I
    unfold arr
    exact (hη I).const_mul _
  exact (FieldClass.proof ℝ Q n p (condLaw β Q η)).1 _ hm
    (hfη.mono fun q hq => box_fibre Q W η q hq)

end SigmaModel.PinIdentity
