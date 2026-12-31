module

public import SigmaModel.Proofs.FieldLocal.Local.Pairings

/-!
# `FieldLocalClosed` (L8313)



-/

public section

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace SigmaModel

namespace FieldLocalProof

theorem isClosed_local (n : ℕ) (ε T : ℝ) (χ : ℕ → 𝓢(E2, ℂ)) :
    IsClosed (Set.range (Subtype.val : LocalFieldPath n ε T χ → ℕ → PathSpace n ε T)) := by
  have h : Set.range (Subtype.val : LocalFieldPath n ε T χ → ℕ → PathSpace n ε T) =
      (⋂ (i : ℕ) (j : ℕ) (_ : i < j) (t : Set.Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)),
        {u : ℕ → PathSpace n ε T |
          (u i t).toDistr g = (u j t).toDistr (SchwartzMap.smulLeftCLM ℂ (χ i) g)}) ∩
      ⋂ (j : ℕ) (t : Set.Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)) (_ : ∀ x, (g x).im = 0) (c : Fin n),
        {u : ℕ → PathSpace n ε T | ((u j t).toDistr g c).im = 0} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, rfl⟩
      exact v.property
    · intro hu
      exact ⟨⟨u, hu⟩, rfl⟩
  rw [h]
  apply IsClosed.inter
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_iInter fun t => isClosed_iInter fun g =>
        isClosed_eq (continuous_path_pairing i t g) (continuous_path_pairing j t _)
  · exact isClosed_iInter fun j => isClosed_iInter fun t => isClosed_iInter fun g =>
      isClosed_iInter fun _ => isClosed_iInter fun c =>
        isClosed_eq (Complex.continuous_im.comp ((PiLp.continuous_apply 2 _ c).comp
          (continuous_path_pairing j t g))) continuous_const

theorem measurable_iff {n : ℕ} {ε T : ℝ} {χ : ℕ → 𝓢(E2, ℂ)} {Ω : Type} [MeasurableSpace Ω]
    (f : Ω → LocalFieldPath n ε T χ) :
    Measurable f ↔ ∀ j, Measurable (fun o => (f o).val j) := by
  let : SecondCountableTopology (PathSpace n ε T) := secondCountable_path n ε T
  have : localFieldPathMeasurableSpace n ε T χ = Subtype.instMeasurableSpace :=
    (BorelSpace.measurable_eq (α := LocalFieldPath n ε T χ)
      (self := @Subtype.borelSpace _ _ _ _ _)).symm
  rw [this]
  constructor
  · intro h j
    exact (measurable_pi_apply j).comp (measurable_subtype_coe.comp h)
  · intro h
    exact (measurable_pi_iff.mpr h).subtype_mk

private theorem zero_mem (n : ℕ) (ε T : ℝ) (χ : ℕ → 𝓢(E2, ℂ)) :
    (0 : ℕ → PathSpace n ε T) ∈
      Set.range (Subtype.val : LocalFieldPath n ε T χ → ℕ → PathSpace n ε T) :=
  ⟨⟨fun _ => 0, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp⟩, rfl⟩

theorem lift_ae {n : ℕ} {ε T : ℝ} {χ : ℕ → 𝓢(E2, ℂ)} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → Ω → PathSpace n ε T) (hY : ∀ j, AEMeasurable (Y j) P)
    (hmem : ∀ᵐ o ∂P, (fun j => Y j o) ∈
      Set.range (Subtype.val : LocalFieldPath n ε T χ → ℕ → PathSpace n ε T)) :
    ∃ Z : Ω → LocalFieldPath n ε T χ, Measurable Z ∧
      ∀ᵐ o ∂P, ∀ j, (Z o).val j = Y j o := by
  classical
  let : SecondCountableTopology (PathSpace n ε T) := secondCountable_path n ε T
  let S := Set.range (Subtype.val : LocalFieldPath n ε T χ → ℕ → PathSpace n ε T)
  have hS : MeasurableSet S := (isClosed_local n ε T χ).measurableSet
  let V : Ω → ℕ → PathSpace n ε T := fun o j => (hY j).mk (Y j) o
  have hV : Measurable V := measurable_pi_iff.mpr fun j => (hY j).measurable_mk
  let U : Ω → ℕ → PathSpace n ε T := fun o => if V o ∈ S then V o else 0
  have hU : Measurable U := Measurable.ite (hV hS) hV measurable_const
  have hUS (o : Ω) : U o ∈ S := by
    by_cases h : V o ∈ S
    · simp only [U, ite_eq_left h, h]
    · simp only [U, ite_eq_right h]; exact zero_mem n ε T χ
  choose Z hZ using hUS
  refine ⟨Z, (measurable_iff Z).mpr fun j => ?_, ?_⟩
  · have : (fun o => (Z o).val j) = fun o => U o j := by funext o; rw [hZ]
    rw [this]
    exact (measurable_pi_apply j).comp hU
  · filter_upwards [hmem, ae_all_iff.mpr fun j => (hY j).ae_eq_mk] with o h1 h2 j
    have hVo : V o = fun j => Y j o := funext fun j => (h2 j).symm
    rw [hZ]
    simp only [U, hVo]
    rw [ite_eq_left h1]

end FieldLocalProof

open FieldLocalProof

theorem FieldLocalClosed.proof : FieldLocalClosed.Stmt := by
  intro n ε T _ _ χ _
  refine ⟨isClosed_local n ε T χ, fun Ω _ f => measurable_iff f, fun Ω _ P f => ⟨?_, ?_⟩⟩
  · intro h j
    exact ((continuous_apply j).comp continuous_subtype_val).measurable.comp_aemeasurable h
  · intro h
    obtain ⟨Z, hZ, hZf⟩ := lift_ae (χ := χ) P (fun j o => (f o).val j) h
      (Eventually.of_forall fun o => ⟨f o, rfl⟩)
    refine ⟨Z, hZ, ?_⟩
    filter_upwards [hZf] with o ho
    exact Subtype.ext (funext fun j => (ho j).symm)

end SigmaModel
