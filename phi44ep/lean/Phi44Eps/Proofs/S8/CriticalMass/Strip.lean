module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.LeftRightNhds

/-!
# A connectedness argument for a strip

Paper `paper/phi44eps.tex`, lines 2457–2461, without the objects of the paper. A function `Y x R` is continuous in the parameter `x`, which runs through a connected space, and in the length `R ≥ r₀`. It crosses the
ends `a < b` of a strip outwards. If it starts at `b` for one parameter and at `a` for another one, and in the strip for all, then it stays in the strip for some parameter.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CriticalMassFlow

variable {a b : ℝ≥0∞} {r₀ : ℝ}

/-- A continuous function that starts in the strip stays there, or there is a first length at which it is at an end of the strip. -/
theorem stay_or_exit {f : ℝ → ℝ≥0∞} (hf : Continuous f) (h0 : f r₀ ∈ Icc a b) :
    (∀ R, r₀ ≤ R → f R ∈ Icc a b) ∨ ∃ R, r₀ ≤ R ∧ (∀ S ∈ Ico r₀ R, f S ∈ Ioo a b) ∧ (∀ S ∈ Icc r₀ R, f S ∈ Icc a b) ∧ (f R = a ∨ f R = b) := by
  set B : Set ℝ := Ici r₀ ∩ f ⁻¹' (Ioo a b)ᶜ with hB
  rcases B.eq_empty_or_nonempty with he | hne
  · refine .inl fun R hR => ?_
    by_contra hn
    exact (he ▸ (⟨hR, fun h => hn (Ioo_subset_Icc_self h)⟩ : R ∈ B) : R ∈ (∅ : Set ℝ))
  have hbdd : BddBelow B := ⟨r₀, fun R hR => hR.1⟩
  have hcl : IsClosed B := isClosed_Ici.inter (isOpen_Ioo.isClosed_compl.preimage hf)
  have hm : sInf B ∈ B := hcl.csInf_mem hne hbdd
  have hlt (S : ℝ) (hS : S ∈ Ico r₀ (sInf B)) : f S ∈ Ioo a b := by
    by_contra hn
    exact absurd (csInf_le hbdd (⟨hS.1, hn⟩ : S ∈ B)) hS.2.not_ge
  have hend : f (sInf B) ∈ Icc a b := by
    rcases (hm.1 : r₀ ≤ sInf B).eq_or_lt with h | h
    · rwa [← h]
    · have h1 : sInf B ∈ closure (Ico r₀ (sInf B)) := by
        rw [closure_Ico h.ne]
        exact ⟨h.le, le_rfl⟩
      have h2 : Ico r₀ (sInf B) ⊆ f ⁻¹' Icc a b := fun S hS => Ioo_subset_Icc_self (hlt S hS)
      exact closure_minimal h2 (isClosed_Icc.preimage hf) h1
  refine .inr ⟨sInf B, hm.1, hlt, fun S hS => ?_, ?_⟩
  · rcases hS.2.eq_or_lt with h | h
    · rwa [h]
    · exact Ioo_subset_Icc_self (hlt S ⟨hS.1, h⟩)
  · by_contra! hn
    exact hm.2 ⟨lt_of_le_of_ne hend.1 hn.1.symm, lt_of_le_of_ne hend.2 hn.2⟩

/-- **The connectedness argument** (lines 2457–2461). -/
theorem exists_stay {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {Y : X → ℝ → ℝ≥0∞} (hab : a < b) (hY : Continuous fun q : X × ℝ => Y q.1 q.2)
    (h0 : ∀ x, Y x r₀ ∈ Icc a b)
    (hup : ∀ x R, r₀ ≤ R → (∀ S ∈ Icc r₀ R, Y x S ∈ Icc a b) → Y x R = b → ∀ᶠ S in 𝓝[>] R, b < Y x S)
    (hdown : ∀ x R, r₀ ≤ R → (∀ S ∈ Icc r₀ R, Y x S ∈ Icc a b) → Y x R = a → ∀ᶠ S in 𝓝[>] R, Y x S < a)
    {x₁ x₂ : X} (hx₁ : Y x₁ r₀ = b) (hx₂ : Y x₂ r₀ = a) : ∃ x, ∀ R, r₀ ≤ R → Y x R ∈ Icc a b := by
  by_contra! hn
  have hc (x : X) : Continuous (Y x) := hY.comp (Continuous.prodMk_right x)
  set U : Set X := {x | ∃ R, r₀ ≤ R ∧ (∀ S ∈ Icc r₀ R, a < Y x S) ∧ b < Y x R}
  set V : Set X := {x | ∃ R, r₀ ≤ R ∧ (∀ S ∈ Icc r₀ R, Y x S < b) ∧ Y x R < a}
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun x ⟨R, hR, h1, h2⟩ => ?_
    have h3 : ∀ᶠ y in 𝓝 x, ∀ S ∈ Icc r₀ R, a < Y y S :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun S hS => (hY.tendsto (x, S)).eventually_const_lt (h1 S hS)
    filter_upwards [h3, ((hY.comp (Continuous.prodMk_left R)).tendsto x).eventually_const_lt h2] with y h4 h5
    exact ⟨R, hR, h4, h5⟩
  have hV : IsOpen V := by
    refine isOpen_iff_mem_nhds.2 fun x ⟨R, hR, h1, h2⟩ => ?_
    have h3 : ∀ᶠ y in 𝓝 x, ∀ S ∈ Icc r₀ R, Y y S < b :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun S hS => (hY.tendsto (x, S)).eventually_lt_const (h1 S hS)
    filter_upwards [h3, ((hY.comp (Continuous.prodMk_left R)).tendsto x).eventually_lt_const h2] with y h4 h5
    exact ⟨R, hR, h4, h5⟩
  have hdisj (x : X) (hxU : x ∈ U) (hxV : x ∈ V) : False := by
    obtain ⟨R, hR, h1, h2⟩ := hxU
    obtain ⟨T, hT, h3, h4⟩ := hxV
    rcases le_total R T with h | h
    · exact (h3 R ⟨hR, h⟩).not_gt h2
    · exact (h1 T ⟨hT, h⟩).not_gt h4
  have hcov (x : X) : x ∈ U ∨ x ∈ V := by
    obtain ⟨R', hR', h'⟩ := hn x
    rcases stay_or_exit (hc x) (h0 x) with h | ⟨R, hR, h1, h2, h3 | h3⟩
    · exact absurd (h R' hR') h'
    · obtain ⟨T, hT, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hdown x R hR h2 h3)
      refine .inr ⟨T, hR.trans (le_of_lt hT), fun S hS => ?_, hs ⟨hT, le_rfl⟩⟩
      rcases lt_trichotomy S R with h | h | h
      · exact (h1 S ⟨hS.1, h⟩).2
      · rw [h, h3]; exact hab
      · exact lt_trans (hs ⟨h, hS.2⟩) hab
    · obtain ⟨T, hT, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hup x R hR h2 h3)
      refine .inl ⟨T, hR.trans (le_of_lt hT), fun S hS => ?_, hs ⟨hT, le_rfl⟩⟩
      rcases lt_trichotomy S R with h | h | h
      · exact (h1 S ⟨hS.1, h⟩).1
      · rw [h, h3]; exact hab
      · exact lt_trans hab (hs ⟨h, hS.2⟩)
  have hVU : Uᶜ = V := Set.ext fun x => ⟨fun h => (hcov x).resolve_left h, fun h h' => hdisj x h' h⟩
  have hclopen : IsClopen U := ⟨isOpen_compl_iff.1 (hVU ▸ hV), hU⟩
  rcases isClopen_iff.1 hclopen with h | h
  · rcases hcov x₁ with h1 | ⟨R, hR, h1, -⟩
    · exact (h ▸ h1 : x₁ ∈ (∅ : Set X))
    · exact (h1 r₀ ⟨le_rfl, hR⟩).ne hx₁
  · obtain ⟨R, hR, h1, -⟩ : x₂ ∈ U := h ▸ mem_univ x₂
    exact (h1 r₀ ⟨le_rfl, hR⟩).ne' hx₂

end Phi44Eps.Proofs.CriticalMassFlow
