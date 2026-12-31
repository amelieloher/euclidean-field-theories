module

public import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Reindex
import Phi44Eps.Proofs.S5.CumulantSigns.Proof
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Sources.Finite

/-!
# Signed cumulants of families with any index type

Paper `paper/phi44eps.tex`, lines 1692 and 1740. The equation of the flow reads the numbers `V` of families such as `B ∪ {a}`. Here the sign and the monotonicity of the signed cumulants of the free laws are
carried over from `Fin (2n)` to every finite index type with a positive even number of elements, and the free laws in the boxes converge to the free state.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FlowEquations

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The signed cumulant does not depend on the names of the indices. -/
theorem signedCumulant_comp_equiv {X : Type} (μ : Measure (X → ℝ)) (e : κ ≃ ι) (x : ι → X) : signedCumulant μ (x ∘ e) = signedCumulant μ x := by
  have h := (jointCumulantReindex (X → ℝ) μ ι κ e fun i φ => φ (x i)).2
  simp only [signedCumulant, Function.comp_apply, h, Fintype.card_congr e]

omit [DecidableEq ι] in
private theorem exists_equiv (h2 : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι) : ∃ n, 1 ≤ n ∧ Nonempty (Fin (2 * n) ≃ ι) := by
  obtain ⟨n, hn⟩ := h2
  exact ⟨n, by omega, ⟨(Fintype.equivFinOfCardEq (by omega)).symm⟩⟩

variable {g : ℝ≥0∞} {b : ℝ} {J J' : Site → ℝ}

theorem box_nonneg (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) (h2 : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι)
    (x : ι → Site) : 0 ≤ signedCumulant (boxLaw g b J Λ 0) x := by
  obtain ⟨n, hn, ⟨e⟩⟩ := exists_equiv h2 h0
  rw [← signedCumulant_comp_equiv _ e]
  exact FreeLaws.signedCumulant_boxLaw_nonneg hgb hJ Λ hn _

theorem box_mono (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J') (hle : ∀ x, J x ≤ J' x) (Λ : Finset Site)
    (h2 : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι) (x : ι → Site) :
    signedCumulant (boxLaw g b J Λ 0) x ≤ signedCumulant (boxLaw g b J' Λ 0) x := by
  obtain ⟨n, hn, ⟨e⟩⟩ := exists_equiv h2 h0
  rw [← signedCumulant_comp_equiv _ e, ← signedCumulant_comp_equiv _ e]
  exact ((freeLawsIncrease g b b J J' hgb hJ hJ' le_rfl hle).2 n _ hn).1 Λ Λ Subset.rfl

theorem box_le_free (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J') (hle : ∀ x, J x ≤ J' x) (Λ : Finset Site)
    (h2 : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι) (x : ι → Site) :
    signedCumulant (boxLaw g b J Λ 0) x ≤ signedCumulant (freeState g b J' 0) x := by
  obtain ⟨n, hn, ⟨e⟩⟩ := exists_equiv h2 h0
  rw [← signedCumulant_comp_equiv _ e, ← signedCumulant_comp_equiv _ e]
  exact ((freeLawsIncrease g b b J J' hgb hJ hJ' le_rfl hle).2 n _ hn).2.1 Λ

/-- The signed cumulants in the boxes `[-k,k]³` converge to those of the free state. -/
theorem tendsto_box (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (x : ι → Site) :
    Tendsto (fun k : ℕ => signedCumulant (boxLaw g b J (box k) 0) x) atTop (𝓝 (signedCumulant (freeState g b J 0) x)) :=
  (FreeInequalities.tendsto_signedCumulant hgb hJ x).comp FreeState.tendsto_box

theorem free_nonneg (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (h2 : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι) (x : ι → Site) :
    0 ≤ signedCumulant (freeState g b J 0) x :=
  ge_of_tendsto' (tendsto_box hgb hJ x) fun _ => box_nonneg hgb hJ _ h2 h0 x

theorem free_mono (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J') (hle : ∀ x, J x ≤ J' x)
    (h2 : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι) (x : ι → Site) : signedCumulant (freeState g b J 0) x ≤ signedCumulant (freeState g b J' 0) x :=
  le_of_tendsto' (tendsto_box hgb hJ x) fun _ => box_le_free hgb hJ hJ' hle _ h2 h0 x

/-! ### Two points -/

private theorem box_mean (hg : 0 < g) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (x : Site) : ∫ φ, φ x ∂boxLaw g b J Λ 0 = 0 := by
  rw [FreeState.integral_boxLaw _ _ _ _ _ (by fun_prop)]
  by_cases hx : x ∈ Λ
  · simp only [extendZero, hx, dite_true]
    have h1 : ∫ φ : Λ → ℝ, φ ⟨x, hx⟩ ∂ferroLaw g b (kernelMatrix J Λ) 0 = ∫ φ : Λ → ℝ, -φ ⟨x, hx⟩ ∂ferroLaw g b (kernelMatrix J Λ) 0 := by
      have h2 := Sources.ferroLaw_map_neg hg b (kernelMatrix J Λ) (0 : Λ → ℝ)
      rw [neg_zero] at h2
      conv_lhs => rw [← h2]
      exact integral_map measurable_neg.aemeasurable (measurable_pi_apply _).aestronglyMeasurable
    rw [integral_neg] at h1
    exact self_eq_neg.1 h1
  · simp only [extendZero, hx, dite_false, integral_zero]

/-- For two points the signed cumulant of a free law is the two-point function. -/
theorem box_pair (hg : 0 < g) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (x : Fin 2 → Site) :
    signedCumulant (boxLaw g b J Λ 0) x = pairMoment (boxLaw g b J Λ 0) (x 0) (x 1) := by
  rw [signedCumulant, jointCumulant_fin_two, box_mean hg, zero_mul, sub_zero, Fintype.card_fin]
  norm_num [pairMoment]

theorem free_pair (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (x : Fin 2 → Site) :
    signedCumulant (freeState g b J 0) x = pairMoment (freeState g b J 0) (x 0) (x 1) :=
  tendsto_nhds_unique (tendsto_box hgb hJ x)
    (((FreeInequalities.tendsto_pairMoment hgb hJ (x 0) (x 1)).comp FreeState.tendsto_box).congr fun _ => (box_pair hgb.1 b J _ x).symm)

end Phi44Eps.Proofs.FlowEquations
