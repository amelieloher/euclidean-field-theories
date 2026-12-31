module

public import SigmaModel.Proofs.Euclid.Inverse.Form

/-! # EuclidInverseExists, P2:L2491–2509.
The closed weak derivative graph carries the coercive form. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel
namespace EuclidInverse

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j : ℕ}

namespace FormData

variable (D : FormData ι d)

theorem graph_solve (hj : 0 < j)
    (f : EuclidCoords ι d → EuclidTensor ι d j)
    (hf : ∀ A, MemLp (fun z => f z A) 2 D.law) :
    ∃ U : D.graph j, ∀ V : D.graph j, D.form j U V = D.load f hf V := by
  let : CompleteSpace (D.graph j) := IsClosed.completeSpace_coe (hs := D.graph_closed)
  let B := (D.form j).bilinearComp (D.graph j).subtypeL (D.graph j).subtypeL
  have hB : IsCoercive B := by
    obtain ⟨c, hc, h⟩ := D.form_coercive hj
    exact ⟨c, hc, fun V => h V.val⟩
  let l := (D.load f hf).domRestrict (D.graph j)
  let g := (InnerProductSpace.toDual ℝ (D.graph j)).symm l
  let U := hB.continuousLinearEquivOfBilin.symm g
  refine ⟨U, fun V => ?_⟩
  change B U V = l V
  rw [← hB.continuousLinearEquivOfBilin_apply]
  change inner ℝ (hB.continuousLinearEquivOfBilin
    (hB.continuousLinearEquivOfBilin.symm g)) V = l V
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact InnerProductSpace.toDual_symm_apply

theorem value_stronglyMeasurable (U : JetSpace D.law j) : StronglyMeasurable (value U) := by
  apply Measurable.stronglyMeasurable
  exact Measurable.of_eval fun A => (Lp.stronglyMeasurable (U.ofLp (Sum.inl A))).measurable

theorem derivative_stronglyMeasurable (U : JetSpace D.law j) :
    StronglyMeasurable (derivative U) := by
  apply Measurable.stronglyMeasurable
  exact Measurable.of_eval fun A => Measurable.of_eval fun c =>
    (Lp.stronglyMeasurable (U.ofLp (Sum.inr (A,c)))).measurable

theorem exists_inverse (hj : 0 < j) (f : EuclidCoords ι d → EuclidTensor ι d j)
    (hf : ∀ A, MemLp (fun z => f z A) 2 D.law) :
    ∃ u du, StronglyMeasurable u ∧ StronglyMeasurable du ∧ EuclidSolves D.b D.W f u du := by
  obtain ⟨U, hU⟩ := D.graph_solve hj f hf
  refine ⟨value U.val, derivative U.val, D.value_stronglyMeasurable _,
    D.derivative_stronglyMeasurable _, (D.mem_graph _).mp U.property, hf, ?_⟩
  intro v hv
  let dv := fun z A c => Bg.coordDeriv c (fun t => v t A) z
  have h := D.polynomial_weak v hv
  let V : D.graph j := ⟨ofJet v dv h.1 h.2.1, D.graph_ofJet _ _ h⟩
  have hh := hU V
  rw [D.form_apply, D.load_apply] at hh
  have he := value_ofJet v dv h.1 h.2.1
  have hde := derivative_ofJet v dv h.1 h.2.1
  have hleft : (∫ z, D.b⁻¹ * (∑ A, ∑ c, derivative U.val z A c * derivative V.val z A c) +
      ∑ A, euclidMass D.W z (value U.val z) A * value V.val z A ∂D.law) =
      ∫ z, D.b⁻¹ * (∑ A, ∑ c, derivative U.val z A c * dv z A c) +
        ∑ A, euclidMass D.W z (value U.val z) A * v z A ∂D.law := by
    apply integral_congr_ae
    filter_upwards [he, hde] with z hz hdz
    change _ = _ at hz hdz
    simp only [V, hz, hdz]
  have hright : (∫ z, ∑ A, f z A * value V.val z A ∂D.law) =
      ∫ z, ∑ A, f z A * v z A ∂D.law := by
    apply integral_congr_ae
    filter_upwards [he] with z hz
    simp only [V, hz]
  rw [hleft, hright] at hh
  exact hh

end FormData
end
end EuclidInverse

theorem EuclidInverseExists.proof : EuclidInverseExists.Stmt := by
  intro ι _ _ d j γ b W hj hb hW f hf
  exact EuclidInverse.FormData.exists_inverse ⟨b, γ, W, hb, hW⟩ hj f hf

end SigmaModel

