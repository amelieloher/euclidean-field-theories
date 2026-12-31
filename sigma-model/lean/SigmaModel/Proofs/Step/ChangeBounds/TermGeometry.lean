module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Exp.IntegralBase.IncomingMeas

/-! # Value geometry of the raw terms and their folds (L2097–L2114). -/

public section

namespace SigmaModel

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']

/-- Geometry of values of a term family, including values outside the jet domain. -/
structure TermFamily.ValueGeometry (F : TermFamily 𝕜 n G) : Prop where
  measurable : ∀ Y P E, Measurable (F Y P E)
  depends : ∀ Y P E, DependsOn (F Y P E) (P : Set G)
  invariant : ∀ Y P E (g : Amb n ≃ₗᵢ[ℝ] Amb n) V, F Y P E (rotConfig g V) = F Y P E V

theorem TermFamily.ValueGeometry.of_local {T : Periods G} {r : ℕ} {u : ℝ}
    {F : TermFamily 𝕜 n G} (h : F.IsLocal T r u) (hm : ∀ Y P E, Measurable (F Y P E)) :
    F.ValueGeometry := by
  refine ⟨hm, ?_, h.invariant⟩
  intro Y P E V W hVW
  by_cases hz : F Y P E = 0
  · rw [hz]
    rfl
  · exact h.isLocal Y P E (fun x hx => hVW x ((h.supp Y P E hz).2.1 hx))

omit [AddCommGroup G] in
theorem TermFamily.ValueGeometry.sub {F H : TermFamily 𝕜 n G}
    (hf : F.ValueGeometry) (hh : H.ValueGeometry) : (F - H).ValueGeometry := by
  constructor
  · intro Y P E
    exact (hf.measurable Y P E).sub (hh.measurable Y P E)
  · intro Y P E V W h
    change F Y P E V - H Y P E V = F Y P E W - H Y P E W
    rw [hf.depends Y P E h, hh.depends Y P E h]
  · intro Y P E g V
    change F Y P E (rotConfig g V) - H Y P E (rotConfig g V) = F Y P E V - H Y P E V
    rw [hf.invariant, hh.invariant]

theorem TermFamily.ValueGeometry.fold (T : Periods G) {F : TermFamily 𝕜 n Lattice}
    (hF : F.ValueGeometry) : (T.foldTerms F).ValueGeometry := by
  classical
  constructor
  · intro Y P E
    unfold Periods.foldTerms
    apply Measurable.tsum
    intro p
    exact (hF.measurable _ _ _).comp (Measurable.of_eval fun x => measurable_pi_apply (T.proj x))
  · intro Y P E V W hVW
    apply tsum_congr
    intro p
    apply hF.depends
    intro x hx
    apply hVW
    change T.proj x ∈ P
    rw [← p.property.1]
    exact Finset.mem_image_of_mem T.proj hx
  · intro Y P E g V
    exact tsum_congr fun p => hF.invariant _ _ _ g (fun x => V (T.proj x))

theorem StepOn.smoothOut_geometry (X : StepOn 𝕜 n G G') {r : ℕ} {s A : ℝ}
    (hF : X.smoothOut.IsRegular X.T' r X.M' X.u' s A) (base : Config G' n) :
    X.smoothOut.ValueGeometry := by
  apply TermFamily.ValueGeometry.of_local ((TermFamily.isRegular_iff _).mp hF).2.1
  intro Y P E
  have hm := IntegralBase.measurable_short_extension X.T' X.smoothOut hF base Y P E
  convert hm using 1
  funext q
  classical
  by_cases hq : ∀ f ∈ E, ‖X.T'.diff q f‖ < 4 * X.u'
  · rw [ite_eq_left hq]
  · rw [ite_eq_right hq]
    unfold StepOn.smoothOut Selections.smoothOut Selections.smoothPart
    exact ite_eq_right hq

end SigmaModel
