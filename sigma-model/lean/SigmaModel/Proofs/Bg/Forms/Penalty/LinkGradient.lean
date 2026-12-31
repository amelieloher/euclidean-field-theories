module

public import SigmaModel.Statements.Bg.Forms.Links
import SigmaModel.Proofs.Bg.Forms.Penalty.GradientGraph
import SigmaModel.Proofs.Bg.Forms.Penalty.GradientArrays
import SigmaModel.Proofs.Bg.Forms.HilbertMiddle.HodgeResolventParts
import SigmaModel.Proofs.Bg.Oper.Spectrum.GraphResolvent
import SigmaModel.Proofs.Bg.Oper.Spectrum.Continuous
import SigmaModel.Proofs.Bg.Oper.Uniqueness.Cfc

/-!
# Finite-volume gradient and heat

Proof of `Bg.LinkGradient` for the gradient at L213–L231 and the heat
operator at L225–L226, with the form calculus of L419–L421.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace SigmaModel.Bg

open FormCalc Penalty

namespace Penalty

private theorem heatMultiplier_continuous {t : ℝ} (ht : 0 < t) :
    ContinuousOn (SigmaModel.heatSymbol t) (Set.Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx
  · apply ContinuousWithinAt.mono _ (fun _ h => h.1 : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0)
    change ContinuousWithinAt (SigmaModel.heatSymbol t) (Set.Ici 0) 0
    rw [← Set.Ioi_insert, continuousWithinAt_insert_self]
    have hi : Tendsto (fun s : ℝ => s⁻¹ - 1) (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_inv_nhdsGT_zero
    have he := Real.tendsto_exp_atBot.comp (hi.const_mul_atTop_of_neg (neg_neg_of_pos ht))
    have hv : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    change Tendsto (SigmaModel.heatSymbol t) (𝓝[>] 0) (𝓝 (SigmaModel.heatSymbol t 0))
    rw [show SigmaModel.heatSymbol t 0 = 0 by simp [SigmaModel.heatSymbol]]
    exact he.congr' (hv.mono fun _ hs => (ite_eq_left hs).symm)
  · apply ContinuousAt.continuousWithinAt
    have he : SigmaModel.heatSymbol t =ᶠ[𝓝 x] fun s => Real.exp (-t * (s⁻¹ - 1)) :=
      (lt_mem_nhds hx).mono fun _ hs => ite_eq_left hs
    have hx0 := hx.ne'
    exact (by fun_prop : ContinuousAt (fun s : ℝ => Real.exp (-t * (s⁻¹ - 1))) x).congr he.symm

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {n : ℕ} {μ : Measure (Config ι n)} [IsFiniteMeasure μ]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsFiniteMeasure μ] in
private theorem unit_resolvent
    {P : (ℝ≥0 → ℂ) → FormSp ℂ μ 0 →L[ℂ] FormSp ℂ μ 0}
    (hP : Spectrum.IsFormCalculus (extGraph ℂ μ (fun _ => 1) 0) P) :
    graphResolvent (extGraph ℂ μ (fun _ => 1) 0) = P (Spectrum.resolventSymbol 1) := by
  ext1 f
  let G := extGraph ℂ μ (fun _ => 1) 0
  obtain ⟨v, ⟨hv, hfst⟩, _⟩ := hP.resolvent 1 one_pos f
  have he := Spectrum.solvesGraphForm_unique one_pos (HilbertMiddle.minPair_solves G f) hv
  change (minPair G f).fst = _
  rw [he, hfst]

private theorem cfc_conjugate {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (R : E →L[ℂ] E) (hR : IsSelfAdjoint R) (a : ℝ → ℝ)
    (ha : ContinuousOn a (spectrum ℝ R)) :
    e.conjStarAlgEquiv (cfc a R) = cfc a (e.conjStarAlgEquiv R) := by
  let φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (F →L[ℂ] F) := e.conjStarAlgEquiv.toStarAlgHom
  have hφ : Continuous φ := by
    change Continuous (fun A => e.conjStarAlgEquiv A)
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply]
    fun_prop
  have hs : IsSelfAdjoint (φ R) := by
    change star (φ R) = φ R
    rw [← map_star φ R, hR.star_eq]
  exact φ.map_cfc a R ha hφ hR hs

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsFiniteMeasure μ] in
private theorem resolvent_bounds
    (P : (ℝ≥0 → ℂ) → FormSp ℂ μ 0 →L[ℂ] FormSp ℂ μ 0)
    (hP : Spectrum.IsFormCalculus (extGraph ℂ μ (fun _ => 1) 0) P) :
    (P (Spectrum.resolventSymbol 1)).IsPositive ∧ ‖P (Spectrum.resolventSymbol 1)‖ ≤ 1 := by
  obtain ⟨S, hS, hn, _, hsol⟩ := SpectrumGraphResolvent.proof
    (FormSp ℂ μ 0) (FormSp ℂ μ 1) _ hP.graph
  have he : S = P (Spectrum.resolventSymbol 1) := by
    ext1 g
    obtain ⟨u, ⟨hu, huf⟩, _⟩ := hsol g
    obtain ⟨v, ⟨hv, hvf⟩, _⟩ := hP.resolvent 1 one_pos g
    rw [← huf, Spectrum.solvesGraphForm_unique one_pos hu hv, hvf]
  exact he ▸ ⟨hS, hn⟩

private theorem heat_symbol_cfc {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))) (P : (ℝ≥0 → ℂ) → E →L[ℂ] E)
    (hP : Spectrum.IsFormCalculus G P) {t : ℝ} (ht : 0 < t) :
    P (Spectrum.heatSymbol t) = cfc (SigmaModel.heatSymbol t) (P (Spectrum.resolventSymbol 1)) := by
  have hs : (fun r : ℝ≥0 => (SigmaModel.heatSymbol t ((1 + (r : ℝ))⁻¹) : ℂ)) =
      Spectrum.heatSymbol t := by
    funext r
    have hr : 0 < 1 + (r : ℝ) := by positivity
    simp [SigmaModel.heatSymbol, Spectrum.heatSymbol, inv_pos.mpr hr, max_eq_left ht.le]
  rw [← hs]
  exact SpectrumCfc.proof E F G P hP _ (heatMultiplier_continuous ht)

private theorem heat_link
    (P : (ℝ≥0 → ℂ) → FormSp ℂ μ 0 →L[ℂ] FormSp ℂ μ 0)
    (hP : Spectrum.IsFormCalculus (extGraph ℂ μ (fun _ => 1) 0) P) (t : ℝ) (f : FunL2 μ) :
    functionIso (heat μ t f) = P (Spectrum.heatSymbol t) (functionIso f) := by
  by_cases ht : 0 < t
  · let J : FunL2 μ ≃ₗᵢ[ℂ] FormSp ℂ μ 0 := functionIso
    let R := P (Spectrum.resolventSymbol 1)
    have hconj : J.symm.conjStarAlgEquiv R = graphResolvent (gradGraph μ) := by
      ext1 g
      change J.symm (P (Spectrum.resolventSymbol 1) (J g)) = _
      rw [← unit_resolvent hP]
      exact (gradient_resolvent g).symm
    obtain ⟨hR, hn⟩ := resolvent_bounds P hP
    have hcalc := cfc_conjugate J.symm R hR.isSelfAdjoint (SigmaModel.heatSymbol t)
      ((heatMultiplier_continuous ht).mono (Spectrum.real_spectrum_subset hR hn))
    change J (SigmaModel.heat μ t f) = P (Spectrum.heatSymbol t) (J f)
    have hPheat := heat_symbol_cfc _ P hP ht
    have hR_eq : R = P (Spectrum.resolventSymbol 1) := rfl
    rw [hR_eq] at hcalc hconj
    rw [heat, graphHeat, ite_eq_left ht, ← hconj, ← hcalc, ← hPheat]
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
      J.apply_symm_apply]
  · have he : Spectrum.heatSymbol t = fun _ => 1 := by
      funext r
      simp [Spectrum.heatSymbol, max_eq_right (le_of_not_gt ht)]
    rw [heat, graphHeat, ite_eq_right ht, he, hP.calculus.one]
    simp only [one_apply_eq_self]

end Penalty

theorem LinkGradient.proof : LinkGradient.Stmt := by
  intro ι _ _ _ n μ _
  exact ⟨functionIso, siteEmbedding, functionIso_ae, siteEmbedding_ae, gradient_mem_iff,
    gradient_adjoint_iff, Penalty.heat_link⟩

end SigmaModel.Bg
